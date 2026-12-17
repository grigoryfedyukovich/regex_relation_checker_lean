module

public import RegexRel.RustParserComplete
public import RegexRel.RustNfaOutgoing

@[expose] public section

namespace RegexRel.RustPublicInput

open RustAstAdapter (CheckedSet Expr Span)
open RustNfaArena
open RustNfaCompile (BuildEnvelope SourceAdmissible)
open RustNfaSubset (Canonical)

def checkDirectAst (resources : Resources) (expr : Expr) : Bool :=
  (RustNfaCompile.plan resources.wordMax expr).admitted

theorem check_direct_ast_exact (resources : Resources) (expr : Expr) :
    checkDirectAst resources expr = true ↔ SourceAdmissible resources.wordMax expr := Iff.rfl

/-- A raw numeric interval vector must already have the ordering of a
normalized runtime label. Both endpoints are numbers; either can be a
surrogate because the letters queried by the automaton are scalars. -/
def checkRawLabel (ranges : List Interval) : Bool :=
  ranges.all (fun range => decide (range.lo ≤ range.hi ∧ range.hi ≤ 0x10FFFF)) &&
    decide (ranges.Pairwise (fun left right => left.hi + 1 < right.lo))

theorem check_raw_label_exact (ranges : List Interval) :
    checkRawLabel ranges = true ↔ RustIntervals.Normalized ranges ∧
      ∀ range ∈ ranges, range.hi ≤ 0x10FFFF := by
  simp only [checkRawLabel, RustIntervals.Normalized, RustIntervals.WellFormed,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨fun ⟨bounded, order⟩ => ⟨⟨fun i found => (bounded i found).1, order⟩, fun i found => (bounded i found).2⟩,
    fun ⟨⟨ordered, separate⟩, upper⟩ => ⟨fun i found => ⟨ordered i found, upper i found⟩, separate⟩⟩

def admitLabel (ranges : List Interval) : Option CheckedSet :=
  if good : checkRawLabel ranges = true then
    let normal := ((check_raw_label_exact ranges).mp good).1
    some ⟨ranges, normal.wellFormed, normal.separated⟩
  else none

theorem admit_label_exact (ranges : List Interval) :
    (∃ label, admitLabel ranges = some label) ↔
      RustIntervals.Normalized ranges ∧ ∀ range ∈ ranges, range.hi ≤ 0x10FFFF := by
  rw [← check_raw_label_exact]
  by_cases valid : checkRawLabel ranges = true <;> simp [admitLabel, valid]

theorem admitted_label_exact_value (ranges : List Interval) (label : CheckedSet)
    (read : admitLabel ranges = some label) : label.val = ranges ∧ labelAdmitted label = true := by
  unfold admitLabel at read
  split at read
  next valid =>
    obtain rfl := (Option.some.inj read).symm
    exact ⟨rfl, by simpa [labelAdmitted, List.all_eq_true] using ((check_raw_label_exact ranges).mp valid).2⟩
  · contradiction

structure PublicNfa (resources : Resources) where
  graph : Nfa
  wellFormed : NfaWF resources graph

def admitNfa (resources : Resources) (graph : Nfa) : Option (PublicNfa resources) :=
  if valid : checkNfa resources graph = true then some ⟨graph, (checkNfa_iff resources graph).mp valid⟩
  else none

theorem admit_nfa_exact (resources : Resources) (graph : Nfa) :
    (∃ checked, admitNfa resources graph = some checked) ↔ NfaWF resources graph := by
  rw [← checkNfa_iff]
  by_cases valid : checkNfa resources graph = true <;> simp [admitNfa, valid]

theorem admitted_graph_identity (resources : Resources) (graph : Nfa) (checked : PublicNfa resources)
    (read : admitNfa resources graph = some checked) : checked.graph = graph := by
  unfold admitNfa at read
  split at read
  · obtain rfl := (Option.some.inj read).symm
    rfl
  · contradiction

abbrev SuppliedSubset (graph : Nfa) := {ids : List Nat // Canonical graph.states.length ids}

def admitSubset (graph : Nfa) (ids : List Nat) : Option (SuppliedSubset graph) :=
  if valid : RustNfaSubset.checkExternal graph.states.length ids = true then
    some ⟨ids, (RustNfaSubset.checkExternal_iff graph.states.length ids).mp valid⟩
  else none

theorem admit_subset_exact (graph : Nfa) (ids : List Nat) :
    (∃ checked, admitSubset graph ids = some checked) ↔ Canonical graph.states.length ids := by
  rw [← RustNfaSubset.checkExternal_iff]
  by_cases valid : RustNfaSubset.checkExternal graph.states.length ids = true <;> simp [admitSubset, valid]

theorem admitted_subset_identity (graph : Nfa) (ids : List Nat) (checked : SuppliedSubset graph)
    (read : admitSubset graph ids = some checked) : checked.val = ids := by
  unfold admitSubset at read
  split at read
  · obtain rfl := (Option.some.inj read).symm
    rfl
  · contradiction

theorem supplied_operations {resources : Resources} (prepared : PublicNfa resources)
    (ids : SuppliedSubset prepared.graph) (letter : Scalar) :
    (∃ next, RustNfaStep.step prepared.graph resources.stateSlots ids.val letter = some next ∧
      Canonical prepared.graph.states.length next ∧
      RustNfaStep.represented prepared.graph next =
        (interpret prepared.graph prepared.wellFormed).toMathlib.stepSet
          (RustNfaStep.represented prepared.graph ids.val) letter) ∧
    (∃ labels, RustNfaOutgoing.outgoing prepared.graph ids.val = some labels ∧
      ∀ label, label ∈ labels ↔
        ∃ id ∈ ids.val, ∃ row, readState prepared.graph.states id = some row ∧
          ∃ edge ∈ row.transitions, edge.label = label) ∧
    RustNfaSubset.accepting prepared.graph ids.val = some (decide (prepared.graph.accept ∈ ids.val)) := by
  obtain ⟨rows, _, outgoing, _, specified⟩ :=
    RustNfaOutgoing.outgoing_contract prepared.graph ids.val ids.property
  exact ⟨RustNfaStep.step_semantic prepared.wellFormed resources.stateSlots prepared.wellFormed.stateSlots
      ids.val letter ids.property, ⟨RustNfaOutgoing.labels rows, outgoing, specified⟩,
    RustNfaSubset.isAccepting_correct prepared.graph ids.val ids.property⟩

theorem compiler_start_subset {resources : Resources} (prepared : PublicNfa resources) :
    ∃ ids : SuppliedSubset prepared.graph,
      RustNfaStep.startSubset prepared.graph resources.stateSlots = some ids.val ∧
        RustNfaStep.represented prepared.graph ids.val =
          (interpret prepared.graph prepared.wellFormed).toMathlib.eval [] := by
  obtain ⟨ids, ran, valid, meaning⟩ :=
    RustNfaStep.start_semantic prepared.wellFormed resources.stateSlots prepared.wellFormed.stateSlots
  exact ⟨⟨ids, valid⟩, ran, meaning⟩

/-- Precondition for direct consumers given both values. It refers to the
actual supplied graph, including all of its start, accept and edge IDs. -/
def Coherent {resources : Resources} (expr : Expr) (prepared : PublicNfa resources) : Prop :=
  ∀ word, (interpret prepared.graph prepared.wellFormed).Accepts word ↔ word ∈ expr.denote

theorem direct_input_and_coherence_contract (resources : Resources) (source : Expr)
    (accepted : checkDirectAst resources source = true) (space : BuildEnvelope resources [] source) :
    ∃ prepared : PublicNfa resources,
      RustNfaCompile.fromExpr resources source = some prepared.graph ∧
      admitNfa resources prepared.graph = some prepared ∧ Coherent source prepared := by
  obtain ⟨graph, built, ok, _, _, semantics⟩ := RustNfaCompile.from_expr_contract resources source
    ((check_direct_ast_exact resources source).mp accepted) space
  have valid := (checkNfa_iff resources graph).mpr ok
  exact ⟨⟨graph, ok⟩, built, by simp [admitNfa, valid], semantics⟩

theorem empty_tree_languages (span : Span) :
    (Expr.empty span).denote = 1 ∧ (Expr.concat [] span).denote = 1 ∧ (Expr.alt [] span).denote = 0 := by
  simp [Expr.denote, PublicAst.concatLanguages, PublicAst.unionLanguages]

namespace Controls

def span : Span := ⟨0, 1⟩

def resources : Resources := ⟨8, 8, 255⟩

def ascii : RegexSourceLanguage.Policy := ⟨.ascii, false, 5, 255⟩

theorem explicit_unicode_literal :
    RegexSourceLanguage.acceptsChar ascii '雪' = false ∧
    checkDirectAst resources (.literal (RustDebugChar.ofChar '雪') span) = true ∧
    [RustDebugChar.ofChar '雪'] ∈ (Expr.literal (RustDebugChar.ofChar '雪') span).denote := by
  refine ⟨by decide +kernel, by simp [checkDirectAst, RustNfaCompile.plan], ?_⟩
  rw [Expr.denote]
  rfl

theorem raw_interval_controls :
    checkRawLabel [⟨0xD800, 0xDFFF⟩] = true ∧
      checkRawLabel [⟨10, 9⟩] = false ∧
      checkRawLabel [⟨0x10FFFF, 0x110000⟩] = false ∧
      checkRawLabel [⟨1, 2⟩, ⟨3, 4⟩] = false := by decide +kernel

theorem invalid_graph_and_subset_controls :
    (admitNfa resources ⟨[⟨[1], []⟩], 0, 0⟩).isSome = false ∧
      (admitNfa resources ⟨[⟨[], []⟩], 0, 1⟩).isSome = false ∧
      (admitSubset ⟨[⟨[], []⟩], 0, 0⟩ [0, 0]).isSome = false ∧
      (admitSubset ⟨[⟨[], []⟩], 0, 0⟩ [1]).isSome = false := by decide +kernel

end Controls

end RegexRel.RustPublicInput
