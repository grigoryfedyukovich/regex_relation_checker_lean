module

public import RegexRel.RustNfaBuilderPrimitives

@[expose] public section

namespace RegexRel.RustNfaBuilderAtoms

open RustNfaArena RustNfaBuilderPrimitives
open RustAstAdapter (CheckedSet)

inductive Kind where
  | disconnected
  | epsilon
  | label (set : CheckedSet)

def entryState (kind : Kind) (target : Nat) : State :=
  match kind with
  | .disconnected => blank
  | .epsilon => ⟨[target], []⟩
  | .label set => if set.val.isEmpty then blank else ⟨[], [⟨set, target⟩]⟩

def needsEdge : Kind → Bool
  | .disconnected => false
  | .epsilon => true
  | .label set => !set.val.isEmpty

def checkLabel : Kind → Bool
  | .label set => labelAdmitted set
  | _ => true

def build (resources : Resources) (arena : Arena) (kind : Kind) : Option Nfa := do
  let (entry, afterEntry) ← allocate resources arena
  let (exit, afterExit) ← allocate resources afterEntry
  let after ← match kind with
    | .disconnected => some afterExit
    | .epsilon => appendEpsilon resources afterExit entry exit
    | .label set => appendTransition resources afterExit entry exit set
  pure ⟨after, entry, exit⟩

def literalLabel (value : Scalar) : CheckedSet :=
  ⟨[⟨value.val, value.val⟩], by simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩

def kindOf : RustAstAdapter.Expr → Option Kind
  | .empty _ | .anchorStart _ | .anchorEnd _ => some .epsilon
  | .literal value _ => some (.label (literalLabel value))
  | .charSet set _ => some (.label set)
  | .alt [] _ => some .disconnected
  | _ => none

private theorem set_fresh (arena : Arena) (state : State) :
    (arena ++ [blank, blank]).set arena.length state = arena ++ [state, blank] := by
  induction arena with
  | nil => rfl
  | cons head tail ih =>
    change head :: (tail ++ [blank, blank]).set tail.length state = _
    rw [ih]
    rfl

theorem build_contract (resources : Resources) (arena : Arena) (kind : Kind)
    (wf : ArenaWF resources arena) (slots : arena.length + 2 ≤ resources.stateSlots)
    (word : arena.length + 2 ≤ resources.wordMax)
    (edgeRoom : needsEdge kind = true → edgeCount arena < resources.edgeSlots)
    (goodLabel : checkLabel kind = true) :
    let nfa : Nfa := ⟨arena ++ [entryState kind (arena.length + 1), blank],
      arena.length, arena.length + 1⟩
    build resources arena kind = some nfa ∧ NfaWF resources nfa ∧
      ∀ id < arena.length, readState nfa.states id = readState arena id := by
  dsimp only
  let pair := arena ++ [blank, blank]
  obtain ⟨one, wfOne, _, _⟩ := allocate_contract resources arena wf (by omega) (by omega)
  have lenOne : (arena ++ [blank]).length = arena.length + 1 := by simp
  obtain ⟨two, wfTwo, _, _⟩ := allocate_contract resources (arena ++ [blank]) wfOne (by omega) (by omega)
  have twoExact : allocate resources (arena ++ [blank]) = some (arena.length + 1, pair) := by
    simpa only [lenOne, List.append_assoc, List.singleton_append, pair] using two
  have wfPair : ArenaWF resources pair := by
    simpa only [List.append_assoc, List.singleton_append, pair] using wfTwo
  have lenPair : pair.length = arena.length + 2 := by simp [pair]
  have target : arena.length + 1 < pair.length := by omega
  have entry : readState pair arena.length = some blank := by simp [readState, pair]
  have emptyEdges : edgeCount pair = edgeCount arena := by simp [edgeCount, pair, blank]
  have finish (after : Arena) (afterWF : ArenaWF resources after)
      (size : after.length = arena.length + 2) :
      NfaWF resources ⟨after, arena.length, arena.length + 1⟩ := by
    refine ⟨afterWF, ?_, ?_⟩
    · change arena.length < after.length; omega
    · change arena.length + 1 < after.length; omega
  refine ⟨?_, ?_, fresh_region_frame arena _⟩
  · have run (after : Arena) (exact : (match kind with
        | .disconnected => some pair
        | .epsilon => appendEpsilon resources pair arena.length (arena.length + 1)
        | .label set => appendTransition resources pair arena.length (arena.length + 1) set) = some after) :
        build resources arena kind = some ⟨after, arena.length, arena.length + 1⟩ := by
      cases kind with
      | disconnected =>
        have same : pair = after := Option.some.inj exact
        rw [← same]
        simp [build, one, twoExact]
      | epsilon => simp [build, one, twoExact, exact]
      | label set => simp [build, one, twoExact, exact]
    apply run
    cases kind with
    | disconnected => rfl
    | epsilon =>
      have room : edgeCount pair < resources.edgeSlots := by rw [emptyEdges]; exact edgeRoom rfl
      have done := (epsilon_contract resources pair arena.length (arena.length + 1) blank wfPair entry target room).1
      dsimp only [pair] at done
      rw [set_fresh] at done
      exact done
    | label set =>
      cases isEmpty : set.val.isEmpty with
      | true =>
        have empty : set.val = [] := List.isEmpty_iff.mp isEmpty
        simpa only [entryState, isEmpty, ite_true, pair] using
          empty_label_frame resources pair arena.length (arena.length + 1) blank set entry target empty
      | false =>
        have room : edgeCount pair < resources.edgeSlots := by rw [emptyEdges]; apply edgeRoom; simp [needsEdge, isEmpty]
        have done := (transition_contract resources pair arena.length (arena.length + 1) blank set
          wfPair entry target goodLabel isEmpty room).1
        dsimp only [pair] at done
        rw [set_fresh] at done
        simpa only [entryState, isEmpty, Bool.false_eq_true, ite_false, pair, blank, List.nil_append] using done
  · apply finish
    · cases kind with
      | disconnected => exact wfPair
      | epsilon =>
        have room : edgeCount pair < resources.edgeSlots := by rw [emptyEdges]; exact edgeRoom rfl
        have preserved := (epsilon_contract resources pair arena.length (arena.length + 1) blank wfPair entry target room).2.1
        dsimp only [pair] at preserved
        rw [set_fresh] at preserved
        exact preserved
      | label set =>
        cases isEmpty : set.val.isEmpty with
        | true => simpa only [entryState, isEmpty, ite_true] using wfPair
        | false =>
          have room : edgeCount pair < resources.edgeSlots := by rw [emptyEdges]; apply edgeRoom; simp [needsEdge, isEmpty]
          have preserved := (transition_contract resources pair arena.length (arena.length + 1) blank set
            wfPair entry target goodLabel isEmpty room).2.1
          dsimp only [pair] at preserved
          rw [set_fresh] at preserved
          simpa only [entryState, isEmpty, Bool.false_eq_true, ite_false, blank, List.nil_append] using preserved
    · simp

def AdmittedLabel (kind : Kind) (input : Option Scalar) : Prop :=
  match kind, input with
  | .epsilon, none => True
  | .label set, some value => ∃ interval ∈ set.val, interval.lo ≤ value.val ∧ value.val ≤ interval.hi
  | _, _ => False

theorem stored_entry_edge (kind : Kind) (exit target : Nat) (input : Option Scalar) :
    (match input with
      | none => target ∈ (entryState kind exit).epsilon
      | some value => ∃ transition ∈ (entryState kind exit).transitions,
          transition.target = target ∧ ∃ interval ∈ transition.label.val,
            interval.lo ≤ value.val ∧ value.val ≤ interval.hi) ↔
      target = exit ∧ AdmittedLabel kind input := by
  cases kind with
  | disconnected => cases input <;> simp [entryState, AdmittedLabel, blank]
  | epsilon => cases input <;> simp [entryState, AdmittedLabel]
  | label set =>
    cases empty : set.val.isEmpty with
    | false => cases input <;> simp [entryState, empty, AdmittedLabel, eq_comm]
    | true =>
      have noIntervals : set.val = [] := List.isEmpty_iff.mp empty
      cases input <;> simp [entryState, AdmittedLabel, blank, noIntervals]

private theorem path_initial {α σ : Type} {edges : σ → Option α → σ → Prop}
    {start stop : σ} {word : List α} (path : EPath edges start word stop) :
    (start = stop ∧ word = []) ∨
      ∃ label middle rest, edges start label middle ∧ EPath edges middle rest stop ∧ word = label.toList ++ rest := by
  cases path with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step label edge tail => exact Or.inr ⟨label, _, _, edge, tail, rfl⟩

theorem fragment_language (resources : Resources) (arena : Arena) (kind : Kind)
    (wf : ArenaWF resources arena) (slots : arena.length + 2 ≤ resources.stateSlots)
    (wordBound : arena.length + 2 ≤ resources.wordMax)
    (edgeRoom : needsEdge kind = true → edgeCount arena < resources.edgeSlots)
    (goodLabel : checkLabel kind = true) :
    ∃ nfa, build resources arena kind = some nfa ∧ ∃ valid : NfaWF resources nfa,
      ∀ word, (interpret nfa valid).Accepts word ↔
        ∃ label, word = label.toList ∧ AdmittedLabel kind label := by
  obtain ⟨ran, valid, _⟩ := build_contract resources arena kind wf slots wordBound edgeRoom goodLabel
  let nfa : Nfa := ⟨arena ++ [entryState kind (arena.length + 1), blank], arena.length, arena.length + 1⟩
  refine ⟨nfa, ran, valid, ?_⟩
  let entry : Fin nfa.states.length := ⟨nfa.start, valid.startValid⟩
  let exit : Fin nfa.states.length := ⟨nfa.accept, valid.acceptValid⟩
  let graph := interpret nfa valid
  have entryRead : nfa.states[entry.val] = entryState kind (arena.length + 1) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem entry.isLt]
    simp [nfa, entry]
  have exitRead : nfa.states[exit.val] = blank := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem exit.isLt]
    change (arena ++ [entryState kind (arena.length + 1), blank])[arena.length + 1]? = some blank
    rw [List.getElem?_append_right (by omega)]
    simp
  have different : entry ≠ exit := by
    intro same
    have h := congrArg Fin.val same
    change arena.length = arena.length + 1 at h
    omega
  have outgoing (label : Option Scalar) (target : Fin nfa.states.length) :
      graph.edge entry label target = true ↔ target = exit ∧ AdmittedLabel kind label := by
    rw [interpret_edge_iff valid, StoredEdge.eq_def, entryRead]
    have targetEq : target.val = arena.length + 1 ↔ target = exit := by
      constructor
      · intro same
        apply Fin.ext
        exact same
      · intro same
        exact congrArg Fin.val same
    cases label with
    | none => simpa only [targetEq] using stored_entry_edge kind (arena.length + 1) target.val none
    | some scalar => simpa only [targetEq] using stored_entry_edge kind (arena.length + 1) target.val (some scalar)
  have dead (label : Option Scalar) (target : Fin nfa.states.length) : graph.edge exit label target ≠ true := by
    rw [ne_eq, interpret_edge_iff valid, StoredEdge.eq_def, exitRead]
    cases label <;> simp [blank]
  intro input
  constructor
  · rintro ⟨start, started, stop, stopped, path⟩
    have startEq : start = entry := by simpa [graph, interpret, entry] using started
    have stopEq : stop = exit := by
      apply Fin.ext
      simpa [graph, interpret, exit] using stopped
    subst start
    subst stop
    rcases path_initial path with ⟨same, _⟩ | ⟨label, middle, rest, edge, tail, wordEq⟩
    · exact False.elim (different same)
    · obtain ⟨rfl, member⟩ := (outgoing _ _).mp edge
      rcases path_initial tail with ⟨_, rfl⟩ | ⟨next, target, _, nextEdge, _, _⟩
      · exact ⟨label, by simpa using wordEq, member⟩
      · exact False.elim (dead next target nextEdge)
  · rintro ⟨label, rfl, ok⟩
    exact ⟨entry, by simp [interpret, entry], exit, by simp [interpret, exit],
      EPath.single label ((outgoing label exit).mpr ⟨rfl, ok⟩)⟩

def buildAtom (resources : Resources) (arena : Arena) (source : RustAstAdapter.Expr) : Option Nfa :=
  (kindOf source).bind (build resources arena)

theorem kind_denote {source : RustAstAdapter.Expr} {kind : Kind} (selected : kindOf source = some kind)
    (word : List Scalar) : (∃ label, word = label.toList ∧ AdmittedLabel kind label) ↔ word ∈ source.denote := by
  cases source with
  | empty span | anchorStart span | anchorEnd span =>
    obtain rfl := Option.some.inj selected
    simp [RustAstAdapter.Expr.denote, AdmittedLabel, Option.exists]
  | literal value span =>
    obtain rfl := Option.some.inj selected
    rw [RustAstAdapter.Expr.denote]
    change _ ↔ word = [value]
    constructor
    · rintro ⟨label, wordEq, admitted⟩
      cases label with
      | none => exact False.elim admitted
      | some c =>
        have exactScalar : c = value := by
          apply Subtype.ext
          obtain ⟨interval, member, lower, upper⟩ := admitted
          change interval ∈ [⟨value.val, value.val⟩] at member
          obtain rfl := List.mem_singleton.mp member
          exact Nat.le_antisymm upper lower
        simpa only [exactScalar, Option.toList] using wordEq
    · intro same
      exact ⟨some value, same, by simp [AdmittedLabel, literalLabel]⟩
  | charSet set span =>
    obtain rfl := Option.some.inj selected
    simp only [RustAstAdapter.Expr.denote, List.any_eq_true, Interval.contains_iff]
    constructor
    · rintro ⟨label, wordEq, matched⟩
      cases label with
      | none => exact False.elim matched
      | some c => exact ⟨c, matched, wordEq⟩
    · rintro ⟨c, member, rfl⟩
      exact ⟨some c, rfl, member⟩
  | alt branches span =>
    cases branches with
    | nil =>
      obtain rfl := Option.some.inj selected
      cases word <;> simp [RustAstAdapter.Expr.denote, PublicAst.unionLanguages, AdmittedLabel]
    | cons head tail => cases selected
  | concat | «repeat» => cases selected

theorem atom_contract (resources : Resources) (arena : Arena) (source : RustAstAdapter.Expr)
    (kind : Kind) (selected : kindOf source = some kind)
    (wf : ArenaWF resources arena) (slots : arena.length + 2 ≤ resources.stateSlots)
    (wordBound : arena.length + 2 ≤ resources.wordMax)
    (edgeRoom : needsEdge kind = true → edgeCount arena < resources.edgeSlots)
    (goodLabel : checkLabel kind = true) :
    ∃ nfa, buildAtom resources arena source = some nfa ∧ ∃ valid : NfaWF resources nfa,
      ∀ word, (interpret nfa valid).Accepts word ↔ word ∈ source.denote := by
  obtain ⟨nfa, ran, valid, agrees⟩ := fragment_language resources arena kind wf slots wordBound edgeRoom goodLabel
  exact ⟨nfa, by simpa [buildAtom, selected] using ran, valid,
    fun word => (agrees word).trans (kind_denote selected word)⟩

namespace Controls

def limits : Resources := ⟨3, 1, 2 ^ 64 - 1⟩
def span : RustAstAdapter.Span := ⟨2, 4⟩
def letter : Scalar := ⟨97, by decide⟩

theorem epsilon_uses_two_fresh_cells : buildAtom limits [blank] (.empty span) =
    some ⟨[blank, ⟨[2], []⟩, blank], 1, 2⟩ := by decide +kernel

theorem literal_uses_one_labeled_edge : buildAtom limits [blank] (.literal letter span) =
    some ⟨[blank, ⟨[], [⟨literalLabel letter, 2⟩]⟩, blank], 1, 2⟩ := by decide +kernel

theorem empty_alternative_is_disconnected : buildAtom limits [blank] (.alt [] span) =
    some ⟨[blank, blank, blank], 1, 2⟩ := by decide +kernel

theorem empty_label_is_disconnected : buildAtom limits [blank] (.charSet RustAstAdapter.emptySet span) =
    some ⟨[blank, blank, blank], 1, 2⟩ := by decide +kernel

theorem insufficient_room_rejected : buildAtom limits [blank, blank] (.empty span) = none := by decide +kernel

end Controls

end RegexRel.RustNfaBuilderAtoms
