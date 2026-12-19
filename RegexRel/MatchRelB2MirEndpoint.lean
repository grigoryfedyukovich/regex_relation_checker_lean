module

public import RegexRel.MatchRelB2MirShorthandRefine
public import RegexRel.MatchRelD2MirClassBridge

@[expose] public section
namespace RegexRel.MatchRelB2MirEndpoint

open ParserSites
open MatchRelA3Charset (intervalBox pinnedUnion pinnedSubtract pinnedIntersect prepareCapturedClass)
open RegexSourceLanguage (Policy ClassItem)
open RustParserRecursive (Parsed nextChar)
open RustParserStream (sourceSpan)
open RustParserLeaves (Failure)
open RustAstAdapter (Expr)
open MatchRelB2MirShorthandRefine (NativeLeaf)

structure Address where
  value : UInt64
  aligned : value &&& (intervalBox.alignment - 1) = 0
  live : value ≠ 0

def defaultAddress : Address := ⟨8, by decide, by decide⟩

def confirmed {ε α : Type} (out : Except ε α) (ok : ∃ x, out = .ok x) : α :=
  match observed : out with
  | .ok x => x
  | .error _ => False.elim (by obtain ⟨x, result⟩ := ok; cases result)

theorem confirmed_ok {ε α : Type} (out : Except ε α) (x : α) (h : out = .ok x)
    (ok : ∃ x, out = .ok x) : confirmed out ok = x := by
  subst out
  rfl

theorem native_shape (p : Policy) (input : String) (cursor : Nat) (out : NativeLeaf)
    (read : (RustParserLeaves.parseEscape p false input cursor).map (NativeLeaf.encode p) = .ok out)
    (ranges : List Interval) (rhs : out.value = .inr ranges) : RustIntervals.Normalized ranges := by
  cases src : RustParserLeaves.parseEscape p false input cursor with
  | error f => rw [src] at read; cases read
  | ok old =>
    obtain ⟨lexical, span, next⟩ := old
    rw [src, Except.map] at read
    cases read
    cases lexical with
    | literal c => cases rhs
    | charSet set =>
      have same : RustCharsetAlphabet.encodeClass p.alphabet set = ranges := Sum.inr.inj rhs
      rw [← same]
      apply (RustCharsetAlphabet.encode_class_correct p.alphabet set _).2.1
      exact RustParserLeaves.parsed_escape_set_fits p false input cursor set span next src

def makeParsed (out : Except Failure NativeLeaf)
    (normal : ∀ x ranges, out = .ok x → x.value = .inr ranges → RustIntervals.Normalized ranges) :
    Except Failure Parsed :=
  match out with
  | .error f => .error f
  | .ok ⟨.inl c, span, next⟩ => .ok ⟨.literal (RustDebugChar.ofChar c) span, next⟩
  | .ok ⟨.inr ranges, span, next⟩ =>
    let shape := normal _ ranges rfl rfl
    .ok ⟨.charSet ⟨ranges, shape.wellFormed, shape.separated⟩ span, next⟩

def escapeBody (address : Address) (p : Policy) (input : String) (slash : Nat) : Except Failure Parsed :=
  let decoded := MatchRelB2MirShorthandRefine.read p (some address.value) false input (slash + 1)
  let exactRun := MatchRelB2MirShorthandRefine.native_read_exact p address.value
    address.aligned address.live false input (slash + 1)
  let observed := confirmed decoded ⟨_, exactRun⟩
  makeParsed observed (fun x ranges proof shape =>
    native_shape p input (slash + 1) x ((confirmed_ok decoded _ exactRun _).symm.trans proof) ranges shape)

theorem escapeBody_exact (address : Address) (p : Policy) (input : String) (slash : Nat) :
    escapeBody address p input slash = RustParserRecursive.escapeNode p input slash := by
  unfold escapeBody RustParserRecursive.escapeNode
  dsimp only
  split
  all_goals
    rename_i read
    have run := MatchRelB2MirShorthandRefine.native_read_exact p address.value
      address.aligned address.live false input (slash + 1)
    have actual := confirmed_ok _ _ run ⟨_, run⟩
    have value := actual.trans (congrArg (Except.map (NativeLeaf.encode p)) read)
    unfold makeParsed
    split <;> simp_all [NativeLeaf.encode, Except.map]

def escapeNode (address : Address) (p : Policy) (input : String) (slash : Nat) : Result Parsed :=
  annotate (fun error => lexical error.reason error.span ((nextChar input (slash + 1)).getD '\\'))
    (escapeBody address p input slash)

theorem escape_node_exact (address : Address) (p : Policy) (input : String) (slash : Nat) :
    escapeNode address p input slash = escapeAt p input slash := by
  rw [escapeNode, escapeAt, escapeBody_exact]

def itemRanges (address : Address) (p : Policy) (entry : ClassItem × CharClass) :
    Except (MatchRelA3Charset.Fault ⊕ MatchRelA3Charset.SetFault) (List Interval) := do
  let regular := RustCharsetAlphabet.encodeClass p.alphabet entry.2
  match entry.1 with
  | .unit (.escaped c) =>
    let lowered ← MatchRelB2MirShorthandCaptured.captured.run p (some address.value) c
    pure (lowered.getD regular)
  | _ => pure regular

theorem item_ranges_exact (address : Address) (p : Policy) (first : Bool) (item : ClassItem)
    (value : CharClass) (meaning : item.meaning p first = .ok value) :
    itemRanges address p (item, value) = .ok (RustCharsetAlphabet.encodeClass p.alphabet value) := by
  cases item with
  | range _ _ => rfl
  | unit token =>
    cases token with
    | raw _ => rfl
    | escaped c =>
      simp only [itemRanges, MatchRelB2MirShorthandRefine.captured_dispatch p address.value
        address.aligned address.live true c,
        MatchRelB2MirEscapeCaptured.captured_escape_operands, MatchRelB2MirEscape.standard_dispatch,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
      cases e : RegexSourceLanguage.escape true c with
      | error _ => rfl
      | ok result =>
        cases result with
        | literal _ => rfl
        | charSet set =>
          have same : set = value := by
            simpa [ClassItem.meaning, RegexSourceLanguage.ClassToken.meaning, e,
              Bind.bind, Except.bind, Pure.pure, Except.pure] using meaning
          subst value
          rfl

theorem scan_ranges (address : Address) {p : Policy} {input : String}
    {seen : Bool} {cursor stop : Nat} {entries : List (ClassItem × CharClass)}
    (trace : RustParserClass.Trace p input seen cursor entries stop) :
    entries.mapM (itemRanges address p) =
      .ok (entries.map fun e => RustCharsetAlphabet.encodeClass p.alphabet e.2) := by
  induction trace with
  | close => rfl
  | @add seen cursor next stop item value entry rest _ _ _ meaning _ ih =>
    rw [List.mapM_cons, item_ranges_exact address p (!seen) item value meaning, ih]
    rfl

theorem entries_trace (p : Policy) (input : String) (i : Nat) (negated : Bool)
    (scan : RustParserClass.ClassWalk)
    (h : MatchRelB2MirClassCaptured.captured.entries p input i = .ok (negated, scan)) :
    RustParserClass.Trace p input false (i + if RustParserClass.startsNegated input i then 2 else 1)
      scan.entries scan.stop := by
  have neg : MatchRelB2MirClassCaptured.captured.isNegated input i = RustParserClass.startsNegated input i := by
    rw [MatchRelB2MirClassCaptured.captured_class_operands]
    rfl
  rw [MatchRelB2MirClass.ClassPlan.entries, neg] at h
  dsimp only at h
  rw [MatchRelB2MirClassRefine.walk_exact] at h
  cases read : walkAt p input i (input.toList.length + 1) false
      (i + if RustParserClass.startsNegated input i then 2 else 1) with
  | error f => rw [read] at h; cases h
  | ok result =>
    rw [read] at h
    change Except.ok (RustParserClass.startsNegated input i, result) = .ok (negated, scan) at h
    cases h
    have raw := (walk_eq p input i (input.toList.length + 1) false
      (i + if RustParserClass.startsNegated input i then 2 else 1)).symm.trans
        (congrArg forget read)
    exact RustParserClass.walk_trace _ _ _ _ _ _ _ raw

def classFinish (address : Address) (p : Policy) (input : String) (i : Nat) (negated : Bool)
    (scan : RustParserClass.ClassWalk)
    (h : MatchRelB2MirClassCaptured.captured.entries p input i = .ok (negated, scan)) : List Interval :=
  let ranges := scan.entries.mapM (itemRanges address p)
  let exactRanges := scan_ranges address (entries_trace p input i negated scan h)
  let actual := confirmed ranges ⟨_, exactRanges⟩
  let set := prepareCapturedClass pinnedUnion pinnedSubtract pinnedIntersect p.alphabet negated actual
  let exactSet : set = .ok (RustParserClass.finish p negated scan.entries) := by
    dsimp only [set, actual]
    rw [confirmed_ok ranges _ exactRanges _]
    exact MatchRelA3Charset.captured_class_exact p negated scan.entries
      (MatchRelB2MirClassRefine.captured_class_entries p input i negated scan h).2
  confirmed set ⟨_, exactSet⟩

theorem class_finish_exact (address : Address) (p : Policy) (input : String) (i : Nat)
    (negated : Bool) (scan : RustParserClass.ClassWalk)
    (h : MatchRelB2MirClassCaptured.captured.entries p input i = .ok (negated, scan)) :
    classFinish address p input i negated scan h =
      MatchRelD2MirClassBridge.finishCaptured p negated scan.entries := by
  unfold classFinish
  rw [MatchRelD2MirClassBridge.source_class_finish_exact p input i negated scan h]
  apply confirmed_ok
  rw [confirmed_ok _ _ (scan_ranges address (entries_trace p input i negated scan h)) _]
  exact MatchRelA3Charset.captured_class_exact p negated scan.entries
    (MatchRelB2MirClassRefine.captured_class_entries p input i negated scan h).2

def classResult (address : Address) (p : Policy) (input : String) (i : Nat) : Result (List Interval × Nat) :=
  match scanned : MatchRelB2MirClassCaptured.captured.entries p input i with
  | .error fault => .error fault
  | .ok (negated, scan) => .ok (classFinish address p input i negated scan scanned, scan.stop)

theorem class_result_exact (address : Address) (p : Policy) (input : String) (i : Nat) :
    classResult address p input i = bracketAt p input i := by
  rw [← MatchRelD2MirClassBridge.source_class_bracket_exact p input i]
  unfold classResult MatchRelB2MirClass.ClassPlan.bracket
  split
  · rename_i fault h
    rw [h]
    rfl
  · rename_i negated scan h
    rw [class_finish_exact address p input i negated scan h, h]
    rfl

def classNode (address : Address) (p : Policy) (input : String) (i : Nat) : Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass p input i (classResult address p input i)
    (class_result_exact address p input i)

theorem class_node_exact (address : Address) (p : Policy) (input : String) (i : Nat) :
    classNode address p input i = MatchRelB2MirClassRefine.classNode p input i := by
  rw [MatchRelB2MirClassRefine.class_node_exact]
  exact MatchRelB2MirClassRefine.decode_class_exact p input i _ _

def atom (a : Address) (p : Policy) (input : String) (inner : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  if nextChar input i = some '[' then classNode a p input i
  else if nextChar input i = some '\\' then escapeNode a p input i
  else MatchRelB2MirGroupRefine.atom p input inner i

theorem atom_exact (a : Address) (p : Policy) (input : String) (inner : Nat → Result Parsed) (i : Nat) :
    atom a p input inner i = MatchRelB2MirClassRefine.atom p input inner i := by
  unfold atom MatchRelB2MirClassRefine.atom
  by_cases bracket : nextChar input i = some '['
  · simp [bracket, class_node_exact]
  · rw [ite_eq_right bracket, ite_eq_right bracket]
    by_cases slash : nextChar input i = some '\\'
    · simp [slash, escape_node_exact, MatchRelB2MirEscapeRefine.atom, MatchRelB2MirEscapeRefine.escape_node_exact]
    · rw [ite_eq_right slash, MatchRelB2MirGroupRefine.atom_exact, MatchRelB2MirFullParser.atom_exact]
      simp [MatchRelB2MirClassRefine.atom, bracket]

def layer (address : Address) (p : Policy) (input : String) : Nat → Layer
  | 0 => ⟨fun i => .error (abortAt input i), fun i => .error (abortAt input i),
      fun i => .error (abortAt input i), fun i => .error (abortAt input i)⟩
  | fuel + 1 =>
    let prev := layer address p input fuel
    let grammar := MatchRelB2MirGrammarCaptured.captured
    let count := MatchRelB2MirCountCaptured.captured
    ⟨atom address p input prev.alt, MatchRelB2MirCountRefine.concatWith count grammar p input prev.leaf prev.cat,
      grammar.branches input prev.cat prev.branches, MatchRelB2MirGrammar.alternate input prev.cat prev.branches⟩

theorem layer_exact (address : Address) (p : Policy) (input : String) (fuel : Nat) :
    layer address p input fuel = MatchRelB2MirClassRefine.layer p input fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [layer, MatchRelB2MirClassRefine.layer, ih]
    dsimp only
    congr 1
    funext i
    exact atom_exact address p input _ i

def fullAlt (address : Address := defaultAddress) : MatchRelB2MirParse.Alt := fun p =>
  (layer address p.policy p.input (6 * (p.input.toList.length + 1))).alt p.pos

theorem full_alt_exact (address : Address) : fullAlt address = MatchRelB2MirClassRefine.classAlt := by
  funext p
  unfold fullAlt MatchRelB2MirClassRefine.classAlt
  rw [layer_exact]

def inner (p : Policy) (input : String) (address : Address := defaultAddress) : Result Parsed :=
  MatchRelB2MirAnchorWalk.inner MatchRelB2MirCaptured.captured (fullAlt address) p input

theorem inner_exact (p : Policy) (input : String) (address : Address) :
    inner p input address = MatchRelB2MirCaptured.captured.inner MatchRelB2MirClassRefine.classAlt p input := by
  unfold inner MatchRelB2MirAnchorWalk.inner MatchRelB2MirParse.Plan.inner
  simp only [full_alt_exact, MatchRelB2MirAnchorWalk.finish, MatchRelB2MirParse.Plan.anchor,
    MatchRelB2MirAnchorWalk.validate_exact]
  rfl

def parse (p : Policy) (input : String) (address : Address := defaultAddress) :
    Except MatchRelB2MirParse.Error Expr :=
  match inner p input address with
  | .ok x => .ok x.expr
  | .error fault => .error (MatchRelB2MirCaptured.captured.withDefaultHint (MatchRelB2MirWire.nativeError fault))

theorem parse_exact (p : Policy) (input : String) (address : Address) :
    parse p input address = MatchRelB2MirClassRefine.publicParse p input := by
  unfold parse MatchRelB2MirClassRefine.publicParse
  rw [inner_exact]
  rfl


end RegexRel.MatchRelB2MirEndpoint
