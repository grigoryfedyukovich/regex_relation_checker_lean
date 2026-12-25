module

public import RegexRel.SourceMatch.Trust.ClassCode12
public import RegexRel.SourceMatch.Trust.Repetition

/-! Execute the decoded decision regions over the typed values written by the
normal-return calls. The class loop below plugs these regions into its existing
cursor, token meaning and diagnostic contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassExec12

open ClassCode12 (Head Range Atom Negation Probe Test ScalarSource boolBranch)
open RepeatGuard10 (Comparison Switch)
open RustParserStream (Entry peek peekN sourceSpan)
open RustParserClass (ClassWalk)
open RegexSourceLanguage (Policy ClassToken ClassItem Escape)
open ParserSites (Result Hit)

def optionTag (item : Option α) : Nat := if item.isSome then 1 else 0

def head (code : Head) (seen : Bool) (item : Option Entry) : Nat :=
  let target := code.option.target (optionTag item)
  if target = 16 then
    match item with
    | none => 30
    | some e =>
      let target := code.bracket.target ⟨e.character, default, default⟩
      if target = 18 then boolBranch code.seen seen else target
  else target

def atomEdge (code : Atom) (seen : Bool) (ch : Char) : Nat :=
  let values := ⟨ch, default, default⟩
  let target := code.bracket.target values
  let target := if target = 10 then boolBranch code.seen seen else target
  if target = 13 then code.slash.target values else target

def rangeEdge (code : Range) (left right : Option Char) : Nat :=
  let target := code.left.target (optionTag left)
  if target = 52 then
    let target := code.right.target (optionTag right)
    if target = 53 then
      match left, right with
      | some a, some b => code.order.target ⟨default, a, b⟩
      | _, _ => 30
    else target
  else target

theorem char_scalar_eq (a b : Char) : (a.toNat == b.toNat) = (a == b) := by
  by_cases h : a = b
  · simp [h]
  · simp [beq_eq_false_iff_ne.mpr h,
      beq_eq_false_iff_ne.mpr (Char.toNat_inj.not.mpr h)]

theorem char_scalar_lt (a b : Char) : a.toNat < b.toNat ↔ a < b :=
  UInt32.lt_iff_toNat_lt.symm

def negated (code : Negation) (s : String) (start : Nat) : Bool :=
  let item := peek s (start + 1)
  let target := code.peek.target (optionTag item)
  let target := if target = 3 then
      match item with
      | some e => code.marker.target e.character.toNat
      | none => 30
    else target
  boolBranch code.bump (target == 4) == 6

theorem negated_exact (s : String) (start : Nat) :
    negated Negation.canonical s start = ClassLoop.negated ClassLoop.control s start := by
  rw [negated, ClassLoop.negated]
  cases peek s (start + 1) with
  | none => rfl
  | some e =>
    have marker : (e.character.toNat == 94) = (e.character == '^') := char_scalar_eq e.character '^'
    cases h : e.character == '^' <;>
      simp [Negation.canonical, optionTag, Switch.target, boolBranch, ClassCode12.boolTag,
        ClassLoop.control, Repetition.Table.edge, List.lookup, marker, h]

/-- `peek_n(1)` is reached only when the first peek yields the dash arm.
The two intervening boolean registers are set by the checked branch arms. -/
def look (code : Probe) (s : String) (i : Nat) : Bool :=
  let here := peek s i
  let mark := code.peek.target (optionTag here)
  let mark := if mark = 35 then
      match here with
      | some e => code.dash.target e.character.toNat
      | none => 30
    else mark
  if boolBranch code.aheadEntry (mark == 36) = 38 then
    let next := peekN s i 1
    let stop := code.ahead.target (optionTag next)
    let stop := if stop = 41 then
        match next with
        | some e => code.endChar.target e.character.toNat
        | none => 30
      else stop
    boolBranch code.extend (stop == 42) == 44
  else false

theorem look_exact (s : String) (i : Nat) :
    look Probe.canonical s i = ClassLoop.look ClassLoop.rangeControl s i := by
  rw [look, ClassLoop.look]
  cases peek s i with
  | none => rfl
  | some e =>
    have dash : (e.character.toNat == 45) = (e.character == '-') := char_scalar_eq e.character '-'
    cases h : e.character == '-' with
    | false =>
      simp [Probe.canonical, optionTag, Switch.target, boolBranch, ClassCode12.boolTag,
        ClassLoop.rangeControl, Repetition.Table.edge, List.lookup, dash, h]
    | true =>
      cases peekN s i 1 with
      | none =>
        simp [Probe.canonical, optionTag, Switch.target, boolBranch, ClassCode12.boolTag,
          ClassLoop.rangeControl, Repetition.Table.edge, List.lookup, dash, h]
      | some next =>
        have bracket : (next.character.toNat == 93) = (next.character == ']') :=
          char_scalar_eq next.character ']'
        cases k : next.character == ']' <;>
          simp [Probe.canonical, optionTag, Switch.target, boolBranch, ClassCode12.boolTag,
            ClassLoop.rangeControl, Repetition.Table.edge, List.lookup, dash, h, bracket, k]

theorem head_exact (seen : Bool) (item : Option Entry) :
    head Head.canonical seen item = ClassLoop.head ClassLoop.control seen item := by
  cases item with
  | none => rfl
  | some e =>
    have scalar : (e.character.toNat == 93) = (e.character == ']') :=
      char_scalar_eq e.character ']'
    rw [ClassLoop.head_present]
    cases seen <;>
      cases h : e.character == ']' <;>
      simp [head, optionTag, Head.canonical, Test.target, ScalarSource.eval, Comparison.eval,
        Switch.target, boolBranch, ClassCode12.boolTag, scalar, h]

theorem atom_edge_exact (seen : Bool) (ch : Char) :
    atomEdge Atom.canonical seen ch = ClassLoop.atomEdge ClassLoop.atomControl seen ch := by
  have bracket : (ch.toNat == 93) = (ch == ']') := char_scalar_eq ch ']'
  have slash : (ch.toNat == 92) = (ch == '\\') := char_scalar_eq ch '\\'
  cases seen <;> by_cases close : ch = ']' <;> by_cases escape : ch = '\\' <;>
    simp [atomEdge, ClassLoop.atomEdge, ClassLoop.atomControl, Atom.canonical,
      Test.target, ScalarSource.eval, Comparison.eval, Switch.target, boolBranch,
      ClassCode12.boolTag, bracket, slash, close, escape]

structure AtomFields where
  set : CharClass
  literal : Option Char
  span : RustAstAdapter.Span

def AtomFields.from (span : RustAstAdapter.Span) : Escape → AtomFields
  | .literal c => ⟨RegexRel.literal c.toNat, some c, span⟩
  | .charSet set => ⟨set, none, span⟩

/-- Normal-return contracts for the two outgoing parser calls. An escaped
value arrives with its own span, while the raw path keeps the consumed
scalar's span. -/
def atomValue (code : Atom) (seen : Bool) (ch : Char) (span : RustAstAdapter.Span)
    (validate : Char → RustAstAdapter.Span → Except ε Unit)
    (escape : Bool → Except ε (Escape × RustAstAdapter.Span)) :
    Option (Except ε AtomFields) :=
  match atomEdge code seen ch with
  | 11 => some (.ok (AtomFields.from span (.literal ']')))
  | 14 => some ((escape true).map (fun (value, occupied) =>
      AtomFields.from occupied value))
  | 15 => some ((validate ch span).map (fun _ => AtomFields.from span (.literal ch)))
  | _ => none

theorem atom_value_exact (seen : Bool) (ch : Char) (span : RustAstAdapter.Span)
    (validate : Char → RustAstAdapter.Span → Except ε Unit)
    (escape : Bool → Except ε (Escape × RustAstAdapter.Span)) :
    atomValue Atom.canonical seen ch span validate escape =
      if ch = ']' ∧ seen = false then some (.ok (AtomFields.from span (.literal ']')))
      else if ch = '\\' then
        some ((escape true).map (fun (value, occupied) => AtomFields.from occupied value))
      else some ((validate ch span).map (fun _ => AtomFields.from span (.literal ch))) := by
  rw [atomValue, atom_edge_exact]
  cases seen <;> by_cases close : ch = ']' <;> by_cases slash : ch = '\\' <;>
    simp [ClassLoop.atomEdge, ClassLoop.atomControl, close, slash]

def token (code : Atom) (s : String) (seen : Bool) (i : Nat) : Option (ClassToken × Nat) := do
  let e ← peek s i
  match atomEdge code seen e.character with
  | 11 => return (.raw ']', i + 1)
  | 14 =>
    let next ← peekN s i 1
    return (.escaped next.character, i + 2)
  | 15 => return (.raw e.character, i + 1)
  | _ => none

theorem token_exact (s : String) (seen : Bool) (i : Nat) :
    token Atom.canonical s seen i = ClassLoop.token ClassLoop.atomControl s seen i := by
  simp only [token, ClassLoop.token, atom_edge_exact]
  rfl

def literalField : Escape → Option Char
  | .literal c => some c
  | .charSet _ => none

theorem literal_field_exact (span : RustAstAdapter.Span) (e : Escape) :
    literalField e = (AtomFields.from span e).literal := by
  cases e <;> rfl

def combine (code : Range) (s : String) (i j k : Nat) (left right : Escape) :
    Except Hit CharClass :=
  match rangeEdge code (literalField left) (literalField right), left, right with
  | 57, .literal a, .literal b => .ok (.interval ⟨a.toNat, b.toNat⟩)
  | 56, .literal a, .literal b => .error ⟨.reversedRange, .invalid
      ⟨MatchCLI.place (sourceSpan s i k), MatchCLI.reversed a b, .general⟩⟩
  | _, _, _ => .error ⟨.nonLiteralRange, .declined
      ⟨"character-class ranges require literal endpoints",
        MatchCLI.place (sourceSpan s j k), .general⟩⟩

theorem range_literal_edge (left right : Char) :
    rangeEdge Range.canonical (some left) (some right) = if left > right then 56 else 57 := by
  have cmp := char_scalar_lt right left
  by_cases reversed : left > right
  · have scalar : right.toNat < left.toNat := cmp.mpr reversed
    simp [rangeEdge, Range.canonical, optionTag, Test.target, Comparison.eval,
      ScalarSource.eval, Switch.target, boolBranch, ClassCode12.boolTag, reversed, scalar]
  · have scalar : ¬ right.toNat < left.toNat := fun h => reversed (cmp.mp h)
    simp [rangeEdge, Range.canonical, optionTag, Test.target, Comparison.eval,
      ScalarSource.eval, Switch.target, boolBranch, ClassCode12.boolTag, reversed, scalar]

theorem equal_endpoints (c : Char) :
    rangeEdge Range.canonical (some c) (some c) = 57 := by
  simp [range_literal_edge]

theorem combine_exact (s : String) (i j k : Nat) (a b : Escape) :
    combine Range.canonical s i j k a b = ClassLoop.combine ClassLoop.control s i j k a b := by
  cases a <;> cases b <;> try rfl
  rename_i left right
  unfold combine
  simp only [literalField, range_literal_edge]
  by_cases outOfOrder : left > right <;> simp [ClassLoop.combine, ClassLoop.control, outOfOrder]

def item (code : Atom) (probe : Probe) (s : String) (seen : Bool) (i : Nat) :
    Option (ClassItem × Nat) := do
  let (a, j) ← token code s seen i
  if look probe s j then
    let (b, k) ← token code s true (j + 1)
    return (.range a b, k)
  else return (.unit a, j)

theorem item_exact (s : String) (seen : Bool) (i : Nat) :
    item Atom.canonical Probe.canonical s seen i = ClassLoop.item ClassLoop.control s seen i := by
  simp only [item, ClassLoop.item, show ClassLoop.control.atom = ClassLoop.atomControl from rfl,
    show ClassLoop.control.range = ClassLoop.rangeControl from rfl, token_exact, look_exact]

def interpret (code : Range) (p : Policy) (s : String) (first : Bool) (i k : Nat) :
    ClassItem → Except Hit CharClass
  | .unit a => do
    match ← ParserSites.inspectToken p first a (sourceSpan s i k) with
    | .literal c => return literal c.toNat
    | .charSet set => return set
  | .range a b => do
    let j := i + a.spelling.length
    let left ← ParserSites.inspectToken p first a (sourceSpan s i j)
    let right ← ParserSites.inspectToken p false b (sourceSpan s (j + 1) k)
    combine code s i j k left right

theorem interpret_exact (p : Policy) (s : String) (first : Bool) (i k : Nat) (a : ClassItem) :
    interpret Range.canonical p s first i k a =
      ClassLoop.interpret ClassLoop.control p s first i k a := by
  cases a <;> simp only [interpret, ClassLoop.interpret,
    show ClassLoop.control.left = ⟨31,32⟩ from rfl,
    show ClassLoop.control.right = ⟨49,50⟩ from rfl, ClassLoop.resume_exact, combine_exact]
  rfl

def walk (h : Head) (a : Atom) (r : Range) (q : Probe) (p : Policy) (s : String) (start : Nat) :
    Nat → Bool → Nat → Result ClassWalk
  | 0, _, i => .error (ParserSites.bad .unterminatedClass (sourceSpan s start i)
      "unterminated character class")
  | fuel + 1, seen, i =>
    match head h seen (peek s i) with
    | 17 => .error (ParserSites.bad .unterminatedClass (sourceSpan s start i)
        "unterminated character class")
    | 19 => .ok ⟨[], i + 1⟩
    | 27 =>
      match item a q s seen i with
      | none => .error (ParserSites.incomplete p s (!seen) i)
      | some (tok, k) =>
        match interpret r p s (!seen) i k tok with
        | .error hit => .error ⟨⟨hit.why, sourceSpan s i k⟩, hit.output⟩
        | .ok set => (walk h a r q p s start fuel true k).map
            (fun tail => ⟨(tok, set) :: tail.entries, tail.stop⟩)
    | _ => .error (ParserSites.abortAt s i)

theorem walk_exact (p : Policy) (s : String) (start fuel : Nat) (seen : Bool) (i : Nat) :
    walk Head.canonical Atom.canonical Range.canonical Probe.canonical p s start fuel seen i =
      ClassLoop.walk ClassLoop.control p s start fuel seen i := by
  induction fuel generalizing seen i with
  | zero => rfl
  | succ fuel ih =>
    simp only [walk, ClassLoop.walk, head_exact, item_exact, interpret_exact, ih]
    rfl

end RegexRel.SourceMatch.Trust.ClassExec12
