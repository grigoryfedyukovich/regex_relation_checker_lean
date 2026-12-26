module

public import RegexRel.SourceMatch.Trust.CharsetAdmission12

/-! Complete normal-return value/control projection of the nine blocks of
CharSet::any. Register identities, moves, borrows, drops, call destinations
and argument order are read before the program can be admitted. Callees
stand for their normal-return contracts; their native representation and
allocation semantics remain under E2--E4/E9, not under this theorem. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CharsetAny13

open PublicPin (Body Block pin29880)
open RustCharsetPrimitives (alphabetIntervals u32Max)
open CharsetGraph12 (bodyFor certify)
open RepeatGuard10 (enclosed Switch)

abbrev Ranges := List Interval

/-- The instruction packages correspond to individual MIR basic blocks.
Fixed operands name the actual locals: _5, _4, _3, _9, _6. -/
inductive Instr where
  | universe | copySlice | normalize
  | branch (onFalse onTrue : Nat)
  | singleton (letter : Nat)
  | subtract (swapped : Bool)
  | dropOld | install | ret
  deriving DecidableEq, Repr

def readBlock (b : Block) : Option Instr := do
  if b.statements == [] then
    if b.terminator == "_5 = Alphabet::scalar_intervals(copy _1) -> [return: bb1, unwind unreachable];" then
      return .universe
    else if b.terminator == "_4 = std::slice::<impl [Interval]>::to_vec(copy _5) -> [return: bb2, unwind unreachable];" then
      return .copySlice
    else if b.terminator == "_3 = CharSet::from_u32_intervals(move _4) -> [return: bb3, unwind unreachable];" then
      return .normalize
    else if b.terminator == "drop(_3) -> [return: bb7, unwind unreachable];" then
      return .dropOld
    else
      let text ← enclosed b.terminator "switchInt(copy _2) -> [0: bb" "];"
      let [no, yes] := text.splitOn ", otherwise: bb" | none
      return .branch (← no.toNat?) (← yes.toNat?)
  else if b.statements == ["_7 = &_3;"] then
    let lit ← enclosed b.terminator "_9 = CharSet::singleton(const '" "') -> [return: bb5, unwind unreachable];"
    let letter ← if lit == "\\n" then some 10 else
      match lit.toList with | [c] => some c.toNat | _ => none
    guard (decide (IsScalar letter))
    return .singleton letter
  else if b.statements == ["_8 = &_9;"] then
    let args ← enclosed b.terminator "_6 = CharSet::subtract(" ") -> [return: bb6, unwind unreachable];"
    if args == "move _7, copy _8" then return .subtract false
    else if args == "copy _8, move _7" then return .subtract true
    else none
  else if b.statements == ["_3 = move _6;"] &&
      b.terminator == "drop(_9) -> [return: bb8, unwind unreachable];" then return .install
  else if b.statements == ["_0 = move _3;"] && b.terminator == "return;" then return .ret
  else none

def read (b : Body) : Option (List Instr) := do
  guard (b.signature == "fn charset::<impl at src/charset.rs:26:1: 26:13>::any(_1: Alphabet, _2: bool) -> CharSet {" &&
    b.occurrences == 1)
  b.blocks.mapM readBlock

def canonical : List Instr :=
  [.universe, .copySlice, .normalize, .branch 4 8, .singleton 10,
    .subtract false, .dropOld, .install, .ret]

/-- The call boundary is explicit, including possible failure. The
slice-to-vec operation is identity on values but may fail externally. -/
structure Calls where
  domainRead : Alphabet → Option Ranges
  copySlice : Ranges → Option Ranges
  normalize : Ranges → Option Ranges
  singleton : Nat → Option Ranges
  subtract : Ranges → Ranges → Option Ranges

structure State where
  slice : Option Ranges := none
  vector : Option Ranges := none
  current : Option Ranges := none
  single : Option Ranges := none
  result : Option Ranges := none

/-- Interpret block-by-block; uninitialized/moved values and exhaustion
fail. References in bb4/bb5 are to the live _3/_9 slots; no writes occur
between their establishment and the subtraction call. -/
def run (calls : Calls) (code : List Instr) (mode : Alphabet) (newline : Bool) :
    Nat → Nat → State → Option Ranges
  | 0, _, _ => none
  | fuel+1, pc, s => do
      match ← code[pc]? with
      | .universe =>
        let a ← calls.domainRead mode
        run calls code mode newline fuel 1 {s with slice := some a}
      | .copySlice =>
        let a ← s.slice >>= calls.copySlice
        run calls code mode newline fuel 2 {s with vector := some a}
      | .normalize =>
        let a ← s.vector >>= calls.normalize
        run calls code mode newline fuel 3 {s with vector := none, current := some a}
      | .branch no yes =>
        run calls code mode newline fuel (if newline then yes else no) s
      | .singleton letter =>
        let _ ← s.current
        let a ← calls.singleton letter
        run calls code mode newline fuel 5 {s with single := some a}
      | .subtract swapped =>
        let a ← s.current
        let b ← s.single
        let v ← if swapped then calls.subtract b a else calls.subtract a b
        run calls code mode newline fuel 6 {s with result := some v}
      | .dropOld =>
        let _ ← s.current
        run calls code mode newline fuel 7 {s with current := none}
      | .install =>
        let a ← s.result
        let _ ← s.single
        run calls code mode newline fuel 8 {s with current := some a, result := none, single := none}
      | .ret => s.current

/-- The abstract callee results are the hypotheses, not regenerated
pins. The normalization input comes from the alphabet and the singleton
input comes from the decoded literal. -/
def modelCalls : Calls :=
  ⟨some ∘ alphabetIntervals, some, some ∘ RustCharsetNormalize.normalizeIntervals u32Max,
    fun n => if h : IsScalar n then some (RustCharsetPrimitives.singleton ⟨n,h⟩) else none,
    fun a b => some (RustCharsetSubtract.subtract u32Max a b)⟩

set_option maxHeartbeats 300000 in
theorem canonical_calls (calls : Calls) (mode : Alphabet) (newline : Bool)
    (domain : calls.domainRead mode = some (alphabetIntervals mode))
    (copy : calls.copySlice (alphabetIntervals mode) = some (alphabetIntervals mode))
    (norm : calls.normalize (alphabetIntervals mode) = some (alphabetIntervals mode))
    (single : calls.singleton 10 = some (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline))
    (sub : calls.subtract (alphabetIntervals mode) (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline) =
      some (RustCharsetAlphabet.complement mode (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline)))
    (k : Nat) :
    run calls canonical mode newline (9+k) 0 {} = some (RustCharsetAlphabet.dotIntervals mode newline) := by
  rw [Nat.add_comm 9 k]
  rw [run.eq_2]
  simp only [List.getElem?_cons_zero, canonical, Option.bind_eq_bind, Option.bind_some, domain]
  rw [run.eq_2]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, copy]
  rw [run.eq_2]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, norm]
  rw [run.eq_2]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some]
  cases newline with
  | true =>
    simp only [↓reduceIte]
    rw [run.eq_2]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run.eq_2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, single]
    rw [run.eq_2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some,
      Bool.false_eq_true, ↓reduceIte, sub]
    rw [run.eq_2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some]
    rw [run.eq_2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some]
    rw [run.eq_2]
    rfl


theorem normalize_domain (mode : Alphabet) :
    RustCharsetNormalize.normalizeIntervals u32Max (alphabetIntervals mode) = alphabetIntervals mode := by
  have h : MatchRelA3Charset.pinnedAlphabet.intervals mode = alphabetIntervals mode := by cases mode <;> rfl
  simpa only [MatchRelA3Charset.pinned_normalize_exact, h] using MatchRelA3Charset.pinned_domain_exact mode


theorem model_exact (mode : Alphabet) (newline : Bool) (k : Nat) :
    run modelCalls canonical mode newline (9+k) 0 {} =
      some (RustCharsetAlphabet.dotIntervals mode newline) := by
  apply canonical_calls
  · rfl
  · rfl
  · change some (RustCharsetNormalize.normalizeIntervals u32Max (alphabetIntervals mode)) = _
    rw [normalize_domain]
  · rfl
  · rfl

def decodeBodies (bodies : List Body) : Option {code : List Instr // code = canonical} := do
  let body ← bodyFor pin29880 bodies
  certify canonical (read body)

def admit (bodies : List Body) : Bool := (decodeBodies bodies).isSome

/-- Reuse the admitted subtraction interpreter rather than replace its
return by an independently supplied value. -/
def linkedCalls (p : CharsetAdmission12.Program) : Calls :=
  { modelCalls with subtract := fun a b => (p.subtract.val.run a b).toOption }

theorem linked_exact (p : CharsetAdmission12.Program) (mode : Alphabet) (newline : Bool) (k : Nat) :
    run (linkedCalls p) canonical mode newline (9+k) 0 {} =
      some (RustCharsetAlphabet.dotIntervals mode newline) := by
  apply canonical_calls
  · rfl
  · rfl
  · change some (RustCharsetNormalize.normalizeIntervals u32Max (alphabetIntervals mode)) = _
    rw [normalize_domain]
  · rfl
  · change (p.subtract.val.run (alphabetIntervals mode) (RustCharsetPrimitives.singleton RustCharsetAlphabet.newline)).toOption = _
    rw [p.complement_exact]
    rfl

theorem read_exact {body : Body} {code : List Instr} (_h : read body = some code)
    (accepted : code = canonical) (mode : Alphabet) (newline : Bool) :
    ∃ n, ∀ k, run modelCalls code mode newline (n+k) 0 {} =
      some (RustCharsetAlphabet.dotIntervals mode newline) := by
  subst code
  exact ⟨9, model_exact mode newline⟩

structure Image (rows : List String) where
  body : Body
  code : {code : List Instr // code = canonical}
  selected : bodyFor pin29880 Fix04.PublicPin.pinBodies = some body
  decoded : read body = some code.val
  bound : PublicPin.Bound body rows

def load (rows : List String) : Option (Image rows) := do
  match h : bodyFor pin29880 Fix04.PublicPin.pinBodies with
  | none => none
  | some b =>
    match hc : certify canonical (read b) with
    | none => none
    | some c =>
      if hb : b.check rows = true then
        some ⟨b,c,h,CharsetGraph12.certify_read hc,Body.check_iff.mp hb⟩
      else none

theorem Image.exact (im : Image rows) (mode : Alphabet) (newline : Bool) (k : Nat) :
    run modelCalls im.code.val mode newline (9+k) 0 {} =
      some (RustCharsetAlphabet.dotIntervals mode newline) := by
  rw [im.code.property]; exact model_exact mode newline k

theorem Image.linked (im : Image rows) (p : CharsetAdmission12.Program)
    (mode : Alphabet) (newline : Bool) (k : Nat) :
    run (linkedCalls p) im.code.val mode newline (9+k) 0 {} =
      some (RustCharsetAlphabet.dotIntervals mode newline) := by
  rw [im.code.property]; exact linked_exact p mode newline k



end RegexRel.SourceMatch.Trust.CharsetAny13
