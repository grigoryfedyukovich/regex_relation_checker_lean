module

public import RegexRel.SourceMatch.Trust.Repetition

/-! The decimal parser's two closures use captures from the active iteration.
The successful multiply invokes the checked-add callback and the missing sum
invokes the overflow callback. The first denied digit remains unconsumed. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NumberClosure

open RustParserStream (Entry currentOffset peek sourceSpan)
open RegexSourceLanguage (Policy)
open ParserSites (Result)
open RustAstAdapter (Span)

set_option maxHeartbeats 1000000

def sites : List (Nat × String) := [
  (55894,r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number(_1: &mut Parser<'_>) -> Result<std::option::Option<usize>, FrontendError> {"###),
  (55972,r###"        switchInt(move _8) -> [1: bb4, 0: bb14, otherwise: bb11];"###),
  (55978,r###"        _12 = char::methods::<impl char>::to_digit(copy _10, const 10_u32) -> [return: bb5, unwind unreachable];"###),
  (55983,r###"        switchInt(move _13) -> [1: bb6, 0: bb14, otherwise: bb11];"###),
  (55990,r###"        _17 = core::num::<impl usize>::checked_mul(move _18, const 10_usize) -> [return: bb7, unwind unreachable];"###),
  (55994,r###"        _20 = &_11;"###),
  (55995,r###"        _19 = {closure@src/parser.rs:281:27: 281:34} { digit: move _20 };"###),
  (55996,r###"        _16 = std::option::Option::<usize>::and_then::<usize, {closure@src/parser.rs:281:27: 281:34}>(move _17, move _19) -> [return: bb8, unwind unreachable];"###),
  (56000,r###"        _22 = &_2;"###),
  (56001,r###"        _23 = &_9;"###),
  (56002,r###"        _24 = &_10;"###),
  (56003,r###"        _21 = {closure@src/parser.rs:282:29: 282:31} { start: move _22, offset: move _23, ch: move _24 };"###),
  (56004,r###"        _15 = std::option::Option::<usize>::ok_or_else::<FrontendError, {closure@src/parser.rs:282:29: 282:31}>(move _16, move _21) -> [return: bb9, unwind unreachable];"###),
  (56013,r###"        switchInt(move _25) -> [0: bb12, 1: bb13, otherwise: bb11];"###),
  (56021,r###"        _27 = copy ((_14 as Continue).0: usize);"###),
  (56023,r###"        _28 = Parser::<'_>::bump(copy _1) -> [return: bb2, unwind unreachable];"###),
  (56027,r###"        _26 = move ((_14 as Break).0: std::result::Result<!, parser::FrontendError>);"###),
  (56028,r###"        _0 = <Result<std::option::Option<usize>, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _26) -> [return: bb16, unwind unreachable];"###),
  (56034,r###"        _29 = core::bool::<impl bool>::then_some::<usize>(move _30, move _31) -> [return: bb15, unwind unreachable];"###),
  (56047,r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number::{closure#0}(_1: {closure@src/parser.rs:281:27: 281:34}, _2: usize) -> std::option::Option<usize> {"###),
  (56056,r###"        _5 = no_retag copy (_1.0: &u32);"###),
  (56057,r###"        _4 = copy (*_5);"###),
  (56058,r###"        _3 = move _4 as usize (IntToInt);"###),
  (56059,r###"        _0 = core::num::<impl usize>::checked_add(copy _2, move _3) -> [return: bb1, unwind unreachable];"###),
  (56067,r###"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_number::{closure#1}(_1: {closure@src/parser.rs:282:29: 282:31}) -> FrontendError {"###),
  (56085,r###"        _10 = no_retag copy (_1.0: &usize);"###),
  (56086,r###"        _4 = copy (*_10);"###),
  (56087,r###"        _11 = no_retag copy (_1.1: &usize);"###),
  (56088,r###"        _6 = copy (*_11);"###),
  (56089,r###"        _12 = no_retag copy (_1.2: &char);"###),
  (56090,r###"        _8 = copy (*_12);"###),
  (56091,r###"        _7 = char::methods::<impl char>::len_utf8(move _8) -> [return: bb1, unwind unreachable];"###),
  (56095,r###"        _9 = AddWithOverflow(copy _6, copy _7);"###),
  (56096,r###"        assert(!move (_9.1: bool), "attempt to compute `{} + {}`, which would overflow", move _6, move _7) -> [success: bb2, unwind unreachable];"###),
  (56100,r###"        _5 = move (_9.0: usize);"###),
  (56101,r###"        _3 = Span::new(move _4, move _5) -> [return: bb3, unwind unreachable];"###),
  (56105,r###"        _2 = FrontendError::syntax::<&str>(const "repetition bound overflows the representable range", move _3) -> [return: bb4, unwind unreachable];"###),
  (56109,r###"        _0 = FrontendError::with_hint::<&str>(move _2, const "use a smaller bound no greater than the platform usize maximum") -> [return: bb5, unwind unreachable];"###)
]

def decode (mir : String) : Bool :=
  let rows := (Artifact.rows mir).toArray
  sites.all fun (line,code) => rows[line-1]? == some code

theorem decoded_site {mir : String} (checked : decode mir = true)
    {line : Nat} {code : String} (site : (line,code) ∈ sites) :
    (Artifact.rows mir).toArray[line-1]? = some code :=
  eq_of_beq (List.all_eq_true.mp checked _ site)

structure Image (mir : String) where
  grammar : Repetition.Program
  grammarChecked : Repetition.decode mir = some grammar
  callbacks : decode mir = true

def certify (mir : String) : Option (Image mir) := do
  match h : Repetition.decode mir with
  | none => none
  | some grammar =>
    if callbacks : decode mir = true then some ⟨grammar,h,callbacks⟩ else none

inductive Field : Type → Type where
  | digit : Field Nat
  | start : Field Nat
  | offset : Field Nat
  | scalar : Field Char

structure Iteration where
  generation : Nat
  digit : Nat
  start : Nat
  entry : Entry

structure Borrow (α : Type) where
  generation : Nat
  field : Field α

def Iteration.capture (frame : Iteration) (field : Field α) : Borrow α :=
  ⟨frame.generation,field⟩

def Iteration.invalidate (frame : Iteration) : Iteration :=
  {frame with generation := frame.generation + 1}

def Iteration.read (frame : Iteration) (borrow : Borrow α) : Option α :=
  if borrow.generation = frame.generation then
    match borrow.field with
    | .digit => some frame.digit
    | .start => some frame.start
    | .offset => some frame.entry.offset
    | .scalar => some frame.entry.character
  else none

theorem stale_capture (frame : Iteration) (field : Field α) :
    frame.invalidate.read (frame.capture field) = none := by
  simp [Iteration.invalidate,Iteration.capture,Iteration.read]

def checkedMul (maximum value : Nat) : Option Nat :=
  if value * 10 ≤ maximum then some (value * 10) else none

def checkedAdd (maximum sum digit : Nat) : Option Nat :=
  if sum + digit ≤ maximum then some (sum + digit) else none

def addBody (frame : Iteration) (digit : Borrow Nat) (limit sum : Nat) : Option Nat := do
  let value ← frame.read digit
  checkedAdd limit sum value

def arithmetic (frame : Iteration) (limit value : Nat) : Option Nat :=
  (checkedMul limit value).bind (addBody frame (frame.capture .digit) limit)

theorem arithmetic_exact (frame : Iteration) (limit value : Nat) :
    arithmetic frame limit value = Repetition.arithmetic Repetition.decimal limit value frame.digit := by
  simp only [arithmetic,checkedMul,Repetition.arithmetic,Repetition.decimal]
  split <;> rename_i h <;> simp [h,addBody,Iteration.capture,Iteration.read,checkedAdd]
  rfl

def overflowBody (frame : Iteration) (start offset : Borrow Nat) (scalar : Borrow Char) :
    Option ParserSites.Fault := do
  let first ← frame.read start
  let byte ← frame.read offset
  let ch ← frame.read scalar
  let stop := byte + ch.utf8Size
  if stop < 2^64 then
    some (ParserSites.bad .countOverflow ⟨first,stop⟩
      "repetition bound overflows the representable range" .overflow)
  else none

def overflow (frame : Iteration) : Option ParserSites.Fault :=
  overflowBody frame (frame.capture .start) (frame.capture .offset) (frame.capture .scalar)

theorem overflow_exact (input : String) (i j : Nat) {entry : Entry}
    (current : peek input j = some entry) (width : input.utf8ByteSize < 2^64) (n : Nat) :
    overflow ⟨j,n,currentOffset input i,entry⟩ = some (ParserSites.bad .countOverflow
      (sourceSpan input i (j+1)) "repetition bound overflows the representable range" .overflow) := by
  have stop := (RustParserStream.bump_success input j entry current).2.2.2.1
  have bound : entry.offset + entry.character.utf8Size < 2^64 := by
    rw [← stop]
    exact (RustParserStream.offset_bounded input (j+1)).trans_lt width
  change entry.offset + entry.character.utf8Size < 18446744073709551616 at bound
  simp [overflow,overflowBody,Iteration.capture,Iteration.read,sourceSpan,stop,bound]

def scan (d : Repetition.Decimal) (limit first : Nat) :
    Nat → Nat → List Char → Except Nat (Nat × Nat)
  | i,value,[] => if d.peek.zero = 14 then .ok (i,value) else .error i
  | i,value,ch :: tail =>
    if d.peek.one = 4 then
      match RustParserNumber.digit ch with
      | none => if d.digit.zero = 14 then .ok (i,value) else .error i
      | some n =>
        if d.digit.one = 6 then
          let frame : Iteration := ⟨i,n,first,⟨0,ch⟩⟩
          match arithmetic frame limit value with
          | none => if d.updated.one = 13 then .error i else .ok (i,value)
          | some next => if d.updated.zero = 12 then scan d limit first (i+1) next tail else .error i
        else .error i
    else .error i

theorem scan_exact (limit first i value : Nat) (xs : List Char) :
    scan Repetition.decimal limit first i value xs = Repetition.scan Repetition.decimal limit i value xs := by
  induction xs generalizing i value with
  | nil => rfl
  | cons ch tail ih =>
    cases h : RustParserNumber.digit ch with
    | none => simp [scan,Repetition.scan,h,Repetition.decimal]
    | some n =>
      have same : arithmetic ⟨i,n,first,⟨0,ch⟩⟩ limit value =
          Repetition.arithmetic Repetition.decimal limit value n :=
        arithmetic_exact _ _ _
      simp [scan,Repetition.scan,h,Repetition.decimal,same] at ih ⊢
      cases Repetition.arithmetic
          ⟨0,10,⟨14,4⟩,⟨14,6⟩,⟨12,13⟩⟩ limit value n with
      | none => rfl
      | some next => exact ih _ _

private theorem digits_fit (chars : List Char) : (RustParserNumber.digits chars).length ≤ chars.length := by
  induction chars with
  | nil => rfl
  | cons ch tail ih =>
    cases dig : RustParserNumber.digit ch <;> simp [RustParserNumber.digits,dig] at ih ⊢
    exact ih

private theorem overflow_entry {policy : Policy} {input : String} {i j : Nat}
    (failed : Repetition.scan Repetition.decimal policy.wordMax i 0 (input.toList.drop i) = .error j) :
    ∃ entry, peek input j = some entry := by
  obtain ⟨before,offending,_,_⟩ := Repetition.first_overflow failed
  have fit := digits_fit (input.toList.drop i)
  rw [List.length_drop] at fit
  by_cases absent : peek input j = none
  · have invalid := (RustParserStream.end_of_input input j).mp absent
    omega
  · exact Option.ne_none_iff_exists'.mp absent

def number (image : Image mir) (policy : Policy) (input : String) (i : Nat) :
    Option (Result (Option Nat × Nat)) :=
  let d := image.grammar.digits
  match scan d policy.wordMax (currentOffset input i) i d.initial (input.toList.drop i) with
  | .ok (j,n) => some (.ok (if j = i then none else some n,j))
  | .error j => do
    let entry ← peek input j
    let fault ← overflow ⟨j,0,currentOffset input i,entry⟩
    return .error fault

theorem number_exact (image : Image mir) (policy : Policy) (input : String) (i : Nat)
    (width : input.utf8ByteSize < 2^64) :
    number image policy input i = some (Repetition.number Repetition.decimal policy input i) := by
  have h := (Repetition.decode_iff.mp image.grammarChecked).2.1
  unfold number Repetition.number
  simp only [h,show Repetition.canonical.digits = Repetition.decimal from rfl,scan_exact]
  cases outcome : Repetition.scan Repetition.decimal policy.wordMax i Repetition.decimal.initial
      (input.toList.drop i) with
  | ok pair => cases pair; rfl
  | error j =>
    obtain ⟨entry,current⟩ := overflow_entry outcome
    simp [current,overflow_exact input i j current width]

def continueWith (result : Result α) (resume : α → Option (Result β)) :
    Option (Result β) :=
  match result with
  | .error e => some (.error e)
  | .ok x => resume x

/-- Both number calls in the selected brace route use the checked closures.
An error returned from the lower call prevents delimiter and upper entry. -/
def braces (image : Image mir) (policy : Policy) (input : String) (i : Nat) :
    Option (Result RustParserRepeat.Bounds) := do
  let b := image.grammar.brace
  let lower ← number image policy input (i+1)
  continueWith (Repetition.resumed b.minimum 6 7 input i lower) fun (minimum,j) =>
    let needed : Result Nat :=
      match minimum with
      | none => .error (ParserSites.bad .malformedCount (sourceSpan input i j)
          "expected a decimal lower bound after '{'" .lower)
      | some k => .ok k
    continueWith (Repetition.resumed b.present 10 11 input j needed) fun lo =>
      match Repetition.delimiter b (RustParserRecursive.nextChar input j) with
      | 17 => some (Repetition.closeBrace b policy input i j lo (some lo))
      | 16 => do
        let upper ← number image policy input (j+1)
        some (do
          let (hi,stop) ← Repetition.resumed b.maximum 21 22 input j upper
          Repetition.closeBrace b policy input i stop lo hi)
      | 14 | 15 => some (.error (ParserSites.delim input i j false))
      | _ => some (.error (ParserSites.abortAt input j))

theorem braces_exact (image : Image mir) (policy : Policy) (input : String) (i : Nat)
    (width : input.utf8ByteSize < 2^64) :
    braces image policy input i = some (Repetition.braces image.grammar.digits image.grammar.brace policy input i) := by
  have pin := (Repetition.decode_iff.mp image.grammarChecked).2.1
  simp only [braces,Repetition.braces,pin,show Repetition.canonical.digits = Repetition.decimal from rfl,
    number_exact _ _ _ _ width,Bind.bind,Option.bind_some]
  cases Repetition.resumed Repetition.canonical.brace.minimum 6 7 input i
      (Repetition.number Repetition.decimal policy input (i+1)) with
  | error e => rfl
  | ok pair =>
    rcases pair with ⟨minimum,j⟩
    simp only [continueWith,Except.bind]
    let needed : Result Nat :=
      match minimum with
      | none => .error (ParserSites.bad .malformedCount (sourceSpan input i j)
          "expected a decimal lower bound after '{'" .lower)
      | some k => .ok k
    cases Repetition.resumed Repetition.canonical.brace.present 10 11 input j needed with
    | error e => rfl
    | ok lo =>
      dsimp only
      split
      · rename_i eq
        rw [eq]
        rfl
      · rename_i eq
        rw [eq]
        rfl
      · rename_i eq
        rw [eq]
        rfl
      · rename_i eq
        rw [eq]
        rfl
      · split <;> simp_all
        rfl

def quant (image : Image mir) (policy : Policy) (input : String) (i : Nat) :
    Option (Result (Option RustParserRepeat.Bounds)) :=
  if Repetition.dispatch image.grammar (RustParserRecursive.nextChar input i) = 10 then
    (braces image policy input i).map fun bracket =>
      (Repetition.resumed image.grammar.braced 22 23 input i bracket).map some
  else some (Repetition.quant image.grammar policy input i)

theorem quant_exact (image : Image mir) (policy : Policy) (input : String) (i : Nat)
    (width : input.utf8ByteSize < 2^64) :
    quant image policy input i = some (Repetition.quant image.grammar policy input i) := by
  unfold quant
  split
  · rename_i enters
    rw [braces_exact _ _ _ _ width,Repetition.quant,enters]
    rfl
  · rfl

def afterAtom (image : Image mir) (policy : Policy) (input : String) (i : Nat)
    (atom : Result RustParserRecursive.Parsed) : Option (Result RustParserRecursive.Parsed) :=
  continueWith (Repetition.resumed image.grammar.atom 4 5 input i atom) fun a =>
    (quant image policy input a.next).map fun tested => do
      match ← tested with
      | none => return a
      | some bound =>
        match Repetition.suffix image.grammar input bound.next with
        | some fault => throw fault
        | none => return ⟨RustParserRepeat.repeated input a.expr bound,bound.next⟩

theorem after_atom_exact (image : Image mir) (policy : Policy) (input : String) (i : Nat)
    (atom : Result RustParserRecursive.Parsed) (width : input.utf8ByteSize < 2^64) :
    afterAtom image policy input i atom = some (Repetition.afterAtom image.grammar policy input i atom) := by
  unfold afterAtom Repetition.afterAtom Repetition.run
  cases Repetition.resumed image.grammar.atom 4 5 input i atom with
  | error e => rfl
  | ok parsed =>
    simp [continueWith,quant_exact _ _ _ _ width,Bind.bind,Except.bind]
    rfl

end RegexRel.SourceMatch.Trust.NumberClosure
