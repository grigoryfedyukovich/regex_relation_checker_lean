module

public import RegexRel.SourceMatch.Trust.RepeatCode11
public import RegexRel.SourceMatch.Trust.RepeatCursor10
public import RegexRel.MatchRelB2MirCountRefine

/-! Execute the normal-return slice from the opening bump through the
braced result and its caller. The state carries the parser's scalar cursor
alongside the native tuple, whose third component is a byte offset. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RepeatExec11

open RepeatCode11 (Brace Consumer Decimal CharTest)
open RepeatGuard10 (Graph Switch)
open RepeatCursor10 (ByteBounds)
open MatchRelG3CliEndpoint (wordMax)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek bump currentOffset sourceSpan)
open RustParserRecursive (nextChar)
open RustAstAdapter (Expr Span)
open RustParserRepeat (Bounds)
open ParserSites (Result Fault bad)

def tag {α : Type} (value : Option α) : Nat :=
  if value.isSome then 1 else 0

/-- Result and ControlFlow have opposite discriminants to Option at the
success case. A Break is returned with the very residual from its callee. -/
def followResult {α β : Type} (branch : Switch) (ok err : Nat)
    (value : Result α) (run : α → Option (Result β)) : Option (Result β) :=
  match value with
  | .ok result => if branch.target 0 = ok then run result else none
  | .error fault => if branch.target 1 = err then some (.error fault) else none

def Entry.field (entry : Entry) (index : Nat) : Option Nat :=
  if index = 0 then some entry.offset else none

def lowerRequired (input : String) (start cursor : Nat) : Option Nat → Result Nat
  | some lo => .ok lo
  | none => .error (bad .malformedCount ⟨start,currentOffset input cursor⟩
      "expected a decimal lower bound after '{'" .lower)

def wrongDelimiter (input : String) (start : Nat) (entry : Option Entry) (comma : Bool) : Fault :=
  let current : Span := match entry with
    | some e => ⟨e.offset,e.offset + e.character.utf8Size⟩
    | none => ⟨input.utf8ByteSize,input.utf8ByteSize⟩
  let report : MatchCLI.Rejection := match entry with
    | some e => .invalid ⟨MatchCLI.place current,MatchCLI.wrongClose comma e.character,.general⟩
    | none => .invalid ⟨MatchCLI.place ⟨start,input.utf8ByteSize⟩,"unterminated repetition",.general⟩
  ⟨⟨.malformedCount,current⟩,report⟩

structure Operands where
  openingByte : Nat
  lower : Nat
  upper : Option Nat
  closingByte : Nat
  next : Nat
  deriving DecidableEq

/-- bb34 pops one entry. The Continue tuple supplies both `_49` and
`_50`; the successful character test reaches bb49 with the updated cursor. -/
def close (c : Brace) (input : String) (start j lo : Nat) (hi : Option Nat) :
    Option (Result Operands) :=
  let (entry, next) := bump input j
  let required : Result Entry := match entry with
    | some e => .ok e
    | none => .error (wrongDelimiter input start none true)
  followResult c.closingEntry 38 39 required fun pair =>
    match c.closing.target (if c.closingTest.eval pair.character c.closingChar then 1 else 0) with
    | 49 => do
      let byte ← Entry.field pair c.closingField
      return .ok ⟨start,lo,hi,byte,next⟩
    | 40 => some (.error (wrongDelimiter input start (some pair) true))
    | _ => none

/-- The exact-count arm reads the source of the Some assignment. The
comma arm consumes the peeked comma, runs the second number parser, and
copies the Option from the Continue projection. -/
def upper (c : Brace) (decimal : Decimal) (p : Policy) (input : String) (start j lo : Nat) :
    Option (Result Operands) :=
  let look := peek input j
  match c.look.target (tag look), look with
  | 14, none => some (.error (wrongDelimiter input start none false))
  | 13, some e =>
    match c.delimiter.target e.character.toNat with
    | 17 => do
      let lowerInSome ← ([(2,start),(6,lo)] : List (Nat × Nat)).lookup c.exactUpperSource
      close c input start j lo (some lowerInSome)
    | 16 => do
      let (_, afterComma) := bump input j
      followResult c.upperNumber 21 22 (decimal.plan.number p input afterComma)
        fun (high, stop) =>
          if c.upperSource = 29 then close c input start stop lo high else none
    | 15 => some (.error (wrongDelimiter input start (some e) false))
    | _ => none
  | _, _ => none

/-- Opening tuple, lower parse and required lower value, with all three
ordinary early returns in the prefix preserved as exceptions. -/
def runPrefix (c : Brace) (decimal : Decimal) (p : Policy) (input : String) (i : Nat) : Option (Result Operands) := do
  let (opening, next) := bump input i
  let opening ← opening
  let start ← Entry.field opening c.openingField
  followResult c.lowerNumber 6 7 (decimal.plan.number p input next)
    fun (minimum, j) =>
      followResult c.required 10 11 (lowerRequired input start j minimum) fun continued => do
        let lo ← ([(2,start),(19,continued)] : List (Nat × Nat)).lookup c.lowerSource
        upper c decimal p input start j lo

/-- This is the parser position after bump and the values at bb49. -/
def reached (input : String) (i j lo : Nat) (hi : Option Nat) : Result Operands :=
  match peek input j with
  | some e =>
    if e.character = '}' then .ok ⟨currentOffset input i,lo,hi,e.offset,j+1⟩
    else .error (ParserSites.delim input i j true)
  | none => .error (ParserSites.delim input i j true)

theorem wrongDelimiter_exact (input : String) (i j : Nat) (comma : Bool) :
    wrongDelimiter input (currentOffset input i) (peek input j) comma =
      ParserSites.delim input i j comma := by
  unfold wrongDelimiter ParserSites.delim RustParserRepeat.oneCharSpan nextChar
  cases read : peek input j with
  | none =>
    have beyond := (RustParserStream.end_of_input input j).mp read
    have next := (RustParserStream.end_of_input input (j+1)).mpr (by omega)
    have eof := (RustParserStream.end_of_input input input.toList.length).mpr (by omega)
    simp only [RustParserStream.currentOffset, read, next, eof, Option.map_none, Option.getD_none,
      RustParserStream.sourceSpan]
  | some e =>
    have next := (RustParserStream.bump_success input j e read).2.2.2.1
    have here : currentOffset input j = e.offset := by simp [currentOffset, read]
    simp only [Option.map_some, RustParserStream.sourceSpan, here, next]

theorem close_exact (input : String) (i j lo : Nat) (hi : Option Nat) :
    close Brace.canonical input (currentOffset input i) j lo hi =
      some (reached input i j lo hi) := by
  have diag := wrongDelimiter_exact input i j true
  cases read : peek input j with
  | none =>
    simp only [read] at diag
    simpa [close, reached, bump, read, followResult, Brace.canonical, Switch.target, List.lookup] using
      congrArg (fun fault => some (Except.error (α := Operands) fault)) diag
  | some e =>
    simp only [read] at diag
    by_cases h : e.character = '}'
    · simp [close, reached, bump, read, followResult, Brace.canonical, Switch.target,
        CharTest.eval, h, Entry.field]
    · simp [close, reached, bump, read, followResult, Brace.canonical, Switch.target,
        CharTest.eval, h, diag]

def afterLower (p : Policy) (input : String) (i j lo : Nat) : Result Operands := do
  match nextChar input j with
  | some '}' => reached input i j lo (some lo)
  | some ',' =>
    let (hi,stop) ← ParserSites.number p input (j+1)
    reached input i stop lo hi
  | _ => .error (ParserSites.delim input i j false)

theorem number_exact (p : Policy) (input : String) (i : Nat) :
    Decimal.canonical.plan.number p input i = ParserSites.number p input i := by
  change MatchRelB2MirCount.standard.number p input i = _
  rw [← MatchRelB2MirCountCaptured.captured_count, MatchRelB2MirCountRefine.number_exact]

theorem upper_exact (p : Policy) (input : String) (i j lo : Nat) :
    upper Brace.canonical Decimal.canonical p input (currentOffset input i) j lo =
      some (afterLower p input i j lo) := by
  have diag := wrongDelimiter_exact input i j false
  cases read : peek input j with
  | none =>
    simp only [read] at diag
    simp [upper, afterLower, read, nextChar, tag, Brace.canonical, Switch.target, diag]
  | some e =>
    simp only [read] at diag
    by_cases endNow : e.character = '}'
    · have code : e.character.toNat = 125 := congrArg Char.toNat endNow
      have arm : upper Brace.canonical Decimal.canonical p input (currentOffset input i) j lo =
          close Brace.canonical input (currentOffset input i) j lo (some lo) := by
        simp [upper, read, tag, Brace.canonical, Switch.target, List.lookup, code]
      rw [arm, close_exact]
      simp [afterLower, nextChar, read, endNow]
    · by_cases comma : e.character = ','
      · have code : e.character.toNat = 44 := congrArg Char.toNat comma
        have arm : upper Brace.canonical Decimal.canonical p input (currentOffset input i) j lo =
            followResult ⟨[(0,21),(1,22)],5⟩ 21 22
              (Decimal.canonical.plan.number p input (j+1)) (fun (high, stop) =>
                close Brace.canonical input (currentOffset input i) stop lo high) := by
          simp [upper, read, tag, Brace.canonical, Switch.target, List.lookup, code, bump]
        rw [arm, number_exact]
        simp only [afterLower, nextChar, read, Option.map_some, comma]
        cases ParserSites.number p input (j+1) with
        | error => rfl
        | ok pair => rcases pair with ⟨hi, stop⟩; exact close_exact input i stop lo hi
      · have endCode : e.character.toNat ≠ 125 := by
          intro h
          exact endNow (Char.toNat_inj.mp (h.trans (show '}'.toNat = 125 by decide).symm))
        have commaCode : e.character.toNat ≠ 44 := by
          intro h
          exact comma (Char.toNat_inj.mp (h.trans (show ','.toNat = 44 by decide).symm))
        simp [upper, read, tag, Brace.canonical, Switch.target, List.lookup,
          beq_eq_false_iff_ne.mpr endCode, beq_eq_false_iff_ne.mpr commaCode, diag,
          afterLower, nextChar, endNow, comma]

def parsedPrefix (p : Policy) (input : String) (i : Nat) : Result Operands := do
  let (low,j) ← ParserSites.number p input (i+1)
  let lo ← lowerRequired input (currentOffset input i) j low
  afterLower p input i j lo

theorem prefix_exact (p : Policy) (input : String) (i : Nat) (opening : nextChar input i = some '{') :
    runPrefix Brace.canonical Decimal.canonical p input i = some (parsedPrefix p input i) := by
  cases read : peek input i with
  | none => simp [nextChar, read] at opening
  | some start =>
    have byte : currentOffset input i = start.offset := by simp [currentOffset, read]
    simp only [runPrefix, bump, read, Bind.bind, Option.bind_some, Brace.canonical, Entry.field,
      ↓reduceIte, parsedPrefix, number_exact, byte]
    cases ParserSites.number p input (i+1) with
    | error => rfl
    | ok pair =>
      rcases pair with ⟨_ | lo,j⟩
      · rfl
      · exact byte ▸ upper_exact p input i j lo

/-- Ordinary return with the native tuple plus the live scalar cursor.
The UTF-8 byte endpoint is computed by the selected post-brace tail. -/
structure Returned where
  tuple : ByteBounds
  next : Nat
  deriving DecidableEq

def encode (input : String) (b : Bounds) : Returned :=
  ⟨RepeatCursor10.toByte input b,b.next⟩

def finish (g : Graph) (p : Policy) : Result Operands → Option (Result Returned)
  | .error fault => some (.error fault)
  | .ok operands =>
    (RepeatCursor10.execute g p operands.openingByte operands.closingByte operands.lower operands.upper).map
      (Except.map fun values => ⟨values, operands.next⟩)

def braces (c : Brace) (decimal : Decimal) (g : Graph) (p : Policy) (input : String) (i : Nat) :
    Option (Result Returned) :=
  (runPrefix c decimal p input i).bind (finish g p)

theorem finish_exact {rows : List String} (g : RepeatGuard10.Program rows)
    (p : Policy) (input : String) (i j lo : Nat) (hi : Option Nat)
    (fits : input.utf8ByteSize ≤ wordMax) :
    finish g.graph p (reached input i j lo hi) =
      some ((ParserSites.close p input i j lo hi).map (encode input)) := by
  cases read : peek input j with
  | none => simp [reached, read, finish, ParserSites.close, Except.map]
  | some e =>
    by_cases has : e.character = '}'
    · have ran := RepeatCursor10.execute_eq_close g p input i j lo hi e fits read has
      rw [show reached input i j lo hi = .ok ⟨currentOffset input i,lo,hi,e.offset,j+1⟩ by
        simp [reached, read, has]]
      simp only [finish, ran, Option.map_some, ParserSites.close, read,
        has, ↓reduceIte]
      have next : ∀ b, ParserSites.bounds p (sourceSpan input i (j+1)) j lo hi = .ok b →
          b.next = j+1 := by
        intro b returned
        cases hi <;> simp only [ParserSites.bounds] at returned <;>
          split_ifs at returned <;> cases returned <;> rfl
      cases outcome : ParserSites.bounds p (sourceSpan input i (j+1)) j lo hi with
      | error => rfl
      | ok b => simp [Except.map, encode, next b outcome]
    · simp [reached, read, has, finish, ParserSites.close, Except.map]

theorem braces_exact {rows : List String} (g : RepeatGuard10.Program rows)
    (p : Policy) (input : String) (i : Nat) (fits : input.utf8ByteSize ≤ wordMax)
    (opening : nextChar input i = some '{') :
    braces Brace.canonical Decimal.canonical g.graph p input i =
      some ((ParserSites.braces p input i).map (encode input)) := by
  rw [braces, prefix_exact p input i opening]
  change finish g.graph p (parsedPrefix p input i) = _
  simp only [parsedPrefix, ParserSites.braces]
  cases ParserSites.number p input (i+1) with
  | error => rfl
  | ok pair =>
    rcases pair with ⟨_ | lo, j⟩
    · rfl
    change finish g.graph p (afterLower p input i j lo) = _
    simp only [Bind.bind, Except.bind]
    by_cases closing : nextChar input j = some '}'
    · simp only [afterLower, closing]
      exact finish_exact g p input i j lo (some lo) fits
    · by_cases comma : nextChar input j = some ','
      · simp only [afterLower, comma]
        cases ParserSites.number p input (j+1) with
        | error => rfl
        | ok pair => rcases pair with ⟨hi,k⟩; exact finish_exact g p input i k lo hi fits
      · cases h : nextChar input j with
        | none =>
          simp [afterLower, h, finish, Except.map]
          rfl
        | some ch =>
          have neqClose : ch ≠ '}' := by simpa [h] using closing
          have neqComma : ch ≠ ',' := by simpa [h] using comma
          simp only [afterLower, h]
          cases ch
          simp_all [finish, Except.map]
          rfl

def dispatch (c : Consumer) (look : Option Char) : Nat :=
  match c.look.target (tag look), look with
  | 8, none => 8
  | 7, some ch => c.dispatch.target ch.toNat
  | _, _ => 3

/-- The result projections use the Rust types of tuple fields. Lower and
end are both usize, so an incorrect field can decode and affect execution. -/
def nativeNat (values : ByteBounds) (field : Nat) : Option Nat :=
  match field with
  | 0 => some values.1
  | 2 => some values.2.2
  | _ => none

def nativeUpper (values : ByteBounds) (field : Nat) : Option (Option Nat) :=
  if field = 1 then some values.2.1 else none

def resume (c : Consumer) (answer : Result Returned) : Option (Result Returned) :=
  followResult c.returned 22 23 answer fun v => do
    let tuple ← ([(34,v.tuple)] : List (Nat × ByteBounds)).lookup c.successTuple
    let lower ← nativeNat tuple c.lowerField
    let upper ← nativeUpper tuple c.upperField
    let stop ← nativeNat tuple c.endField
    return .ok ⟨(lower,upper,stop),v.next⟩

theorem resume_exact (answer : Result Returned) :
    resume Consumer.canonical answer = some answer := by
  cases answer with
  | error => rfl
  | ok answer => rcases answer with ⟨⟨lo,hi,stop⟩,next⟩; rfl

end RegexRel.SourceMatch.Trust.RepeatExec11
