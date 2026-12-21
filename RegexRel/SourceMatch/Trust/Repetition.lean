module
public import RegexRel.SourceMatch.Trust.Parser

/-! Checked repetition and decimal-bound parser on the normal-return MIR path.
The input to `run` is the successful atom, including its first unread scalar.
`afterAtom` also executes the initial Result discriminant. The decoder binds
seven bodies on the same image. Its candidate phase exposes the effect of
altering switch successors or literals independently of admission.

Scalar peeks and bumps use the input list and its cursor. The projections
retain the cursor width, UTF-8, error construction, formatting, box, vector,
span join, drop, and unwind contracts of the frontend. Value overflow of a
decimal bound is explicitly checked on both operations before advancing. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Repetition

open _root_.RegexRel.SourceMatch.Trust.Parser (branchPairs branchTarget uniqueLine literalBetween)
open PublicPin (Body pin54657 pin55151 pin55812 pin55859 pin55894 pin56047 pin56067)
open ParserSites (Result Fault bad decline abortAt delim)
open RegexSourceLanguage (Policy)
open RustParserStream (sourceSpan)
open RustParserRecursive (Parsed nextChar)
open RustParserRepeat (Bounds)
open MatchRelB2MirCountCaptured (captured)

structure Jump where
  zero : Nat
  one : Nat
  deriving DecidableEq, Repr

def jump (rows : List String) (reg : Nat) : Option Jump := do
  let pairs ← branchPairs rows reg
  let one ← (branchTarget pairs "1").orElse fun _ => branchTarget pairs "otherwise"
  return ⟨← branchTarget pairs "0", one⟩

structure Table where
  choices : List (Char × Nat)
  other : Nat
  deriving DecidableEq, Repr

def table (rows : List String) (operand : String) : Option Table := do
  let key := "        switchInt(copy " ++ operand ++ ") -> ["
  let raw ← literalBetween (← uniqueLine rows key) key "];"
  let [arms,otherwise] := raw.splitOn ", otherwise: bb" | none
  let pairs ← (arms.splitOn ", ").mapM fun arm => do
    let [code,bb] := arm.splitOn ": bb" | none
    let n ← code.toNat?
    let c := Char.ofNat n
    guard (c.toNat = n)
    return (c,← bb.toNat?)
  return ⟨pairs,← otherwise.toNat?⟩

def Table.edge (t : Table) (c : Char) : Nat :=
  (t.choices.lookup c).getD t.other

def constant (rows : List String) (left right : String) : Option Nat := do
  let start := "        " ++ left
  (← literalBetween (← uniqueLine rows start) start right).toNat?

structure Decimal where
  initial : Nat
  factor : Nat
  peek : Jump
  digit : Jump
  updated : Jump
  deriving DecidableEq, Repr

structure Brace where
  minimum : Jump
  present : Jump
  look : Jump
  delimiter : Table
  maximum : Jump
  popped : Jump
  closing : Jump
  finite : Jump
  lowerLimit : Jump
  reversed : Jump
  upperLimit : Jump
  deriving DecidableEq, Repr

structure Program where
  digits : Decimal
  brace : Brace
  atom : Jump
  look : Jump
  dispatch : Table
  starMin : Nat
  plusMin : Nat
  questionMin : Nat
  questionMax : Nat
  braced : Jump
  lazyPeek : Jump
  lazyCases : Table
  extraPeek : Jump
  extraCases : Table
  extra : Jump
  deriving DecidableEq, Repr

def decimal : Decimal := ⟨0,10,⟨14,4⟩,⟨14,6⟩,⟨12,13⟩⟩

def brace : Brace :=
  ⟨⟨6,7⟩,⟨10,11⟩,⟨14,13⟩,⟨[('}',17),(',',16)],15⟩,⟨21,22⟩,⟨38,39⟩,
   ⟨49,40⟩,⟨50,51⟩,⟨75,66⟩,⟨56,52⟩,⟨75,57⟩⟩

def canonical : Program :=
  ⟨decimal,brace,⟨4,5⟩,⟨8,7⟩,⟨[('*',13),('+',12),('?',11),('{',10)],9⟩,0,1,0,1,
   ⟨22,23⟩,⟨36,26⟩,⟨[('?',27),('+',27)],36⟩,
   ⟨38,39⟩,⟨[('*',40),('+',40),('?',40),('{',40)],38⟩,⟨53,42⟩⟩

def bodies : List Body :=
  [pin54657,pin55151,pin55812,pin55859,pin55894,pin56047,pin56067]

def readDecimal (rows : List String) : Option Decimal := do
  let init ← constant rows "_4 = const " "_usize;"
  let mul ← constant rows "_17 = core::num::<impl usize>::checked_mul(move _18, const "
    "_usize) -> [return: bb7, unwind unreachable];"
  return ⟨init,mul,← jump rows 8,← jump rows 13,← jump rows 25⟩

def readBrace (rows : List String) : Option Brace := do
  return ⟨← jump rows 11,← jump rows 17,← jump rows 23,
    ← table rows "(((_21 as Some).0: (usize, char)).1: char)",
    ← jump rows 27,← jump rows 56,← jump rows 59,← jump rows 74,
    ← jump rows 98,← jump rows 76,← jump rows 81⟩

def readMin (rows : List String) (maxReg nextReg : Nat) : Option Nat := do
  let start := "        _17 = (const "
  let stop := "_usize, move _" ++ toString maxReg ++ ", move _" ++ toString nextReg ++ ");"
  let [line] := rows.filter (fun line => line.startsWith start && line.endsWith stop) | none
  (← literalBetween line start stop).toNat?

def candidate (image : List String) : Option Program := do
  let d ← readDecimal (Artifact.rows (pin55894.codeAt image))
  let b ← readBrace (Artifact.rows (pin55151.codeAt image))
  let rows := Artifact.rows (pin54657.codeAt image)
  return ⟨d,b,← jump rows 5,← jump rows 13,← table rows "_10",
    ← readMin rows 19 20,← readMin rows 23 24,← readMin rows 27 28,
    ← constant rows "_27 = std::option::Option::<usize>::Some(const " "_usize);",
    ← jump rows 32,← jump rows 38,← table rows "(((_36 as Some).0: (usize, char)).1: char)",
    ← jump rows 58,← table rows "(((_56 as Some).0: (usize, char)).1: char)",← jump rows 55⟩

def decode (mir : String) : Option Program := do
  let image := Artifact.rows mir
  let p ← candidate image
  if p = canonical ∧ bodies.all (fun b => b.check image) = true then some p else none

theorem decode_iff {mir : String} {p : Program} :
    decode mir = some p ↔ candidate (Artifact.rows mir) = some p ∧ p = canonical ∧
      ∀ b ∈ bodies, PublicPin.Bound b (Artifact.rows mir) := by
  simp only [decode,Bind.bind,Option.bind_eq_some_iff,List.all_eq_true,PublicPin.Body.check_iff]
  constructor
  · rintro ⟨q,h,e⟩
    split at e
    · rename_i ok
      cases e
      exact ⟨h,by simpa only [List.all_eq_true, PublicPin.Body.check_iff] using ok⟩
    · contradiction
  · rintro ⟨read,check⟩
    exact ⟨p,read,ite_eq_left (by simpa only [List.all_eq_true, PublicPin.Body.check_iff] using check)⟩

/- Decimal parser bb3, bb5 and bb10 control digit consumption, overflow
   and the back edge through bb12. An absent checked result does not bump. -/
def arithmetic (d : Decimal) (limit acc digit : Nat) : Option Nat := do
  let product := acc * d.factor
  if product ≤ limit then
    if product + digit ≤ limit then some (product + digit) else none
  else none

def scan (d : Decimal) (limit : Nat) : Nat → Nat → List Char → Except Nat (Nat × Nat)
  | i, a, [] => if d.peek.zero = 14 then .ok (i,a) else .error i
  | i, a, c :: cs =>
    if d.peek.one = 4 then
      match RustParserNumber.digit c with
      | none => if d.digit.zero = 14 then .ok (i,a) else .error i
      | some n =>
        if d.digit.one = 6 then
          match arithmetic d limit a n with
          | none => if d.updated.one = 13 then .error i else .ok (i,a)
          | some v => if d.updated.zero = 12 then scan d limit (i+1) v cs else .error i
        else .error i
    else .error i

theorem scan_exact (limit i a : Nat) (cs : List Char) :
    scan decimal limit i a cs = captured.scan limit i a cs := by
  induction cs generalizing i a with
  | nil => rfl
  | cons c cs ih =>
    rw [scan,MatchRelB2MirCount.CountPlan.scan]
    cases RustParserNumber.digit c with
    | none => rfl
    | some n =>
      have same : arithmetic decimal limit a n = captured.checked limit a n := rfl
      simp only [same]
      cases captured.checked limit a n with
      | none => rfl
      | some v => exact ih _ _

theorem first_overflow {limit start index : Nat} {xs : List Char}
    (stopped : scan decimal limit start 0 xs = .error index) :
    let ds := RustParserNumber.digits xs
    start ≤ index ∧ index - start < ds.length ∧
      RustParserNumber.numeral 0 (ds.take (index - start)) ≤ limit ∧
      limit < RustParserNumber.numeral 0 (ds.take (index - start + 1)) := by
  rw [scan_exact,MatchRelB2MirCountCaptured.captured_count,
    MatchRelB2MirCountRefine.scan_exact] at stopped
  exact ParserSites.overflow_at limit start xs index stopped

def number (d : Decimal) (policy : Policy) (input : String) (i : Nat) :
    Result (Option Nat × Nat) :=
  match scan d policy.wordMax i d.initial (input.toList.drop i) with
  | .error j => .error (bad .countOverflow (sourceSpan input i (j+1))
      "repetition bound overflows the representable range" .overflow)
  | .ok (j,n) => .ok (if j = i then none else some n,j)

theorem number_exact (policy : Policy) (input : String) (i : Nat) :
    number decimal policy input i = captured.number policy input i := by
  rw [number,scan_exact,MatchRelB2MirCount.CountPlan.number]
  rfl

/-- The checked arms from bb49 distinguish an omitted maximum. For a finite
upper bound bb51 is reached before bb56, so reversed bounds win over any
simultaneous violation of the configured limit. -/
def enforce (b : Brace) (policy : Policy) (input : String) (i j lo : Nat)
    (hi : Option Nat) : Result Bounds :=
  let span := sourceSpan input i (j+1)
  let reject := decline .repeatLimit span (MatchCLI.limitText policy.maxRepeat lo hi)
  let invalid := abortAt input j
  let next :=
    match hi with
    | none =>
      if b.finite.zero = 50 then
        if policy.maxRepeat < lo then b.lowerLimit.one else b.lowerLimit.zero
      else 5
    | some k =>
      if b.finite.one = 51 then
        let dst := if k < lo then b.reversed.one else b.reversed.zero
        if dst = 56 then
          if policy.maxRepeat < k then b.upperLimit.one else b.upperLimit.zero
        else dst
      else 5
  match next with
  | 75 => .ok ⟨lo,hi,j+1,true⟩
  | 52 => .error (bad .reversedCount span "repetition upper bound is smaller than lower bound")
  | 57 | 66 => .error reject
  | _ => .error invalid

theorem enforce_exact (policy : Policy) (input : String) (i j lo : Nat) (hi : Option Nat) :
    enforce brace policy input i j lo hi =
    MatchRelB2MirCount.enforced policy (sourceSpan input i (j+1)) j lo hi := by
  cases hi with
  | none =>
    by_cases late : policy.maxRepeat < lo <;>
      simp [enforce,brace,MatchRelB2MirCount.enforced,late]
  | some k =>
    by_cases rev : k < lo
    · simp [enforce,brace,MatchRelB2MirCount.enforced,rev]
    · by_cases high : policy.maxRepeat < k <;>
        simp [enforce,brace,MatchRelB2MirCount.enforced,rev,high]

def closeBrace (b : Brace) (policy : Policy) (input : String) (i j lo : Nat)
    (hi : Option Nat) : Result Bounds :=
  let edge :=
    match nextChar input j with
    | none => b.popped.one
    | some c =>
      if b.popped.zero = 38 then
        if c ≠ '}' then b.closing.one else b.closing.zero
      else 5
  match edge with
  | 49 => enforce b policy input i j lo hi
  | 39 | 40 => .error (delim input i j true)
  | _ => .error (abortAt input j)

theorem close_exact (policy : Policy) (input : String) (i j lo : Nat) (hi : Option Nat) :
    closeBrace brace policy input i j lo hi =
      MatchRelB2MirCount.closeBrace policy input i j lo hi := by
  rw [closeBrace, MatchRelB2MirCount.closeBrace]
  cases nextChar input j with
  | none => rfl
  | some c =>
    by_cases h : c = '}'
    · subst c; exact enforce_exact ..
    · simp [h,brace]

/-- `?` on a result uses these discriminants to forward the complete error. -/
def resumed {α : Type} (jmp : Jump) (ok err : Nat) (input : String) (i : Nat) :
    Result α → Result α
  | .ok x => if jmp.zero = ok then .ok x else .error (abortAt input i)
  | .error fault => if jmp.one = err then .error fault else .error (abortAt input i)

theorem resumed_pair {α : Type} (ok err : Nat) (input : String) (i : Nat) (result : Result α) :
    resumed ⟨ok,err⟩ ok err input i result = result := by
  cases result <;> simp [resumed]

def delimiter (b : Brace) : Option Char → Nat
  | none => b.look.zero
  | some c => if b.look.one = 13 then b.delimiter.edge c else 5

theorem delimiter_exact (ch : Option Char) :
    delimiter brace ch =
      (if ch = some '}' then 17 else if ch = some ',' then 16 else if ch.isSome then 15 else 14) := by
  cases ch with
  | none => rfl
  | some c =>
    by_cases right : c = '}'
    · subst c; rfl
    by_cases comma : c = ','
    · subst c; rfl
    simp [delimiter,brace,Table.edge,List.lookup,right,comma,beq_eq_false_iff_ne.mpr right,beq_eq_false_iff_ne.mpr comma]

def braces (d : Decimal) (b : Brace) (policy : Policy) (input : String) (i : Nat) :
    Result Bounds := do
  let (minimum,j) ← resumed b.minimum 6 7 input i (number d policy input (i+1))
  let needed : Result Nat :=
    match minimum with
    | none => .error (bad .malformedCount (sourceSpan input i j)
        "expected a decimal lower bound after '{'" .lower)
    | some k => .ok k
  let lo ← resumed b.present 10 11 input j needed
  match delimiter b (nextChar input j) with
  | 17 => closeBrace b policy input i j lo (some lo)
  | 16 => do
    let (hi,stop) ← resumed b.maximum 21 22 input j (number d policy input (j+1))
    closeBrace b policy input i stop lo hi
  | 14 | 15 => throw (delim input i j false)
  | _ => throw (abortAt input j)

theorem braces_exact (policy : Policy) (input : String) (i : Nat) :
    braces decimal brace policy input i = captured.braces policy input i := by
  simp only [braces,MatchRelB2MirCount.CountPlan.braces,number_exact,close_exact,
    delimiter_exact,show brace.minimum = ⟨6,7⟩ from rfl,show brace.present = ⟨10,11⟩ from rfl,
    show brace.maximum = ⟨21,22⟩ from rfl, resumed_pair]
  cases captured.number policy input (i+1) with
  | error => rfl
  | ok pair =>
    rcases pair with ⟨_ | lo,j⟩
    · rfl
    simp only [Bind.bind,Except.bind,show captured.comma = ',' from rfl]
    by_cases stop : nextChar input j = some '}'
    · simp only [stop,↓reduceIte]
    · by_cases comma : nextChar input j = some ','
      · simp only [ite_eq_right stop,ite_eq_left comma]
      · cases (nextChar input j).isSome <;>
          simp only [ite_eq_right stop,ite_eq_right comma,Bool.false_eq_true,↓reduceIte]

def dispatch (p : Program) : Option Char → Nat
  | none => p.look.zero
  | some c => if p.look.one = 7 then p.dispatch.edge c else 3

def quant (p : Program) (policy : Policy) (input : String) (i : Nat) : Result (Option Bounds) :=
  match dispatch p (nextChar input i) with
  | 8 | 9 => .ok none
  | 13 => .ok (some ⟨p.starMin,none,i+1,false⟩)
  | 12 => .ok (some ⟨p.plusMin,none,i+1,false⟩)
  | 11 => .ok (some ⟨p.questionMin,some p.questionMax,i+1,false⟩)
  | 10 => (resumed p.braced 22 23 input i (braces p.digits p.brace policy input i)).map some
  | _ => .error (abortAt input i)

theorem dispatch_other (c : Char) (star : c ≠ '*') (plus : c ≠ '+')
    (question : c ≠ '?') (opening : c ≠ '{') : dispatch canonical (some c) = 9 := by
  simp [dispatch,canonical,Table.edge,List.lookup,beq_eq_false_iff_ne.mpr star,
    beq_eq_false_iff_ne.mpr plus,beq_eq_false_iff_ne.mpr question,beq_eq_false_iff_ne.mpr opening]

theorem quant_exact (policy : Policy) (input : String) (i : Nat) :
    quant canonical policy input i = MatchRelB2MirCountRefine.quantWith captured
      MatchRelB2MirGrammarCaptured.captured policy input i := by
  rw [MatchRelB2MirCountRefine.quant_exact,quant,MatchRelB2MirGrammar.Grammar.quant]
  cases nextChar input i with
  | none => rfl
  | some c =>
    by_cases star : c = '*'
    · subst c; rfl
    by_cases plus : c = '+'
    · subst c; rfl
    by_cases question : c = '?'
    · subst c; rfl
    by_cases opening : c = '{'
    · subst c
      change (resumed ⟨22,23⟩ 22 23 input i (braces decimal brace policy input i)).map some =
        (ParserSites.braces policy input i).map some
      rw [resumed_pair,braces_exact,MatchRelB2MirCountRefine.braces_exact]
    · rw [dispatch_other c star plus question opening]
      change Except.ok none = _
      split <;> simp_all

/-- The two reads following bb24 use the same unconsumed character. A
suffix takes the unsupported arm at bb27 before the second quantifier
guard can route the same character to the syntax diagnostic at bb42. -/
def suffixEdge (p : Program) : Option Char → Nat
  | none => if p.lazyPeek.zero = 36 ∧ p.extraPeek.zero = 38 then p.extra.zero else 3
  | some c =>
    let first := if p.lazyPeek.one = 26 then p.lazyCases.edge c else 3
    if first = 36 then
      let later := if p.extraPeek.one = 39 then p.extraCases.edge c else 3
      match later with
      | 38 => p.extra.zero
      | 40 => p.extra.one
      | _ => 3
    else first

theorem suffix_edge_exact (c : Char) :
    suffixEdge canonical (some c) =
      if c = '?' ∨ c = '+' then 27 else if c = '*' ∨ c = '{' then 42 else 53 := by
  by_cases lazy : c = '?'
  · subst c; rfl
  by_cases possessive : c = '+'
  · subst c; rfl
  by_cases star : c = '*'
  · subst c; rfl
  by_cases braceStart : c = '{'
  · subst c; rfl
  simp [suffixEdge,canonical,Table.edge,List.lookup,lazy,possessive,star,braceStart,
    beq_eq_false_iff_ne.mpr lazy,beq_eq_false_iff_ne.mpr possessive,
    beq_eq_false_iff_ne.mpr star,beq_eq_false_iff_ne.mpr braceStart]

def suffix (p : Program) (input : String) (i : Nat) : Option Fault :=
  let ch := nextChar input i
  let span := sourceSpan input i (i+1)
  match suffixEdge p ch, ch with
  | 53, _ => none
  | 27, some c => some (decline .lazyOrPossessive span
      ("lazy or possessive quantifier suffix " ++ MatchCLI.showChar c ++ " is not supported") .suffix)
  | 42, some c => some (bad .repeatedQuantifier span
      ("multiple quantifiers are not allowed; found " ++ MatchCLI.showChar c))
  | _,_ => some (abortAt input i)

theorem suffix_exact (input : String) (i : Nat) :
    suffix canonical input i = MatchRelB2MirGrammar.rejectSuffix input i := by
  rw [suffix, MatchRelB2MirGrammar.rejectSuffix]
  cases nextChar input i with
  | none => rfl
  | some c =>
    by_cases early : c = '?' ∨ c = '+'
    · simp only [suffix_edge_exact,ite_eq_left early]
    · by_cases second : c = '*' ∨ c = '{'
      · simp only [suffix_edge_exact,ite_eq_right early,ite_eq_left second]
      · simp only [suffix_edge_exact,ite_eq_right early,ite_eq_right second]

def run (p : Program) (policy : Policy) (input : String) (a : Parsed) : Result Parsed := do
  match ← quant p policy input a.next with
  | none => return a
  | some bound =>
    match suffix p input bound.next with
    | some fault => throw fault
    | none => return ⟨RustParserRepeat.repeated input a.expr bound,bound.next⟩

theorem run_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (policy : Policy) (input : String) (a : Parsed) :
    run p policy input a = MatchRelB2MirCountRefine.repeatWith captured
      MatchRelB2MirGrammarCaptured.captured policy input a := by
  have eq := (decode_iff.mp ok).2.1
  simp only [eq,run,MatchRelB2MirCountRefine.repeatWith,quant_exact,suffix_exact]
  rfl

def afterAtom (p : Program) (policy : Policy) (input : String) (i : Nat) (prior : Result Parsed) :
    Result Parsed :=
  resumed p.atom 4 5 input i prior >>= run p policy input

theorem after_atom_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (policy : Policy) (input : String) (i : Nat) (prior : Result Parsed) :
    afterAtom p policy input i prior =
      prior >>= MatchRelB2MirCountRefine.repeatWith captured
        MatchRelB2MirGrammarCaptured.captured policy input := by
  have jmp : p.atom = ⟨4,5⟩ := by rw [(decode_iff.mp ok).2.1]; rfl
  rw [afterAtom,jmp,resumed_pair,funext (run_exact ok policy input)]

end RegexRel.SourceMatch.Trust.Repetition

/-! Character classes. Decode the class-loop, class-atom and lookahead
control transfers from the same capture. The specification groups each
token with its scalar cursor. An absent right token still preserves any
earlier lexical fault through ParserSites.incomplete. Literal decoding,
escape meanings and the character-set operations retain the frontend
primitive contracts. The resulting list reaches the pinned class finisher. -/

namespace RegexRel.SourceMatch.Trust.ClassLoop
open PublicPin (Body pin57282 pin57855 pin58128 pin58163 pin53984)
open Repetition (Table Jump jump table)
open RegexSourceLanguage (Policy ClassToken ClassItem Escape)
open RustParserStream (peek peekN sourceSpan)
open RustParserClass (ClassWalk)
open RustParserRecursive (Parsed)
open ParserSites (Result Hit bad incomplete inspectToken)
open MatchRelB2MirClassCaptured (captured)
open MatchRelB2MirEndpoint (Address)

structure Atom where
  bump : Jump
  isEnd : Jump
  saw : Jump
  slash : Jump
  deriving DecidableEq, Repr

structure Range where
  peek : Jump
  mark : Table
  dash : Jump
  ahead : Jump
  endChar : Table
  extend : Jump
  deriving DecidableEq, Repr

structure Control where
  atom : Atom
  range : Range
  negPeek : Jump
  negChar : Table
  negBranch : Jump
  head : Jump
  endChar : Jump
  endSeen : Jump
  left : Jump
  right : Jump
  leftLit : Jump
  rightLit : Jump
  order : Jump
  deriving DecidableEq, Repr

def atomControl : Atom := ⟨⟨5,6⟩,⟨13,10⟩,⟨11,13⟩,⟨15,14⟩⟩
def rangeControl : Range :=
  ⟨⟨34,35⟩,⟨[('-',36)],34⟩,⟨69,38⟩,⟨42,41⟩,⟨[(']',42)],40⟩,⟨44,69⟩⟩
def control : Control :=
  ⟨atomControl,rangeControl,⟨2,3⟩,⟨[('^',4)],2⟩,⟨8,6⟩,⟨17,16⟩,⟨27,18⟩,⟨27,19⟩,
   ⟨31,32⟩,⟨49,50⟩,⟨51,52⟩,⟨51,53⟩,⟨57,56⟩⟩

def bodies : List Body := [pin57282,pin57855,pin58128,pin58163,pin53984]

def candidate (image : List String) : Option Control := do
  let a := Artifact.rows (pin57855.codeAt image)
  let lines := Artifact.rows (pin57282.codeAt image)
  let check ← table a "_3"
  let seen : Jump := ⟨check.edge (Char.ofNat 0),check.other⟩
  let atom : Atom := ⟨← jump a 11,← jump a 18,seen,← jump a 20⟩
  let r : Range := ⟨← jump lines 44,← table lines "(((_42 as Some).0: (usize, char)).1: char)",
    ← jump lines 41,← jump lines 48,← table lines "(((_46 as Some).0: (usize, char)).1: char)",
    ← jump lines 45⟩
  return ⟨atom,r,← jump lines 7,← table lines "(((_5 as Some).0: (usize, char)).1: char)",
    ← jump lines 4,← jump lines 18,← jump lines 19,← jump lines 20,← jump lines 38,← jump lines 56,
    ← jump lines 66,← jump lines 65,← jump lines 72⟩

/-- Keep the recognition proof for the dependent class-set constructor.
The program contains the actual decoded fields. -/
structure Program where
  cfg : Control
  supported : cfg = control
  deriving DecidableEq, Repr

def canonical : Program := ⟨control,rfl⟩

def decode (mir : String) : Option Program := do
  let image := Artifact.rows mir
  let cfg ← candidate image
  if h : cfg = control then
    if bodies.all (fun b => b.check image) then some ⟨cfg,h⟩ else none
  else none

theorem decoded_bodies {mir : String} {p : Program} (ok : decode mir = some p) :
    candidate (Artifact.rows mir) = some p.cfg ∧
    ∀ b ∈ bodies, PublicPin.Bound b (Artifact.rows mir) := by
  obtain ⟨v,read,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  · split at h
    · rename_i checks
      cases h
      exact ⟨read,by simpa only [List.all_eq_true,PublicPin.Body.check_iff] using checks⟩
    · contradiction
  · contradiction

theorem admitted {mir : String} {p : Program} (ok : decode mir = some p) : p = canonical := by
  have checked := (decoded_bodies ok).1
  obtain ⟨_,rfl⟩ := p
  rfl

def negated (cfg : Control) (input : String) (start : Nat) : Bool :=
  let dest := match peek input (start+1) with
    | none => cfg.negPeek.zero
    | some e => if cfg.negPeek.one = 3 then cfg.negChar.edge e.character else 30
  (if dest = 4 then cfg.negBranch.one else cfg.negBranch.zero) == 6

theorem negated_exact (input : String) (start : Nat) :
    negated control input start = captured.isNegated input start := by
  rw [negated, MatchRelB2MirClass.ClassPlan.isNegated]
  cases peek input (start+1) with
  | none => rfl
  | some e =>
    by_cases yes : e.character = '^'
    · simp [control,Table.edge,yes,MatchRelB2MirClassCaptured.captured]
    · simp [control,Table.edge,List.lookup,beq_eq_false_iff_ne.mpr yes,
        MatchRelB2MirClassCaptured.captured]

def atomEdge (a : Atom) (seen : Bool) (ch : Char) : Nat :=
  let dst := if ch = ']' then a.isEnd.one else a.isEnd.zero
  let next := if dst = 10 then (if seen then a.saw.one else a.saw.zero) else dst
  if next = 13 then (if ch = '\\' then a.slash.one else a.slash.zero) else next

def token (a : Atom) (input : String) (seen : Bool) (i : Nat) : Option (ClassToken × Nat) := do
  let e ← peek input i
  if a.bump.zero = 5 then
    match atomEdge a seen e.character with
    | 11 => return (.raw ']',i+1)
    | 14 =>
      let escaped ← peekN input i 1
      return (.escaped escaped.character,i+2)
    | 15 => return (.raw e.character,i+1)
    | _ => none
  else none

theorem token_exact (input : String) (seen : Bool) (i : Nat) :
    token atomControl input seen i = RustParserClass.token input i := by
  rw [token,RustParserClass.token]
  cases peek input i with
  | none => rfl
  | some e =>
    by_cases last : e.character = ']'
    · cases seen <;> simp [atomControl,atomEdge,last]
    · by_cases slash : e.character = '\\'
      · simp [atomControl,atomEdge,slash]
      · simp [atomControl,atomEdge,last,slash]

/-- A dash introduces a range only with a following non-closing scalar.
No second scalar is consumed on the failed lookahead path. -/
def look (r : Range) (input : String) (i : Nat) : Bool :=
  let mark := match peek input i with
    | none => r.peek.zero
    | some e => if r.peek.one = 35 then r.mark.edge e.character else 30
  let next := if mark = 36 then r.dash.one else r.dash.zero
  if next = 38 then
    let stop := match peekN input i 1 with
      | none => r.ahead.zero
      | some e => if r.ahead.one = 41 then r.endChar.edge e.character else 30
    (if stop = 40 then r.extend.zero else r.extend.one) == 44
  else false

theorem look_exact (input : String) (i : Nat) :
    look rangeControl input i = captured.rangeLook input i := by
  rw [look,MatchRelB2MirClass.ClassPlan.rangeLook]
  cases peek input i with
  | none => rfl
  | some e =>
    cases peekN input i 1 with
    | none =>
      cases h : e.character == '-' <;> simp [rangeControl,Table.edge,List.lookup,h]
    | some next =>
      change _ = (e.character == '-' && next.character != ']')
      cases h : e.character == '-' <;> cases k : next.character == ']' <;>
        simp [rangeControl,Table.edge,List.lookup,h,k,bne]

def item (cfg : Control) (input : String) (seen : Bool) (i : Nat) : Option (ClassItem × Nat) := do
  let (first,j) ← token cfg.atom input seen i
  if look cfg.range input j then
    let (last,k) ← token cfg.atom input true (j+1)
    pure (.range first last,k)
  else pure (.unit first,j)

theorem item_exact (input : String) (seen : Bool) (i : Nat) :
    item control input seen i = captured.item input i := by
  simp only [item, MatchRelB2MirClass.ClassPlan.item,show control.atom = atomControl from rfl,
    show control.range = rangeControl from rfl,token_exact,look_exact]

/-- The tested options are the two literal fields, not whether an atom
denotes a nonempty set. A charset escape is never a literal endpoint. -/
def combine (cfg : Control) (s : String) (i j k : Nat) (a b : Escape) : Except Hit CharClass :=
  let unsupported : Except Hit CharClass :=
    .error ⟨.nonLiteralRange,.declined ⟨"character-class ranges require literal endpoints",
      MatchCLI.place (sourceSpan s j k),.general⟩⟩
  let left := match a with
    | .literal _ => cfg.leftLit.one
    | .charSet _ => cfg.leftLit.zero
  let right := match b with
    | .literal _ => cfg.rightLit.one
    | .charSet _ => cfg.rightLit.zero
  if left = 52 ∧ right = 53 then
    match a,b with
    | .literal x,.literal y =>
      let target := if x > y then cfg.order.one else cfg.order.zero
      if target = 57 then .ok (.interval ⟨x.toNat,y.toNat⟩)
      else .error ⟨.reversedRange,.invalid ⟨MatchCLI.place (sourceSpan s i k),MatchCLI.reversed x y,.general⟩⟩
    | _,_ => unsupported
  else unsupported

theorem combine_exact (s : String) (i j k : Nat) (a b : Escape) :
    combine control s i j k a b = ParserSites.combine s i j k a b := by
  cases a <;> cases b <;> try rfl
  rename_i x y
  by_cases le : x ≤ y
  · simp [combine,control,ParserSites.combine,le,not_lt.mpr le]
  · simp [combine,control,ParserSites.combine,le,lt_of_not_ge le]

def resume (jmp : Jump) (ok fail : Nat) (t : Except Hit Escape) : Except Hit Escape :=
  match t with
  | .ok x => if jmp.zero = ok then .ok x else .error ⟨.missingAtom,(ParserSites.abortAt "" 0).report⟩
  | .error e => if jmp.one = fail then .error e else .error ⟨.missingAtom,(ParserSites.abortAt "" 0).report⟩

theorem resume_exact (ok fail : Nat) (t : Except Hit Escape) :
    resume ⟨ok,fail⟩ ok fail t = t := by cases t <;> simp [resume]

def interpret (cfg : Control) (p : Policy) (s : String) (first : Bool) (i k : Nat) :
    ClassItem → Except Hit CharClass
  | .unit a => do
    match ← resume cfg.left 31 32 (inspectToken p first a (sourceSpan s i k)) with
    | .literal v => return literal v.toNat
    | .charSet t => return t
  | .range a b => do
    let j := i + a.spelling.length
    let x ← resume cfg.left 31 32 (inspectToken p first a (sourceSpan s i j))
    let y ← resume cfg.right 49 50 (inspectToken p false b (sourceSpan s (j+1) k))
    combine cfg s i j k x y

theorem interpret_exact (p : Policy) (s : String) (first : Bool) (i k : Nat) (a : ClassItem) :
    interpret control p s first i k a = ParserSites.itemAt p s first i k a := by
  cases a <;> simp only [interpret,ParserSites.itemAt,ParserSites.rangeAt,
    show control.left = ⟨31,32⟩ from rfl,show control.right = ⟨49,50⟩ from rfl,
    resume_exact,combine_exact]; rfl

def head (cfg : Control) (seen : Bool) : Option RustParserStream.Entry → Nat
  | none => cfg.head.zero
  | some e =>
    if cfg.head.one = 16 then
      let dst := if e.character = ']' then cfg.endChar.one else cfg.endChar.zero
      if dst = 18 then (if seen then cfg.endSeen.one else cfg.endSeen.zero) else dst
    else 30

theorem head_present (seen : Bool) (e : RustParserStream.Entry) :
    head control seen (some e) = if seen && e.character == ']' then 19 else 27 := by
  by_cases bracket : e.character = ']'
  · cases seen <;> simp [head,control,bracket]
  · simp [head,control,bracket]

def walk (cfg : Control) (p : Policy) (s : String) (start : Nat) :
    Nat → Bool → Nat → Result ClassWalk
  | 0,_,i => .error (bad .unterminatedClass (sourceSpan s start i) "unterminated character class")
  | fuel+1,seen,i =>
    match head cfg seen (peek s i) with
    | 17 => .error (bad .unterminatedClass (sourceSpan s start i) "unterminated character class")
    | 19 => .ok ⟨[],i+1⟩
    | 27 =>
      match item cfg s seen i with
      | none => .error (incomplete p s (!seen) i)
      | some (tok,k) =>
        match interpret cfg p s (!seen) i k tok with
        | .error hit => .error ⟨⟨hit.why,sourceSpan s i k⟩,hit.output⟩
        | .ok cls => (walk cfg p s start fuel true k).map
            (fun tail => ⟨(tok,cls) :: tail.entries,tail.stop⟩)
    | _ => .error (ParserSites.abortAt s i)

theorem walk_exact (p : Policy) (s : String) (start fuel : Nat) (seen : Bool) (i : Nat) :
    walk control p s start fuel seen i = captured.walk p s start fuel seen i := by
  induction fuel generalizing seen i with
  | zero => rfl
  | succ fuel ih =>
    rw [walk,MatchRelB2MirClass.ClassPlan.walk]
    cases peek s i with
    | none => rfl
    | some e =>
      rw [head_present]
      by_cases endHere : (seen && e.character == ']') = true
      · simp only [ite_eq_left endHere]
      · simp only [ite_eq_right endHere,item_exact,interpret_exact,ih]; rfl

def entries (cfg : Control) (policy : Policy) (s : String) (i : Nat) : Result (Bool × ClassWalk) := do
  let invert := negated cfg s i
  let walked ← walk cfg policy s i (s.toList.length+1) false (i + if invert then 2 else 1)
  return (invert,walked)

theorem entries_exact (cfg : Control) (checked : cfg = control)
    (policy : Policy) (s : String) (i : Nat) :
    entries cfg policy s i = captured.entries policy s i := by
  simp only [checked,entries,MatchRelB2MirClass.ClassPlan.entries,negated_exact,walk_exact]

def ranges (p : Program) (a : Address) (policy : Policy) (s : String) (i : Nat) :
    Result (List Interval × Nat) :=
  match scan : entries p.cfg policy s i with
  | .error fault => .error fault
  | .ok (invert,walked) =>
    let proof := (entries_exact p.cfg p.supported policy s i).symm.trans scan
    .ok (MatchRelB2MirEndpoint.classFinish a policy s i invert walked proof,walked.stop)

theorem ranges_exact (p : Program) (a : Address) (policy : Policy) (s : String) (i : Nat) :
    ranges p a policy s i = MatchRelB2MirEndpoint.classResult a policy s i := by
  unfold ranges MatchRelB2MirEndpoint.classResult
  split
  all_goals
    rename_i scan
    have same := (entries_exact p.cfg p.supported policy s i).symm.trans scan
    split <;> rename_i read <;> rw [read] at same <;> cases same; rfl

def run (p : Program) (a : Address) (policy : Policy) (input : String) (i : Nat) : Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass policy input i (ranges p a policy input i)
    ((ranges_exact p a policy input i).trans (MatchRelB2MirEndpoint.class_result_exact a policy input i))

theorem run_canonical (a : Address) (policy : Policy) (input : String) (i : Nat) :
    run canonical a policy input i = MatchRelB2MirEndpoint.classNode a policy input i :=
  (MatchRelB2MirClassRefine.decode_class_exact policy input i _ _).trans
    (MatchRelB2MirClassRefine.decode_class_exact policy input i _ _).symm

theorem run_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (a : Address) (policy : Policy) (input : String) (i : Nat) :
    run p a policy input i = MatchRelB2MirEndpoint.classNode a policy input i := by
  rw [admitted ok,run_canonical]

end RegexRel.SourceMatch.Trust.ClassLoop
