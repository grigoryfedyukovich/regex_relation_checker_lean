module

public import RegexRel.SourceMatch.Trust.OnlineCursorSteps

/-! Read counted repetition under the admitted repeat request. The
decoded digit loop advances along collected entries only up to the first
non-digit or overflow, and suffix diagnostics use the reached byte offsets. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineCursorRepeat

open OnlineCursorSteps (read)
open ClassEntrySpans (span eofSpan offset abortAt)
open ParserSites (Result Fault bad decline)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry)
open RustAstAdapter (Expr)
open RustParserRepeat (Bounds)

def scan (d : Repetition.Decimal) (limit : Nat) : Nat → Nat → List Entry → Except Nat (Nat × Nat)
  | i,a,[] => if d.peek.zero = 14 then .ok (i,a) else .error i
  | i,a,row::rest =>
    if d.peek.one = 4 then
      match RustParserNumber.digit row.character with
      | none => if d.digit.zero = 14 then .ok (i,a) else .error i
      | some n =>
        if d.digit.one = 6 then
          match Repetition.arithmetic d limit a n with
          | none => if d.updated.one = 13 then .error i else .ok (i,a)
          | some value => if d.updated.zero = 12 then scan d limit (i+1) value rest else .error i
        else .error i
    else .error i

theorem scan_rows (d : Repetition.Decimal) (width i a : Nat) (rows : List Entry) :
    scan d width i a rows = Repetition.scan d width i a (rows.map Entry.character) := by
  induction rows generalizing i a with
  | nil => rfl
  | cons row rows ih =>
    simp only [scan,Repetition.scan,List.map_cons,ih]
    cases RustParserNumber.digit row.character with
    | none => rfl
    | some value => cases Repetition.arithmetic d width a value <;> rfl

theorem arithmetic_exact (m a n : Nat) :
    Repetition.arithmetic Repetition.decimal m a n = ParserSites.step m a n := by
  unfold Repetition.arithmetic ParserSites.step
  change (if a * 10 ≤ m then if a*10+n ≤ m then some (a*10+n) else none else none) = _
  rw [Nat.mul_comm a 10]
  split_ifs <;> first | rfl | omega

theorem decimal_exact (limit i a : Nat) (chars : List Char) :
    Repetition.scan Repetition.decimal limit i a chars = ParserSites.readDigits limit i a chars := by
  induction chars generalizing i a with
  | nil => rfl
  | cons ch more ih =>
    rw [Repetition.scan,ParserSites.readDigits]
    cases RustParserNumber.digit ch with
    | none => rfl
    | some digit =>
      change (match Repetition.arithmetic Repetition.decimal limit a digit with
        | none => Except.error i
        | some value => Repetition.scan Repetition.decimal limit (i+1) value more) = _
      rw [arithmetic_exact]
      change (match ParserSites.step limit a digit with
        | none => Except.error i
        | some value => Repetition.scan Repetition.decimal limit (i+1) value more) =
        (match ParserSites.step limit a digit with
        | none => Except.error i
        | some value => ParserSites.readDigits limit (i+1) value more)
      cases ParserSites.step limit a digit with
      | none => rfl
      | some value => exact ih (i+1) value

def number (d : Repetition.Decimal) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result (Option Nat × Nat) :=
  match scan d p.wordMax i d.initial (s.state.entries.drop i) with
  | .error j => .error (bad .countOverflow (span s i (j+1))
      "repetition bound overflows the representable range" .overflow)
  | .ok (j,v) => .ok (if j = i then none else some v,j)

theorem number_exact (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    number Repetition.decimal p s i = ParserSites.number p s.state.input i := by
  unfold number ParserSites.number
  rw [scan_rows,List.map_drop,OnlineCursorSteps.collected,decimal_exact]
  change (match ParserSites.readDigits p.wordMax i 0 (s.state.input.toList.drop i) with
    | .error j => Except.error (bad .countOverflow (span s i (j+1))
        "repetition bound overflows the representable range" .overflow)
    | .ok (j,v) => Except.ok (if j = i then (none : Option Nat) else some v,j)) = _
  simp only [ClassEntrySpans.span_exact]
  cases ParserSites.readDigits p.wordMax i 0 (s.state.input.toList.drop i) <;> rfl

def delim (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (i j : Nat) (comma : Bool) : Fault :=
  let current := span s j (j+1)
  let report := match read im s j with
    | some c => MatchCLI.Rejection.invalid ⟨MatchCLI.place current,MatchCLI.wrongClose comma c,.general⟩
    | none => .invalid ⟨MatchCLI.place (eofSpan s i),"unterminated repetition",.general⟩
  ⟨⟨.malformedCount,current⟩,report⟩

theorem delim_exact (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (i j : Nat) (comma : Bool) :
    delim im s i j comma = ParserSites.delim s.state.input i j comma := by
  simp only [delim,ParserSites.delim,OnlineCursorSteps.read_exact,RustParserRepeat.oneCharSpan,
    ClassEntrySpans.span_exact, ClassEntrySpans.eof_span]
  cases RustParserRecursive.nextChar s.state.input j <;> rfl

def close (im : CursorRoute.Image mir) (p : Policy) (s : ClassRoute.Ready) (i j lo : Nat)
    (hi : Option Nat) : Result Bounds :=
  if read im s j = some '}' then ParserSites.bounds p (span s i (j+1)) j lo hi
  else .error (delim im s i j true)

theorem close_exact (im : CursorRoute.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i j lo : Nat) (hi : Option Nat) :
    close im p s i j lo hi = ParserSites.close p s.state.input i j lo hi := by
  simp only [close,ParserSites.close,OnlineCursorSteps.read_exact,RustParserRecursive.nextChar,
    ClassEntrySpans.span_exact,delim_exact]

def braces (d : Repetition.Decimal) (im : CursorRoute.Image mir) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) : Result Bounds := do
  let (low,j) ← number d p s (i+1)
  let some lo := low | throw (bad .malformedCount (span s i j)
      "expected a decimal lower bound after '{'" .lower)
  match read im s j with
  | some '}' => close im p s i j lo (some lo)
  | some ',' =>
    let (hi,k) ← number d p s (j+1)
    close im p s i k lo hi
  | _ => throw (delim im s i j false)

theorem braces_exact (im : CursorRoute.Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    braces Repetition.decimal im p s i = ParserSites.braces p s.state.input i := by
  simp only [braces,ParserSites.braces,OnlineCursorSteps.read_exact,number_exact,close_exact,
    ClassEntrySpans.span_exact,delim_exact]
  cases ParserSites.number p s.state.input (i+1) with
  | error => rfl
  | ok pair =>
    obtain ⟨low,j⟩ := pair
    cases low with
    | none => rfl
    | some lo => cases RustParserRecursive.nextChar s.state.input j <;> rfl

def quant (rules : Repetition.Program) (im : CursorRoute.Image mir) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) : Result (Option Bounds) :=
  match Repetition.dispatch rules (read im s i) with
  | 8 | 9 => .ok none
  | 13 => .ok (some ⟨rules.starMin,none,i+1,false⟩)
  | 12 => .ok (some ⟨rules.plusMin,none,i+1,false⟩)
  | 11 => .ok (some ⟨rules.questionMin,some rules.questionMax,i+1,false⟩)
  | 10 =>
    match braces rules.digits im p s i with
    | .ok bounds => if rules.braced.zero = 22 then .ok (some bounds) else .error (abortAt s i)
    | .error f => if rules.braced.one = 23 then .error f else .error (abortAt s i)
  | _ => .error (abortAt s i)

theorem quant_exact (im : CursorRoute.Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    quant Repetition.canonical im p s i = ParserSites.quant p s.state.input i := by
  simp only [quant,ParserSites.quant,OnlineCursorSteps.read_exact]
  cases read : RustParserRecursive.nextChar s.state.input i with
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
      have digits : Repetition.canonical.digits = Repetition.decimal := rfl
      simp only [Repetition.dispatch,digits,braces_exact]
      cases ParserSites.braces p s.state.input i <;> rfl
    rw [Repetition.dispatch_other c star plus question opening]
    symm
    split <;> first | rfl | simp_all

def suffix (rules : Repetition.Program) (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat) :
    Option Fault :=
  let ch := read im s i
  match Repetition.suffixEdge rules ch,ch with
  | 53, _ => none
  | 27, some c => some (decline .lazyOrPossessive (span s i (i+1))
      ("lazy or possessive quantifier suffix " ++ MatchCLI.showChar c ++ " is not supported") .suffix)
  | 42, some c => some (bad .repeatedQuantifier (span s i (i+1))
      ("multiple quantifiers are not allowed; found " ++ MatchCLI.showChar c))
  | _,_ => some (abortAt s i)

theorem suffix_exact (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat) :
    suffix Repetition.canonical im s i = ParserSites.suffixAt s.state.input i := by
  simp only [suffix,ParserSites.suffixAt,OnlineCursorSteps.read_exact,ClassEntrySpans.span_exact]
  cases read : RustParserRecursive.nextChar s.state.input i with
  | none => rfl
  | some c =>
    by_cases lazy : c = '?'
    · subst c; rfl
    by_cases possessive : c = '+'
    · subst c; rfl
    by_cases star : c = '*'
    · subst c; rfl
    by_cases brace : c = '{'
    · subst c; rfl
    rw [Repetition.suffix_edge_exact]
    simp only [lazy,possessive,star,brace,or_false,ite_false]
    symm
    split <;> first | rfl | simp_all

def repeatAt (rules : Repetition.Program) (im : CursorRoute.Image mir) (p : Policy)
    (s : ClassRoute.Ready) (body : Expr) (i : Nat) : Result (Expr × Nat) := do
  match ← quant rules im p s i with
  | none => pure (body,i)
  | some b =>
    match suffix rules im s b.next with
    | some f => throw f
    | none => pure (.repeat body b.lo b.hi ⟨body.span.start,offset s b.next⟩,b.next)

theorem repeat_exact (im : CursorRoute.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (body : Expr) (i : Nat) :
    repeatAt Repetition.canonical im p s body i = ParserSites.repeatAt p s.state.input body i := by
  simp only [repeatAt,ParserSites.repeatAt,quant_exact,suffix_exact,ClassEntrySpans.offset_exact,
    RustParserRepeat.repeated]
  cases ParserSites.quant p s.state.input i with
  | error => rfl
  | ok opt =>
    cases opt with
    | none => rfl
    | some bounds => cases ParserSites.suffixAt s.state.input bounds.next <;> rfl

end RegexRel.SourceMatch.Trust.OnlineCursorRepeat
