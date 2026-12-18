module

public import RegexRel.MatchCLI

@[expose] public section

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserNumber (digit scan checkedStep numeral)

def step (m a d : Nat) :=
  if 10 * a > m then none else
  if d > m - 10 * a then none else some (10 * a + d)

theorem step_eq (m a d : Nat) : step m a d = checkedStep m a d := by
  rw [RustParserNumber.checked_step,Nat.mul_comm a 10]
  unfold step
  split_ifs <;> first | rfl | omega

theorem step_over (m a d : Nat) : step m a d = none ↔ m < 10 * a + d := by
  rw [step_eq,RustParserNumber.checked_step,Nat.mul_comm a 10]
  split <;> simp_all

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserNumber (digit scan checkedStep numeral)

def readDigits (m : Nat) : Nat → Nat → Text → Except Nat (Nat × Nat)
  | i,a,[] => .ok (i,a)
  | i,a,c::cs =>
    match RustParserNumber.digit c with
    | none => .ok (i,a)
    | some d =>
      match step m a d with
      | none => .error i
      | some v => readDigits m (i+1) v cs

def advance (i : Nat) : Except Nat (Nat × Nat) → Except Nat (Nat × Nat)
  | .error k => .error (i+k)
  | .ok (n,v) => .ok (i+n,v)

theorem simulate (m i a : Nat) (xs : Text) :
    readDigits m i a xs = advance i (RustParserNumber.scan m a xs) := by
  induction xs generalizing i a with
  | nil => rfl
  | cons c cs ih =>
    rw [readDigits,RustParserNumber.scan]
    cases hd : RustParserNumber.digit c with
    | none => rfl
    | some d =>
      simp only [step_eq]
      cases hs : checkedStep m a d with
      | none => rfl
      | some v =>
        simp only [ih]
        cases RustParserNumber.scan m v cs with
        | error k => simp [advance,Nat.add_assoc,Nat.add_comm 1]
        | ok pair => rcases pair with ⟨n,w⟩; simp [advance,Nat.add_assoc,Nat.add_comm 1]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem overflow_at (m i : Nat) (xs : Text) (j : Nat) (h : readDigits m i 0 xs = .error j) :
    let ds := RustParserNumber.digits xs
    i ≤ j ∧ j-i < ds.length ∧ RustParserNumber.numeral 0 (ds.take (j-i)) ≤ m ∧
      m < RustParserNumber.numeral 0 (ds.take (j-i+1)) := by
  rw [simulate] at h
  have t := RustParserNumber.scan_exact m 0 xs (Nat.zero_le _)
  cases e : RustParserNumber.scan m 0 xs with
  | ok a => rw [e] at h; cases a; contradiction
  | error k =>
    rw [e] at h t
    obtain rfl := Except.error.inj h
    simp only [Nat.add_sub_cancel_left]
    exact ⟨by omega,t⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem digits_at (m i : Nat) (xs : Text) (j v : Nat) (h : readDigits m i 0 xs = .ok (j,v)) :
    let ds := RustParserNumber.digits xs
    j = i + ds.length ∧ v = RustParserNumber.numeral 0 ds ∧ v ≤ m ∧
      ((xs.drop (j-i)).head?).map (fun c => (RustParserNumber.digit c).isSome) ≠ some true := by
  rw [simulate] at h
  have t := RustParserNumber.scan_exact m 0 xs (Nat.zero_le _)
  cases e : RustParserNumber.scan m 0 xs with
  | error k => rw [e] at h; contradiction
  | ok a =>
    rcases a with ⟨k,w⟩
    rw [e] at h t
    simp only [advance,Except.ok.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rw [t.1]
    simp only [Nat.add_sub_cancel_left]
    exact ⟨True.intro,t.2.1,t.2.2,RustParserNumber.digits_keep_first_nondigit xs⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

structure Fault where
  raw : Failure
  report : Rejection

abbrev Result (α : Type) := Except Fault α

def forget {α : Type} : Result α → Except Failure α
  | .ok x => .ok x
  | .error e => .error e.raw

theorem forget_bind {α β : Type} (x : Result α) (k : α → Result β) :
    forget (x >>= k) = (forget x >>= fun a => forget (k a)) := by cases x <;> rfl

theorem forget_map {α β : Type} (x : Result α) (k : α → β) :
    forget (x.map k) = (forget x).map k := by cases x <;> rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem forget_ok {α : Type} (x : Result α) (y : α) :
    forget x = .ok y ↔ x = .ok y := by cases x <;> simp [forget]

theorem forget_error {α : Type} (x : Result α) (e : Failure) :
    forget x = .error e ↔ ∃ f, x = .error f ∧ f.raw = e := by
  cases x <;> simp [forget]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def bad (d : Diagnostic) (span : Span) (msg : String) (ad : Advice := .general) : Fault :=
  ⟨⟨d,span⟩,.invalid ⟨place span,msg,ad⟩⟩

def decline (d : Diagnostic) (span : Span) (msg : String) (ad : Tip := .general) : Fault :=
  ⟨⟨d,span⟩,.declined ⟨msg,place span,ad⟩⟩

def number (p : Policy) (s : String) (i : Nat) : Result (Option Nat × Nat) :=
  match readDigits p.wordMax i 0 (s.toList.drop i) with
  | .error j => .error (bad .countOverflow (sourceSpan s i (j+1))
      "repetition bound overflows the representable range" .overflow)
  | .ok (j,v) => .ok (if j = i then none else some v,j)

theorem number_eq (p : Policy) (s : String) (i : Nat) :
    forget (number p s i) = RustParserRepeat.localNumber p s i := by
  rw [number,simulate,RustParserRepeat.localNumber,RustParserNumber.parseNumber]
  cases RustParserNumber.scan p.wordMax 0 (s.toList.drop i) with
  | error k => rfl
  | ok pair =>
    rcases pair with ⟨n,v⟩
    simp only [advance,Nat.add_eq_left]
    rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem number_error (p : Policy) (s : String) (i : Nat) (f : Fault)
    (h : number p s i = .error f) :
    ∃ j, i ≤ j ∧ j < s.toList.length ∧ f.raw.reason = .countOverflow ∧
      locationOf f.report = place (sourceSpan s i (j+1)) ∧ guidance f.report = help .overflow := by
  unfold number at h
  split at h
  next j read =>
    obtain rfl := (Except.error.inj h).symm
    have a := overflow_at _ _ _ _ read
    have b : (RustParserNumber.digits (s.toList.drop i)).length ≤ (s.toList.drop i).length :=
      (List.takeWhile_prefix (fun c => (RustParserNumber.digit c).isSome)).length_le
    rw [List.length_drop] at b
    exact ⟨j,a.1,by have := a.2.1; omega,rfl,rfl,rfl⟩
  next => contradiction

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def bounds (p : Policy) (l : Span) (j lo : Nat) (hi : Option Nat) : Result Bounds :=
  let good := Except.ok (ε := Fault) (Bounds.mk lo hi (j+1) true)
  let high := Except.error (α := Bounds) (decline .repeatLimit l (limitText p.maxRepeat lo hi))
  match hi with
  | none => if p.maxRepeat < lo then high else good
  | some n => if n < lo then .error (bad .reversedCount l
      "repetition upper bound is smaller than lower bound")
    else if p.maxRepeat < n then high else good

theorem bounds_eq (p : Policy) (l : Span) (j lo : Nat) (hi : Option Nat) :
    forget (bounds p l j lo hi) =
      match RegexSourceLanguage.enforceRepeat p lo hi with
      | .ok a => .ok ⟨a.1,a.2,j+1,true⟩
      | .error d => .error ⟨d,l⟩ := by
  cases hi <;> simp only [bounds,RegexSourceLanguage.enforceRepeat,← Nat.not_le] <;>
    split_ifs <;> rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem limit_error (p : Policy) (l : Span) (j lo : Nat) (hi : Option Nat) :
    bounds p l j lo hi =
      .error (decline .repeatLimit l (limitText p.maxRepeat lo hi)) ↔
      (match hi with | none => p.maxRepeat < lo | some n => lo ≤ n ∧ p.maxRepeat < n) := by
  cases hi <;> simp only [bounds] <;> split_ifs <;>
    simp_all [decline,bad]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def delim (s : String) (i j : Nat) (comma : Bool) : Fault :=
  let old := RustParserRepeat.oneCharSpan s j
  let r := match nextChar s j with
    | some c => Rejection.invalid ⟨place old,wrongClose comma c,.general⟩
    | none => Rejection.invalid ⟨place (sourceSpan s i s.toList.length),
        "unterminated repetition",.general⟩
  ⟨⟨.malformedCount,old⟩,r⟩

theorem delim_char (s : String) (i j : Nat) (comma : Bool) (c : Char)
    (h : nextChar s j = some c) :
    (delim s i j comma).report =
      .invalid ⟨place (sourceSpan s j (j+1)),wrongClose comma c,.general⟩ := by
  rw [delim,h]; rfl

theorem delim_end (s : String) (i j : Nat) (comma : Bool) (h : s.toList.length ≤ j) :
    (delim s i j comma).report =
      .invalid ⟨⟨currentOffset s i,s.utf8ByteSize⟩,"unterminated repetition",.general⟩ := by
  simp [delim,nextChar,(RustParserStream.end_of_input s j).mpr h,place,sourceSpan,
    RustParserStream.current_offset_exact,RustParserStream.byte_width_exact]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def close (p : Policy) (s : String) (i j lo : Nat) (hi : Option Nat) : Result Bounds :=
  if (peek s j).map RustParserStream.Entry.character = some '}' then bounds p (sourceSpan s i (j+1)) j lo hi
  else .error (delim s i j true)

theorem close_eq (p : Policy) (s : String) (i j lo : Nat) (hi : Option Nat) :
    forget (close p s i j lo hi) = RustParserRepeat.closeBraces p s i j lo hi := by
  simp only [close,RustParserRepeat.closeBraces]
  split
  · rw [bounds_eq]; cases RegexSourceLanguage.enforceRepeat p lo hi <;> rfl
  · rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def braces (p : Policy) (s : String) (i : Nat) : Result Bounds := do
  let (low,j) ← number p s (i+1)
  let some lo := low | throw (bad .malformedCount (sourceSpan s i j)
    "expected a decimal lower bound after '{'" .lower)
  match nextChar s j with
  | some '}' => close p s i j lo (some lo)
  | some ',' =>
    let (hi,k) ← number p s (j+1)
    close p s i k lo hi
  | _ => throw (delim s i j false)

theorem braces_eq (p : Policy) (s : String) (i : Nat) :
    forget (braces p s i) = RustParserRepeat.parseBraces p s i := by
  unfold braces RustParserRepeat.parseBraces
  rw [forget_bind,number_eq]
  congr 1
  funext ⟨a,j⟩
  cases a with
  | none => rfl
  | some lo =>
    simp only [nextChar]
    split
    · rename_i h
      rw [h]
      exact close_eq ..
    · rename_i h
      rw [h]
      rw [forget_bind,number_eq]
      congr 1
      funext ⟨hi,k⟩
      exact close_eq ..
    · split <;> first | contradiction | rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem lower_missing (p : Policy) (s : String) (i : Nat)
    (h : number p s (i+1) = .ok (none,i+1)) :
    braces p s i = .error (bad .malformedCount (sourceSpan s i (i+1))
      "expected a decimal lower bound after '{'" .lower) := by
  rw [braces,h]; rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem after_lower (p : Policy) (s : String) (i j n : Nat)
    (h : number p s (i+1) = .ok (some n,j)) (e : nextChar s j = none) :
    braces p s i = .error (delim s i j false) := by
  simp only [braces,h,bind,Except.bind,e]; rfl

theorem after_upper (p : Policy) (s : String) (i j n k : Nat) (hi : Option Nat)
    (h : number p s (i+1) = .ok (some n,j)) (comma : nextChar s j = some ',')
    (u : number p s (j+1) = .ok (hi,k)) (e : nextChar s k = none) :
    braces p s i = .error (delim s i k true) := by
  simp only [braces,h,bind,Except.bind,comma,u]
  unfold nextChar at e
  simp [close,e]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def quant (p : Policy) (s : String) (i : Nat) : Result (Option Bounds) :=
  match nextChar s i with
  | some '*' => .ok (some ⟨0,none,i+1,false⟩)
  | some '+' => .ok (some ⟨1,none,i+1,false⟩)
  | some '?' => .ok (some ⟨0,some 1,i+1,false⟩)
  | some '{' => (braces p s i).map some
  | _ => .ok none

theorem quant_eq (p : Policy) (s : String) (i : Nat) :
    forget (quant p s i) = RustParserRepeat.quantifier p s i := by
  simp only [quant,RustParserRepeat.quantifier,nextChar]
  split <;> first | (rename_i h; rw [h]; first | rfl | exact (forget_map ..).trans (congrArg (fun x => Except.map some x) (braces_eq p s i))) | (split <;> first | contradiction | rfl)

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def suffixAt (s : String) (i : Nat) : Option Fault :=
  let l := sourceSpan s i (i+1)
  let lazyMsg := fun c => some (decline .lazyOrPossessive l
    ("lazy or possessive quantifier suffix " ++ showChar c ++ " is not supported") .suffix)
  let again := fun c => some (bad .repeatedQuantifier l
    ("multiple quantifiers are not allowed; found " ++ showChar c))
  match nextChar s i with
  | some '?' => lazyMsg '?'
  | some '+' => lazyMsg '+'
  | some '*' => again '*'
  | some '{' => again '{'
  | _ => none

theorem suffix_eq (s : String) (i : Nat) :
    (suffixAt s i).map Fault.raw = RustParserRepeat.suffix s i := by
  simp only [suffixAt,RustParserRepeat.suffix,nextChar]
  split <;> first | (rename_i h; rw [h]; rfl) | (split <;> first | contradiction | rfl)

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def repeatAt (p : Policy) (s : String) (body : Expr) (i : Nat) : Result (Expr × Nat) := do
  match ← quant p s i with
  | none => pure (body,i)
  | some b =>
    match suffixAt s b.next with
    | some f => throw f
    | none => pure (RustParserRepeat.repeated s body b,b.next)

theorem repeat_eq (p : Policy) (s : String) (body : Expr) (i : Nat) :
    forget (repeatAt p s body i) = RustParserRepeat.parseRepeat p s body i := by
  unfold repeatAt RustParserRepeat.parseRepeat
  rw [forget_bind,quant_eq]
  congr 1
  funext b
  cases b with
  | none => rfl
  | some b =>
    dsimp only
    rw [← suffix_eq]
    cases suffixAt s b.next <;> rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem quant_safety (p : Policy) (s : String) (i : Nat) (b : Bounds)
    (h : quant p s i = .ok (some b)) :
    i < b.next ∧ b.next ≤ s.toList.length ∧
    RustParserRepeat.OrderedBounds b.lo b.hi ∧ RustParserRepeat.Configured p b := by
  have t := (quant_eq p s i).symm.trans ((forget_ok ..).mpr h)
  have a := RustParserRepeat.quantifier_progress p s i b t
  have bds := RustParserRepeat.quantifier_bounds p s i b t
  exact ⟨a.1,a.2,bds.1,bds.2⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (token)
theorem token_end (s : String) (i j : Nat) (a : ClassToken)
    (h : token s i = some (a,j)) : j = i + a.spelling.length := by
  unfold token at h
  obtain ⟨e,_,t⟩ := Option.bind_eq_some_iff.mp h
  split at t
  · obtain ⟨b,_,u⟩ := Option.bind_eq_some_iff.mp t
    cases Option.some.inj u
    rfl
  · cases Option.some.inj t
    rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem char_extent (s : String) (i : Nat) (c : Char) (h : nextChar s i = some c) :
    currentOffset s (i+1) = currentOffset s i + c.utf8Size ∧
    currentOffset s i < currentOffset s (i+1) := by
  obtain ⟨e,read,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,_,a,b,d⟩ := RustParserStream.bump_success s i e read
  rw [← a]
  exact ⟨b,d⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def code : ClassToken → Char
  | .raw c | .escaped c => c

def lexical (d : Diagnostic) (l : Span) (c : Char) : Rejection :=
  match d with
  | .unknownEscape => .declined ⟨unsupportedEscape c,place l,.escape⟩
  | .backreference => .declined ⟨"backreferences are not regular and are not supported",place l,.general⟩
  | .assertion => .declined ⟨if c = 'b' then "word-boundary assertions are not supported"
      else "this zero-width assertion is not supported",place l,.general⟩
  | .nonAlphabetLiteral => .declined ⟨outside c,place l,.unicode⟩
  | .unterminatedClass => .invalid ⟨place l,"unterminated character class",.general⟩
  | _ => .invalid ⟨place l,"trailing backslash",.general⟩

theorem lexical_location (d : Diagnostic) (l : Span) (c : Char) :
    locationOf (lexical d l c) = place l := by cases d <;> rfl

theorem lexical_escape (l : Span) (a b : Char) :
    lexical .unknownEscape l a = lexical .unknownEscape l b ↔ a = b := by
  simp only [lexical,Rejection.declined.injEq,Issue.mk.injEq,exact_escape,and_true]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RegexSourceLanguage (Escape)
structure Hit where
  why : Diagnostic
  output : Rejection

def inspectToken (p : Policy) (first : Bool) (a : ClassToken) (l : Span) : Except Hit Escape :=
  match a.meaning p first with
  | .ok v => .ok v
  | .error d => .error ⟨d,lexical d l (code a)⟩

def projectHit {α : Type} : Except Hit α → Except Diagnostic α
  | .ok y => .ok y
  | .error h => .error h.why

theorem token_eq (p : Policy) (first : Bool) (a : ClassToken) (l : Span) :
    projectHit (inspectToken p first a l) = a.meaning p first := by
  rw [inspectToken]; cases a.meaning p first <;> rfl

theorem token_bad (p : Policy) (first : Bool) (a : ClassToken) (l : Span) (h : Hit)
    (read : inspectToken p first a l = .error h) :
    a.meaning p first = .error h.why ∧ locationOf h.output = place l := by
  unfold inspectToken at read
  split at read
  · contradiction
  next d hd =>
    cases Except.error.inj read
    exact ⟨hd,lexical_location ..⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RegexSourceLanguage (Escape)
def combine (s : String) (i j k : Nat) (a b : Escape) : Except Hit CharClass :=
  match a,b with
  | .literal x,.literal y =>
    if x ≤ y then .ok (.interval ⟨x.toNat,y.toNat⟩)
    else .error ⟨.reversedRange,.invalid ⟨place (sourceSpan s i k),reversed x y,.general⟩⟩
  | _,_ => .error ⟨.nonLiteralRange,.declined
      ⟨"character-class ranges require literal endpoints",place (sourceSpan s j k),.general⟩⟩

theorem combined (s : String) (i j k : Nat) (a b : Escape) (v : CharClass) :
    combine s i j k a b = .ok v ↔
      ∃ x y, a = .literal x ∧ b = .literal y ∧ x ≤ y ∧ v = .interval ⟨x.toNat,y.toNat⟩ := by
  cases a <;> cases b <;> simp [combine]
  split <;> simp_all [eq_comm]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem backwards (s : String) (i j k : Nat) (x y : Char) (h : y < x) :
    combine s i j k (.literal x) (.literal y) =
      .error ⟨.reversedRange,.invalid ⟨place (sourceSpan s i k),reversed x y,.general⟩⟩ := by
  simp [combine,not_le_of_gt h]

theorem reversed_arguments (s : String) (i j k : Nat) (x y a b : Char)
    (h : y < x) (t : b < a) :
    combine s i j k (.literal x) (.literal y) = combine s i j k (.literal a) (.literal b) ↔
      x = a ∧ y = b := by
  rw [backwards _ _ _ _ _ _ h,backwards _ _ _ _ _ _ t]
  simp [range_unique]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RegexSourceLanguage (Escape)
theorem nonliteral (s : String) (i j k : Nat) (a b : Escape)
    (h : ¬ ∃ x y, a = .literal x ∧ b = .literal y) :
    combine s i j k a b = .error ⟨.nonLiteralRange,.declined
      ⟨"character-class ranges require literal endpoints",place (sourceSpan s j k),.general⟩⟩ := by
  cases a <;> cases b <;> first | rfl | simp at h

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def rangeAt (p : Policy) (s : String) (first : Bool) (i j k : Nat)
    (a b : ClassToken) : Except Hit CharClass := do
  let x ← inspectToken p first a (sourceSpan s i j)
  let y ← inspectToken p false b (sourceSpan s (j+1) k)
  combine s i j k x y

theorem left_error (p : Policy) (s : String) (first : Bool) (i j k : Nat)
    (a b : ClassToken) (d : Diagnostic) (h : a.meaning p first = .error d) :
    rangeAt p s first i j k a b =
      .error ⟨d,lexical d (sourceSpan s i j) (code a)⟩ := by
  simp only [rangeAt,inspectToken,h]; rfl

theorem right_error (p : Policy) (s : String) (first : Bool) (i j k : Nat)
    (a b : ClassToken) (d : Diagnostic) (x : RegexSourceLanguage.Escape)
    (h : a.meaning p first = .ok x) (u : b.meaning p false = .error d) :
    rangeAt p s first i j k a b =
      .error ⟨d,lexical d (sourceSpan s (j+1) k) (code b)⟩ := by
  simp only [rangeAt,inspectToken,h,u]; rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem range_eq (p : Policy) (s : String) (first : Bool) (i j k : Nat) (a b : ClassToken) :
    projectHit (rangeAt p s first i j k a b) = (ClassItem.range a b).meaning p first := by
  unfold rangeAt inspectToken
  rw [ClassItem.meaning]
  cases a.meaning p first with
  | error => rfl
  | ok x =>
    cases b.meaning p false with
    | error => rfl
    | ok y =>
      cases x <;> cases y <;> try rfl
      simp only [bind,Except.bind,combine]
      split <;> rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def itemAt (p : Policy) (s : String) (first : Bool) (i k : Nat) : ClassItem → Except Hit CharClass
  | .unit a => do
    match ← inspectToken p first a (sourceSpan s i k) with
    | .literal v => pure (literal v.toNat)
    | .charSet t => pure t
  | .range a b => rangeAt p s first i (i+a.spelling.length) k a b

theorem item_eq (p : Policy) (s : String) (first : Bool) (i k : Nat) (item : ClassItem) :
    projectHit (itemAt p s first i k item) = item.meaning p first := by
  cases item with
  | range => exact range_eq ..
  | unit a =>
    rw [itemAt,ClassItem.meaning,inspectToken]
    cases a.meaning p first with
    | error => rfl
    | ok x => cases x <;> rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (token readItem canExtendRange)
theorem missing_item (s : String) (i : Nat) :
    readItem s i = none ↔ token s i = none ∨
      ∃ a j, token s i = some (a,j) ∧ canExtendRange s j = true ∧ token s (j+1) = none := by
  unfold readItem
  cases token s i with
  | none => simp
  | some t =>
    rcases t with ⟨a,j⟩
    cases h : canExtendRange s j <;> simp [h]
    cases token s (j+1) <;> simp
    exact ⟨_,_,Prod.mk.eta.symm⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (token)
theorem missing_token (s : String) (i : Nat) (e : RustParserStream.Entry)
    (h : peek s i = some e) :
    token s i = none ↔ e.character = '\\' ∧ s.toList.length = i+1 := by
  have a := (RustParserStream.bump_success s i e h).2.1
  by_cases slash : e.character = '\\'
  · cases read : peek s (i+1) with
    | none =>
      have := (RustParserStream.end_of_input s (i+1)).mp read
      simp [token,h,slash,RustParserStream.peekN,read,show s.toList.length = i+1 by omega]
    | some x =>
      have := (RustParserStream.bump_success s (i+1) x read).2.1
      simp [token,h,slash,RustParserStream.peekN,read,show s.toList.length ≠ i+1 by omega]
  · simp [token,h,slash]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (canExtendRange)
theorem range_look (s : String) (j : Nat) :
    canExtendRange s j = true ↔ nextChar s j = some '-' ∧
      ∃ c, nextChar s (j+1) = some c ∧ c ≠ ']' := by
  unfold canExtendRange nextChar RustParserStream.peekN
  cases peek s j <;> cases peek s (j+1) <;> simp

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (token readItem)
theorem broken_right (s : String) (i j : Nat) (a : ClassToken)
    (left : token s i = some (a,j)) (h : readItem s i = none) :
    nextChar s j = some '-' ∧ nextChar s (j+1) = some '\\' ∧ s.toList.length = j+2 := by
  rcases (missing_item ..).mp h with m | ⟨b,k,t,r,u⟩
  · rw [left] at m; contradiction
  · rw [left] at t
    cases Option.some.inj t
    obtain ⟨hy,c,ch,_⟩ := (range_look ..).mp r
    obtain ⟨e,read,rfl⟩ := Option.map_eq_some_iff.mp ch
    obtain ⟨slash,last⟩ := (missing_token _ _ _ read).mp u
    exact ⟨hy,by rw [ch,slash],last⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (token)
def trailing (s : String) (i : Nat) : Rejection :=
  .invalid ⟨place (sourceSpan s i s.toList.length),"trailing backslash",.general⟩

def incomplete (p : Policy) (s : String) (first : Bool) (i : Nat) : Fault :=
  let old := Failure.mk .trailingBackslash (sourceSpan s i s.toList.length)
  match token s i with
  | none => ⟨old,trailing s i⟩
  | some (a,j) =>
    match inspectToken p first a (sourceSpan s i j) with
    | .error h => ⟨old,h.output⟩
    | .ok _ => ⟨old,trailing s (j+1)⟩

theorem incomplete_raw (p : Policy) (s : String) (first : Bool) (i : Nat) :
    (incomplete p s first i).raw = ⟨.trailingBackslash,sourceSpan s i s.toList.length⟩ := by
  unfold incomplete
  split
  · rfl
  · split <;> rfl

theorem earlier_fault (p : Policy) (s : String) (first : Bool) (i j : Nat)
    (a : ClassToken) (d : Diagnostic) (read : token s i = some (a,j))
    (h : a.meaning p first = .error d) :
    (incomplete p s first i).report = lexical d (sourceSpan s i j) (code a) := by
  simp [incomplete,read,inspectToken,h]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (token readItem)
theorem later_slash (p : Policy) (s : String) (first : Bool) (i j : Nat)
    (a : ClassToken) (x : RegexSourceLanguage.Escape) (read : token s i = some (a,j))
    (ok : a.meaning p first = .ok x) (missing : readItem s i = none) :
    (incomplete p s first i).report = trailing s (j+1) ∧
    window s (sourceSpan s (j+1) s.toList.length) = ['\\'] := by
  have ⟨_,here,last⟩ := broken_right s i j a read missing
  constructor
  · simp [incomplete,read,inspectToken,ok]
  · rw [last,window_one]
    simp [nextChar,RustParserStream.peek_exact] at here
    rw [here]; rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (ClassWalk readItem)
def walkAt (p : Policy) (s : String) (start : Nat) : Nat → Bool → Nat → Result ClassWalk
  | 0,_,i => .error (bad .unterminatedClass (sourceSpan s start i) "unterminated character class")
  | fuel+1,seen,i =>
    match peek s i with
    | none => .error (bad .unterminatedClass (sourceSpan s start i) "unterminated character class")
    | some c =>
      if seen && c.character == ']' then .ok ⟨[],i+1⟩
      else
        match readItem s i with
        | none => .error (incomplete p s (!seen) i)
        | some (a,j) =>
          match itemAt p s (!seen) i j a with
          | .error hit => .error ⟨⟨hit.why,sourceSpan s i j⟩,hit.output⟩
          | .ok v => (walkAt p s start fuel true j).map
              (fun tail => ⟨(a,v)::tail.entries,tail.stop⟩)

theorem walk_close (p : Policy) (s : String) (start i fuel : Nat)
    (h : nextChar s i = some ']') :
    walkAt p s start (fuel+1) true i = .ok ⟨[],i+1⟩ := by
  obtain ⟨c,read,hc⟩ := Option.map_eq_some_iff.mp h
  simp [walkAt,read,hc]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (walk readItem)
theorem walk_eq (p : Policy) (s : String) (start fuel : Nat) (seen : Bool) (i : Nat) :
    forget (walkAt p s start fuel seen i) = walk p s start fuel seen i := by
  induction fuel generalizing seen i with
  | zero => rfl
  | succ fuel ih =>
    rw [walkAt,walk]
    cases peek s i with
    | none => rfl
    | some c =>
      dsimp only
      split
      · rfl
      · cases readItem s i with
        | none => exact congrArg Except.error (incomplete_raw p s (!seen) i)
        | some pair =>
          rcases pair with ⟨a,j⟩
          dsimp only
          rw [← item_eq p s (!seen) i j a]
          cases itemAt p s (!seen) i j a with
          | error hit => rfl
          | ok v =>
            simp only [projectHit,forget_map,ih]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (ClassWalk Trace walk_trace)
theorem walk_sound (p : Policy) (s : String) (start fuel : Nat) (seen : Bool) (i : Nat)
    (x : ClassWalk) (ok : walkAt p s start fuel seen i = .ok x) :
    Trace p s seen i x.entries x.stop :=
  walk_trace p s start fuel seen i x ((walk_eq ..).symm.trans ((forget_ok ..).mpr ok))

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (readItem)
theorem walk_tail (p : Policy) (s : String) (start fuel : Nat) (seen : Bool) (i j : Nat)
    (e : RustParserStream.Entry) (here : peek s i = some e)
    (go : (seen && e.character == ']') = false) (a : ClassItem) (v : CharClass)
    (read : readItem s i = some (a,j)) (ok : itemAt p s (!seen) i j a = .ok v)
    (f : Fault) (fail : walkAt p s start fuel true j = .error f) :
    walkAt p s start (fuel+1) seen i = .error f := by
  simp [walkAt,here,go,read,ok,fail,Except.map]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (startsNegated parseClass finish)
def bracketAt (p : Policy) (s : String) (i : Nat) : Result (List Interval × Nat) := do
  let neg := startsNegated s i
  let j := i + (if neg then 2 else 1)
  let x ← walkAt p s i (s.toList.length+1) false j
  pure (finish p neg x.entries,x.stop)

theorem bracket_eq (p : Policy) (s : String) (i : Nat) :
    forget (bracketAt p s i) = parseClass p s i := by
  simp only [bracketAt,parseClass,forget_bind,walk_eq]
  rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem normalized (p : Policy) (s : String) (i j : Nat) (rs : List Interval)
    (h : bracketAt p s i = .ok (rs,j)) :
    RustIntervals.Normalized rs := by
  have old := (bracket_eq p s i).symm.trans ((forget_ok ..).mpr h)
  obtain ⟨_,_,_,_,n,_⟩ :=
    RustParserClass.parsed_class_uses_the_initial_caret p s i rs j old
  exact n

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def classAt (p : Policy) (s : String) (i : Nat) : Result Parsed :=
  match h : bracketAt p s i with
  | .error f => .error f
  | .ok (rs,j) =>
    let n := normalized p s i j rs h
    .ok ⟨.charSet ⟨rs,n.wellFormed,n.separated⟩ (sourceSpan s i j),j⟩

theorem class_eq (p : Policy) (s : String) (i : Nat) :
    forget (classAt p s i) = RustParserRecursive.classNode p s i := by
  have h := bracket_eq p s i
  unfold classAt RustParserRecursive.classNode
  split <;> split <;> simp_all only [forget,Except.error.injEq,Except.ok.injEq,
    Prod.mk.injEq,reduceCtorEq]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def annotate {α : Type} (showError : Failure → Rejection) : Except Failure α → Result α
  | .ok a => .ok a
  | .error e => .error ⟨e,showError e⟩

theorem annotate_eq {α : Type} (msg : Failure → Rejection) (x : Except Failure α) :
    forget (annotate msg x) = x := by cases x <;> rfl

theorem annotate_err {α : Type} (msg : Failure → Rejection) (x : Except Failure α)
    (f : Fault) : annotate msg x = .error f ↔ x = .error f.raw ∧ f.report = msg f.raw := by
  cases x <;> cases f <;> simp [annotate,eq_comm]
  rintro rfl; rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def escapeAt (p : Policy) (s : String) (i : Nat) : Result Parsed :=
  annotate (fun e => lexical e.reason e.span ((nextChar s (i+1)).getD '\\'))
    (RustParserRecursive.escapeNode p s i)

theorem escape_eq (p : Policy) (s : String) (i : Nat) :
    forget (escapeAt p s i) = RustParserRecursive.escapeNode p s i := annotate_eq ..

theorem escape_location (p : Policy) (s : String) (i : Nat) (f : Fault)
    (h : escapeAt p s i = .error f) : locationOf f.report = place f.raw.span := by
  rw [(annotate_err ..).mp h |>.2]
  exact lexical_location ..

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def leafAt (p : Policy) (s : String) (i : Nat) (c : Char) : Result Parsed :=
  if c = '[' then classAt p s i
  else if c = '\\' then escapeAt p s i
  else annotate (fun e =>
    match e.reason with
    | .missingAtom => .invalid ⟨place e.span,"quantifier " ++ showChar c ++ " has no preceding atom",.general⟩
    | .unmatchedGroup => .invalid ⟨place e.span,"unmatched ')'",.general⟩
    | _ => lexical e.reason e.span c) (RustParserRecursive.leafNode p s i c)

theorem leaf_eq (p : Policy) (s : String) (i : Nat) (c : Char) :
    forget (leafAt p s i c) = RustParserRecursive.leafNode p s i c := by
  unfold leafAt
  split
  · subst c; exact class_eq ..
  · split
    · subst c; exact escape_eq ..
    · exact annotate_eq ..

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def groupEnd (s : String) (i : Nat) (x : Parsed) : Result Parsed :=
  if nextChar s x.next = some ')' then
    .ok ⟨x.expr.withSpan (sourceSpan s i (x.next+1)),x.next+1⟩
  else
    let old := Failure.mk .unmatchedGroup (sourceSpan s i x.next)
    let r := match nextChar s x.next with
      | none => Rejection.invalid ⟨place (sourceSpan s i s.toList.length),"unterminated group",.general⟩
      | some c => Rejection.invalid ⟨place (sourceSpan s x.next (x.next+1)),
          "expected ')', found " ++ showChar c,.general⟩
    .error ⟨old,r⟩

theorem end_eq (s : String) (i : Nat) (x : Parsed) :
    forget (groupEnd s i x) =
      if nextChar s x.next = some ')' then
        .ok ⟨x.expr.withSpan (sourceSpan s i (x.next+1)),x.next+1⟩
      else .error ⟨.unmatchedGroup,sourceSpan s i x.next⟩ := by
  unfold groupEnd; split <;> rfl

theorem end_missing (s : String) (i : Nat) (x : Parsed) (h : nextChar s x.next = none) :
    ∃ f, groupEnd s i x = .error f ∧ locationOf f.report = place (sourceSpan s i s.toList.length) ∧
      messageOf f.report = "unterminated group" := by
  simp [groupEnd,h,locationOf,messageOf]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def groupAt (s : String) (inner : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  if nextChar s (i+1) = some '?' then
    .error (decline .groupPrefix (sourceSpan s i (i+2))
      "lookaround, inline flags, and non-capturing group prefixes are not supported" .group)
  else inner (i+1) >>= groupEnd s i

theorem prefix_failure (s : String) (inner : Nat → Result Parsed) (i : Nat)
    (q : nextChar s (i+1) = some '?') :
    ∃ f, groupAt s inner i = .error f ∧ locationOf f.report = place (sourceSpan s i (i+2)) ∧
      guidance f.report = hint .group := by
  simp [groupAt,q,decline,locationOf,guidance]

theorem group_bubble (s : String) (inner : Nat → Result Parsed) (i : Nat)
    (q : nextChar s (i+1) ≠ some '?') (f : Fault) (h : inner (i+1) = .error f) :
    groupAt s inner i = .error f := by
  rw [groupAt,ite_eq_right q,h]; rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserRecursive (atom alternating fuelRefusal)
def abortAt (s : String) (i : Nat) : Fault :=
  ⟨fuelRefusal s i,.invalid ⟨place (sourceSpan s i i),"expected a regex atom",.general⟩⟩

def atomStep (p : Policy) (s : String) (inner : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  match nextChar s i with
  | none => .error (abortAt s i)
  | some '(' => groupAt s inner i
  | some c => leafAt p s i c

theorem atom_step (p : Policy) (s : String) (inner : Nat → Result Parsed) (n : Nat)
    (ih : ∀ i, forget (inner i) = alternating p s n i) (i : Nat) :
    forget (atomStep p s inner i) = RustParserRecursive.atom p s (n+1) i := by
  rw [atomStep,RustParserRecursive.atom]
  split
  · rename_i h
    rw [h]; rfl
  · rename_i h
    rw [h]
    simp only [groupAt]
    split
    · rfl
    · rw [forget_bind,ih]
      congr 1
      funext x
      rw [end_eq]
      split <;> rfl
  · rw [leaf_eq]
    split <;> grind

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserRecursive (stopsConcat atom concatenating)
def concatStep (p : Policy) (s : String) (a : Nat → Result Parsed)
    (rest : Nat → Result Sequence) (i : Nat) : Result Sequence :=
  if stopsConcat s i then .ok ⟨[],i⟩
  else do
    let x ← a i
    let (body,j) ← repeatAt p s x.expr x.next
    let tail ← rest j
    pure ⟨body::tail.expressions,tail.next⟩

theorem concat_step (p : Policy) (s : String) (a : Nat → Result Parsed)
    (rest : Nat → Result Sequence) (n : Nat)
    (ha : ∀ i, forget (a i) = RustParserRecursive.atom p s n i)
    (ht : ∀ i, forget (rest i) = concatenating p s n i) (i : Nat) :
    forget (concatStep p s a rest i) = concatenating p s (n+1) i := by
  rw [concatStep,concatenating]
  split
  · rfl
  · simp only [forget_bind,ha,repeat_eq,ht]
    rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserRecursive (alternatives concatenating concatNode)
def branchesStep (s : String) (cat tail : Nat → Result Sequence) (i : Nat) : Result Sequence :=
  if nextChar s i = some '|' then do
    let x ← cat (i+1)
    let xs ← tail x.next
    pure ⟨concatNode s (i+1) x.next x.expressions :: xs.expressions,xs.next⟩
  else .ok ⟨[],i⟩

theorem branches_step (p : Policy) (s : String) (cat tail : Nat → Result Sequence) (n : Nat)
    (hc : ∀ i, forget (cat i) = concatenating p s n i)
    (ht : ∀ i, forget (tail i) = alternatives p s n i) (i : Nat) :
    forget (branchesStep s cat tail i) = alternatives p s (n+1) i := by
  rw [branchesStep,alternatives]
  split
  · simp only [forget_bind,hc,ht]
    rfl
  · rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserRecursive (concatNode altNode alternating alternatives concatenating)
def altStep (s : String) (cat tail : Nat → Result Sequence) (i : Nat) : Result Parsed := do
  let x ← cat i
  let xs ← tail x.next
  pure ⟨altNode s i xs.next (concatNode s i x.next x.expressions) xs.expressions,xs.next⟩

theorem alt_step (p : Policy) (s : String) (cat tail : Nat → Result Sequence) (n : Nat)
    (hc : ∀ i, forget (cat i) = concatenating p s n i)
    (ht : ∀ i, forget (tail i) = alternatives p s n i) (i : Nat) :
    forget (altStep s cat tail i) = alternating p s (n+1) i := by
  rw [altStep,alternating]
  simp only [forget_bind,hc,ht]
  rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserRecursive (atom concatenating alternatives alternating)
structure Layer where
  leaf : Nat → Result Parsed
  cat : Nat → Result Sequence
  branches : Nat → Result Sequence
  alt : Nat → Result Parsed

def layer (p : Policy) (s : String) : Nat → Layer
  | 0 => ⟨fun i => .error (abortAt s i),fun i => .error (abortAt s i),
      fun i => .error (abortAt s i),fun i => .error (abortAt s i)⟩
  | n+1 =>
    let t := layer p s n
    ⟨atomStep p s t.alt,concatStep p s t.leaf t.cat,
     branchesStep s t.cat t.branches,altStep s t.cat t.branches⟩

theorem layer_eq (p : Policy) (s : String) (n : Nat) :
    (∀ i, forget ((layer p s n).leaf i) = RustParserRecursive.atom p s n i) ∧
    (∀ i, forget ((layer p s n).cat i) = concatenating p s n i) ∧
    (∀ i, forget ((layer p s n).branches i) = alternatives p s n i) ∧
    (∀ i, forget ((layer p s n).alt i) = alternating p s n i) := by
  induction n with
  | zero =>
    rw [layer]
    exact ⟨fun _ => by rw [RustParserRecursive.atom]; rfl,
      fun _ => by rw [concatenating]; rfl,fun _ => by rw [alternatives]; rfl,
      fun _ => by rw [alternating]; rfl⟩
  | succ n ih =>
    obtain ⟨a,c,b,t⟩ := ih
    rw [layer]
    exact ⟨atom_step p s _ n t,concat_step p s _ _ n a c,
      branches_step p s _ _ n c b,alt_step p s _ _ n c b⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def complete (s : String) (x : Parsed) : Result Parsed :=
  match nextChar s x.next with
  | none => .ok x
  | some c => .error (bad .unmatchedGroup (sourceSpan s x.next (x.next+1))
      ("unexpected character " ++ showChar c))

theorem complete_eq (s : String) (x : Parsed) :
    forget (complete s x) =
      if nextChar s x.next = none then .ok x
      else .error ⟨.unmatchedGroup,sourceSpan s x.next (x.next+1)⟩ := by
  rw [complete]; cases nextChar s x.next <;> rfl

theorem complete_stop (s : String) (x : Parsed) (f : Fault)
    (h : complete s x = .error f) :
    ∃ c, nextChar s x.next = some c ∧
      messageOf f.report = "unexpected character " ++ showChar c ∧
      locationOf f.report = place (sourceSpan s x.next (x.next+1)) := by
  unfold complete at h
  split at h
  · contradiction
  next c hc => cases Except.error.inj h; exact ⟨c,hc,rfl,rfl⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def whole (p : Policy) (s : String) : Result Parsed :=
  (layer p s (6*(s.toList.length+1))).alt 0 >>= complete s

theorem whole_eq (p : Policy) (s : String) :
    forget (whole p s) = RustParserRecursive.wholeRun p s := by
  rw [whole,forget_bind,(layer_eq ..).2.2.2,RustParserRecursive.wholeRun]
  congr 1
  funext x
  rw [complete_eq]
  split <;> rfl

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem stable (p : Policy) (s : String) (n : Nat) (enough : 6*s.toList.length+3 ≤ n) :
    forget ((layer p s n).alt 0 >>= complete s) = forget (whole p s) := by
  rw [whole,forget_bind,forget_bind,(layer_eq ..).2.2.2,(layer_eq ..).2.2.2,
    RustParserComplete.saturated_parser p s n enough]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserAnchors (validateAnchors)
def anchor (x : Parsed) : Result Parsed :=
  match validateAnchors x.expr with
  | none => .ok x
  | some e => .error (decline .anchorPosition e.span (anchorText e.kind))

theorem anchor_good (x : Parsed) : anchor x = .ok x ↔ RustParserAnchors.Admitted x.expr := by
  rw [← RustParserAnchors.validate_exact,anchor]
  cases validateAnchors x.expr <;> simp

theorem anchor_error (x : Parsed) (e : RustParserAnchors.AnchorError)
    (h : validateAnchors x.expr = some e) :
    ∃ f, anchor x = .error f ∧ messageOf f.report = anchorText e.kind ∧
      locationOf f.report = place e.span ∧ severity f.report = .unsupported := by
  simp [anchor,h,decline,messageOf,locationOf,severity]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def parse (p : Policy) (s : String) := whole p s >>= anchor

theorem parse_eq (p : Policy) (s : String) :
    forget (parse p s) = RustParserAnchors.checkedWhole p s := by
  rw [parse,forget_bind,whole_eq,RustParserAnchors.checkedWhole]
  congr 1
  funext x
  rw [anchor]
  cases RustParserAnchors.validateAnchors x.expr <;> rfl

theorem parse_ok (p : Policy) (s : String) (x : Parsed) :
    parse p s = .ok x ↔ RustParserAnchors.checkedWhole p s = .ok x := by
  rw [← parse_eq,forget_ok]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem parse_error (p : Policy) (s : String) (e : Failure) :
    RustParserAnchors.checkedWhole p s = .error e ↔
    ∃! f, parse p s = .error f ∧ f.raw = e := by
  rw [← parse_eq,forget_error]
  constructor
  · rintro ⟨f,a,b⟩
    exact ⟨f,⟨a,b⟩,fun g h => Except.error.inj (h.1.symm.trans a)⟩
  · exact ExistsUnique.exists

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem admitted (p : Policy) (s : String) :
    RegexSourceLanguage.TextAdmission p s.toList ↔ ∃ x, parse p s = .ok x := by
  simp only [RustParserComplete.admitted_iff_success,parse_ok]

theorem refused (p : Policy) (s : String) :
    ¬ RegexSourceLanguage.TextAdmission p s.toList ↔ ∃ f, parse p s = .error f := by
  rw [admitted]; cases parse p s <;> simp

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem sound (p : Policy) (s : String) (x : Parsed) (positive : 1 ≤ p.wordMax)
    (limit : p.maxRepeat ≤ p.wordMax) (ok : parse p s = .ok x) :
    x.next = s.toList.length ∧ RustParserSound.AllSpans s x.expr ∧
    RustNfaCompile.SourceAdmissible p.wordMax x.expr ∧
    x.expr.denote = RegexSourceLanguage.PatternLanguage p s.toList :=
  RustParserSound.parse_sound_and_admissible p s x positive limit ((parse_ok ..).mp ok)

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

inductive Format where
  | fixed (msg : String)
  | debugArg (pre name post : String) (ch : Char)
  | upper (v m : Nat)
  | lower (v m : Nat)
  | escape (c : Char)
  | range (x y : Char)

def formatted : Format → String
  | .fixed msg => msg
  | .debugArg pre _ post c =>
    if post.isEmpty then pre ++ showChar c else pre ++ showChar c ++ post
  | .upper v m => limitText m v (some v)
  | .lower v m => limitText m v none
  | .escape c => unsupportedEscape c
  | .range a b => reversed a b

def template : Format → String
  | .fixed msg => msg
  | .debugArg pre name post _ => (pre.replace "}" "}}") ++ "{" ++ name ++ ":?}" ++ post
  | .upper .. => "repetition upper bound {maximum} exceeds configured max_repeat {}"
  | .lower .. => "repetition lower bound {min} exceeds configured max_repeat {}"
  | .escape _ => "escape \\{escaped} is not supported"
  | .range .. => "reversed character range {left:?}-{right:?}"

theorem format_limit (lo hi m : Nat) :
    formatted (.upper hi m) = limitText m lo (some hi) ∧
    formatted (.lower lo m) = limitText m lo none := ⟨rfl,rfl⟩

theorem format_range (x y a b : Char) :
    formatted (.range x y) = formatted (.range a b) ↔ x = a ∧ y = b := range_unique ..

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

inductive Route where
  | syntaxError (a : Advice)
  | unsupported (t : Tip)

structure Site where
  line : Nat
  route : Route
  fmt : Format

def Site.emit (e : Site) (l : Location) : Rejection :=
  match e.route with
  | .syntaxError a => .invalid ⟨l,formatted e.fmt,a⟩
  | .unsupported t => .declined ⟨formatted e.fmt,l,t⟩

def Route.kind : Route → RegexSourceLanguage.ErrorCategory
  | .syntaxError _ => .syntax
  | .unsupported _ => .unsupported

def Route.tip : Route → String
  | .syntaxError a => help a
  | .unsupported t => hint t

theorem site_fields (e : Site) (l : Location) :
    severity (e.emit l) = e.route.kind ∧ locationOf (e.emit l) = l ∧
    messageOf (e.emit l) = formatted e.fmt ∧ guidance (e.emit l) = e.route.tip := by
  rcases e with ⟨n,r,b⟩; cases r <;> exact ⟨rfl,rfl,rfl,rfl⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

inductive Event where
  | at68 (c : Char)
  | at172 (c : Char)
  | at181 (c : Char)
  | at201
  | at215 (c : Char)
  | at221
  | at229
  | at235 (c : Char)
  | at243
  | at249 (v m : Nat)
  | at258 (v m : Nat)
  | at283
  | at296
  | at306
  | at319
  | at325 (c : Char)
  | at343 (c : Char)
  | at347
  | at362
  | at387
  | at402
  | at408
  | at416 (c : Char)
  | at431 (c : Char)
  | at452
  | at480
  | at487 (x y : Char)
  | at505
  | at555
  | at561
  | at578

def site : Event → Site
  | .at68 c => ⟨68,.syntaxError .general,.debugArg "unexpected character " "ch" "" c⟩
  | .at172 c => ⟨172,.unsupported .suffix,.debugArg "lazy or possessive quantifier suffix " "suffix" " is not supported" c⟩
  | .at181 c => ⟨181,.syntaxError .general,.debugArg "multiple quantifiers are not allowed; found " "repeated" "" c⟩
  | .at201 => ⟨201,.syntaxError .lower,.fixed "expected a decimal lower bound after '{'"⟩
  | .at215 c => ⟨215,.syntaxError .general,.debugArg "expected ',' or '}', found " "ch" "" c⟩
  | .at221 => ⟨221,.syntaxError .general,.fixed "unterminated repetition"⟩
  | .at229 => ⟨229,.syntaxError .general,.fixed "unterminated repetition"⟩
  | .at235 c => ⟨235,.syntaxError .general,.debugArg "expected '}', found " "end_ch" "" c⟩
  | .at243 => ⟨243,.syntaxError .general,.fixed "repetition upper bound is smaller than lower bound"⟩
  | .at249 v m => ⟨249,.unsupported .general,.upper v m⟩
  | .at258 v m => ⟨258,.unsupported .general,.lower v m⟩
  | .at283 => ⟨283,.syntaxError .overflow,.fixed "repetition bound overflows the representable range"⟩
  | .at296 => ⟨296,.syntaxError .general,.fixed "expected a regex atom"⟩
  | .at306 => ⟨306,.unsupported .group,.fixed "lookaround, inline flags, and non-capturing group prefixes are not supported"⟩
  | .at319 => ⟨319,.syntaxError .general,.fixed "unterminated group"⟩
  | .at325 c => ⟨325,.syntaxError .general,.debugArg "expected ')', found " "close" "" c⟩
  | .at343 c => ⟨343,.syntaxError .general,.debugArg "quantifier " "ch" " has no preceding atom" c⟩
  | .at347 => ⟨347,.syntaxError .general,.fixed "unmatched ')'"⟩
  | .at362 => ⟨362,.syntaxError .general,.fixed "trailing backslash"⟩
  | .at387 => ⟨387,.unsupported .general,.fixed "backreferences are not regular and are not supported"⟩
  | .at402 => ⟨402,.unsupported .general,.fixed "word-boundary assertions are not supported"⟩
  | .at408 => ⟨408,.unsupported .general,.fixed "this zero-width assertion is not supported"⟩
  | .at416 c => ⟨416,.unsupported .escape,.escape c⟩
  | .at431 c => ⟨431,.unsupported .unicode,.debugArg "non-ASCII literal " "ch" " is outside the configured ASCII alphabet" c⟩
  | .at452 => ⟨452,.syntaxError .general,.fixed "unterminated character class"⟩
  | .at480 => ⟨480,.unsupported .general,.fixed "character-class ranges require literal endpoints"⟩
  | .at487 x y => ⟨487,.syntaxError .general,.range x y⟩
  | .at505 => ⟨505,.syntaxError .general,.fixed "unterminated character class"⟩
  | .at555 => ⟨555,.unsupported .general,.fixed "'^' is only supported at the beginning of the whole regex"⟩
  | .at561 => ⟨561,.unsupported .general,.fixed "'$' is only supported at the end of the whole regex"⟩
  | .at578 => ⟨578,.unsupported .general,.fixed "anchors are only supported at the outer full-expression boundary"⟩

def catalog : List Event :=
  [.at68 'x',
   .at172 'x',
   .at181 'x',
   .at201,
   .at215 'x',
   .at221,
   .at229,
   .at235 'x',
   .at243,
   .at249 0 0,
   .at258 0 0,
   .at283,
   .at296,
   .at306,
   .at319,
   .at325 'x',
   .at343 'x',
   .at347,
   .at362,
   .at387,
   .at402,
   .at408,
   .at416 'x',
   .at431 'x',
   .at452,
   .at480,
   .at487 'a' 'b',
   .at505,
   .at555,
   .at561,
   .at578]

def Site.key (t : Site) :=
  (t.line,t.route.kind,template t.fmt,t.route.tip)

theorem catalog_complete (a : Event) :
    (site a).key ∈ catalog.map (fun e => (site e).key) := by
  cases a
  · exact List.mem_map.mpr ⟨.at68 'x',by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at172 'x',by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at181 'x',by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at201,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at215 'x',by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at221,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at229,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at235 'x',by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at243,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at249 0 0,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at258 0 0,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at283,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at296,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at306,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at319,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at325 'x',by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at343 'x',by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at347,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at362,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at387,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at402,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at408,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at416 'x',by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at431 'x',by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at452,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at480,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at487 'a' 'b',by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at505,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at555,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at561,by simp [catalog],rfl⟩
  · exact List.mem_map.mpr ⟨.at578,by simp [catalog],rfl⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def Origin (r : Rejection) : Prop := ∃ a, (site a).emit (locationOf r) = r

theorem origin_iff (r : Rejection) :
    Origin r ↔ ∃ a, (site a).route.kind = severity r ∧
      formatted (site a).fmt = messageOf r ∧ (site a).route.tip = guidance r := by
  apply exists_congr
  intro a
  have ⟨k,l,m,g⟩ := site_fields (site a) (locationOf r)
  rw [rejection_fields,k,l,m,g]
  simp

theorem origin_catalog (r : Rejection) (h : Origin r) :
    ∃ n t, (n,severity r,t,guidance r) ∈ catalog.map (fun e => (site e).key) := by
  obtain ⟨a,k,_,g⟩ := (origin_iff ..).mp h
  rw [← k,← g]
  exact ⟨_,_,catalog_complete a⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def Sourced {α : Type} (x : Result α) := ∀ f, x = .error f → Origin f.report

theorem sourced_ok {α : Type} (v : α) : Sourced (.ok v) := by
  intro f h; contradiction

theorem sourced_err {α : Type} (f : Fault) (h : Origin f.report) : Sourced (α := α) (.error f) := by
  rintro g eq; cases Except.error.inj eq; exact h

theorem sourced_bind {α β : Type} {x : Result α} {k : α → Result β}
    (h : Sourced x) (u : ∀ a, Sourced (k a)) : Sourced (x >>= k) := by
  cases x with
  | error f => exact sourced_err f (h f rfl)
  | ok a => exact u a

theorem sourced_map {α β : Type} (k : α → β) {x : Result α} (h : Sourced x) :
    Sourced (x.map k) := by
  cases x with
  | error f => exact sourced_err f (h f rfl)
  | ok a => exact sourced_ok _

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem number_source (p : Policy) (s : String) (i : Nat) : Sourced (number p s i) := by
  unfold number; split
  · exact sourced_err _ ⟨.at283,rfl⟩
  · exact sourced_ok _

theorem bounds_source (p : Policy) (l : Span) (j lo : Nat) (hi : Option Nat) :
    Sourced (bounds p l j lo hi) := by
  cases hi with
  | none =>
    simp only [bounds]
    split
    · exact sourced_err _ ⟨.at258 lo p.maxRepeat,rfl⟩
    · exact sourced_ok _
  | some n =>
    simp only [bounds]
    split
    · exact sourced_err _ ⟨.at243,rfl⟩
    · split
      · exact sourced_err _ ⟨.at249 n p.maxRepeat,rfl⟩
      · exact sourced_ok _

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem delim_source (s : String) (i j : Nat) (comma : Bool) :
    Origin (delim s i j comma).report := by
  unfold delim
  cases nextChar s j with
  | none =>
    cases comma
    · exact ⟨.at221,rfl⟩
    · exact ⟨.at229,rfl⟩
  | some c =>
    cases comma
    · exact ⟨.at215 c,rfl⟩
    · exact ⟨.at235 c,rfl⟩

theorem close_source (p : Policy) (s : String) (i j lo : Nat) (hi : Option Nat) :
    Sourced (close p s i j lo hi) := by
  unfold close; split
  · exact bounds_source _ _ _ _ _
  · exact sourced_err _ (delim_source ..)

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem braces_source (p : Policy) (s : String) (i : Nat) : Sourced (braces p s i) := by
  unfold braces
  apply sourced_bind (number_source _ _ _)
  rintro ⟨a,j⟩
  cases a with
  | none => exact sourced_err _ ⟨.at201,rfl⟩
  | some lo =>
    dsimp only
    split
    · exact close_source _ _ _ _ _ _
    · apply sourced_bind (number_source _ _ _)
      rintro ⟨u,k⟩
      exact close_source _ _ _ _ _ _
    · exact sourced_err _ (delim_source ..)

theorem quant_source (p : Policy) (s : String) (i : Nat) : Sourced (quant p s i) := by
  unfold quant; split <;> first | exact sourced_ok _ | exact sourced_map _ (braces_source _ _ _)

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem suffix_source (s : String) (i : Nat) (f : Fault)
    (h : suffixAt s i = some f) : Origin f.report := by
  unfold suffixAt at h
  split at h
  · cases Option.some.inj h; exact ⟨.at172 '?',rfl⟩
  · cases Option.some.inj h; exact ⟨.at172 '+',rfl⟩
  · cases Option.some.inj h; exact ⟨.at181 '*',rfl⟩
  · cases Option.some.inj h; exact ⟨.at181 '{',rfl⟩
  · contradiction

theorem repeat_source (p : Policy) (s : String) (x : Expr) (i : Nat) :
    Sourced (repeatAt p s x i) := by
  unfold repeatAt
  apply sourced_bind (quant_source _ _ _)
  intro b
  cases b with
  | none => exact sourced_ok _
  | some v =>
    dsimp only
    cases h : suffixAt s v.next with
    | none => exact sourced_ok _
    | some f => exact sourced_err f (suffix_source _ _ _ h)

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem lexical_source (d : Diagnostic) (l : Span) (c : Char) : Origin (lexical d l c) := by
  cases d <;> first
    | exact ⟨.at416 c,rfl⟩
    | exact ⟨.at387,rfl⟩
    | exact ⟨.at431 c,rfl⟩
    | exact ⟨.at452,rfl⟩
    | exact ⟨.at362,rfl⟩
    | (simp only [lexical]; split; exact ⟨.at402,rfl⟩; exact ⟨.at408,rfl⟩)

theorem inspect_source (p : Policy) (first : Bool) (a : ClassToken) (l : Span) (h : Hit)
    (got : inspectToken p first a l = .error h) : Origin h.output := by
  unfold inspectToken at got
  split at got
  · contradiction
  · cases Except.error.inj got; exact lexical_source ..

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RegexSourceLanguage (Escape)
theorem combine_source (s : String) (i j k : Nat) (a b : Escape) (h : Hit)
    (got : combine s i j k a b = .error h) : Origin h.output := by
  unfold combine at got
  split at got
  next x y =>
    split at got
    · contradiction
    · cases Except.error.inj got; exact ⟨.at487 x y,rfl⟩
  next => cases Except.error.inj got; exact ⟨.at480,rfl⟩

theorem range_source (p : Policy) (s : String) (first : Bool) (i j k : Nat)
    (a b : ClassToken) (h : Hit) (got : rangeAt p s first i j k a b = .error h) :
    Origin h.output := by
  unfold rangeAt at got
  cases e : inspectToken p first a (sourceSpan s i j) with
  | error f =>
    rw [e] at got
    cases Except.error.inj got
    exact inspect_source _ _ _ _ _ e
  | ok x =>
    rw [e] at got
    cases t : inspectToken p false b (sourceSpan s (j+1) k) with
    | error f =>
      simp only [bind,Except.bind,t,Except.error.injEq] at got
      subst h
      exact inspect_source _ _ _ _ _ t
    | ok y =>
      simp only [bind,Except.bind,t] at got
      exact combine_source _ _ _ _ _ _ _ got

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem item_source (p : Policy) (s : String) (first : Bool) (i k : Nat)
    (a : ClassItem) (h : Hit) (got : itemAt p s first i k a = .error h) : Origin h.output := by
  cases a with
  | range a b => exact range_source p s first i (i+a.spelling.length) k a b h got
  | unit a =>
    rw [itemAt] at got
    cases e : inspectToken p first a (sourceSpan s i k) with
    | error f =>
      rw [e] at got
      cases Except.error.inj got
      exact inspect_source _ _ _ _ _ e
    | ok x =>
      rw [e] at got
      cases x <;> contradiction

theorem incomplete_source (p : Policy) (s : String) (first : Bool) (i : Nat) :
    Origin (incomplete p s first i).report := by
  unfold incomplete
  split
  · exact ⟨.at362,rfl⟩
  · split
    next h he => exact inspect_source _ _ _ _ _ he
    next => exact ⟨.at362,rfl⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustParserClass (readItem)
theorem walk_source (p : Policy) (s : String) (start fuel : Nat) (seen : Bool) (i : Nat) :
    Sourced (walkAt p s start fuel seen i) := by
  induction fuel generalizing seen i with
  | zero => rw [walkAt]; exact sourced_err _ ⟨.at452,rfl⟩
  | succ n ih =>
    rw [walkAt]
    split
    · exact sourced_err _ ⟨.at452,rfl⟩
    · split
      · exact sourced_ok _
      · split
        · exact sourced_err _ (incomplete_source ..)
        · split
          next h he => exact sourced_err _ (item_source _ _ _ _ _ _ _ he)
          next => exact sourced_map _ (ih true _)

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem bracket_source (p : Policy) (s : String) (i : Nat) :
    Sourced (bracketAt p s i) := by
  unfold bracketAt
  apply sourced_bind (walk_source _ _ _ _ _ _)
  intro t; exact sourced_ok _

theorem class_source (p : Policy) (s : String) (i : Nat) : Sourced (classAt p s i) := by
  unfold classAt
  split
  next f h => exact sourced_err f (bracket_source _ _ _ f h)
  next => exact sourced_ok _

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem annotate_source {α : Type} (msg : Failure → Rejection) (x : Except Failure α)
    (h : ∀ e, Origin (msg e)) : Sourced (annotate msg x) := by
  intro f got
  rw [((annotate_err ..).mp got).2]
  exact h _

theorem leaf_source (p : Policy) (s : String) (i : Nat) (c : Char) :
    Sourced (leafAt p s i c) := by
  unfold leafAt
  split
  · exact class_source _ _ _
  · split
    · exact annotate_source _ _ (fun _ => lexical_source ..)
    · apply annotate_source
      intro e
      split
      · exact ⟨.at343 c,rfl⟩
      · exact ⟨.at347,rfl⟩
      · exact lexical_source ..

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem group_source (s : String) (inner : Nat → Result Parsed) (i : Nat)
    (h : ∀ j, Sourced (inner j)) : Sourced (groupAt s inner i) := by
  unfold groupAt; split
  · exact sourced_err _ ⟨.at306,rfl⟩
  · apply sourced_bind (h _)
    intro x
    unfold groupEnd; split
    · exact sourced_ok _
    · cases nextChar s x.next with
      | none => exact sourced_err _ ⟨.at319,rfl⟩
      | some c => exact sourced_err _ ⟨.at325 c,rfl⟩

theorem atom_source (p : Policy) (s : String) (inner : Nat → Result Parsed) (i : Nat)
    (h : ∀ j, Sourced (inner j)) : Sourced (atomStep p s inner i) := by
  unfold atomStep; split
  · exact sourced_err _ ⟨.at296,rfl⟩
  · exact group_source _ _ _ h
  · exact leaf_source _ _ _ _

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem concat_source (p : Policy) (s : String) (a : Nat → Result Parsed)
    (t : Nat → Result Sequence) (ha : ∀ i, Sourced (a i)) (ht : ∀ i, Sourced (t i)) (i : Nat) :
    Sourced (concatStep p s a t i) := by
  unfold concatStep; split
  · exact sourced_ok _
  · apply sourced_bind (ha _)
    intro x
    apply sourced_bind (repeat_source _ _ _ _)
    rintro ⟨b,j⟩
    apply sourced_bind (ht _)
    intro xs; exact sourced_ok _

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem branch_source (s : String) (a b : Nat → Result Sequence)
    (ha : ∀ i, Sourced (a i)) (hb : ∀ i, Sourced (b i)) (i : Nat) :
    Sourced (branchesStep s a b i) := by
  unfold branchesStep; split
  · exact sourced_bind (ha _) (fun x => sourced_bind (hb x.next) (fun _ => sourced_ok _))
  · exact sourced_ok _

theorem alt_source (s : String) (a b : Nat → Result Sequence)
    (ha : ∀ i, Sourced (a i)) (hb : ∀ i, Sourced (b i)) (i : Nat) :
    Sourced (altStep s a b i) := by
  unfold altStep
  exact sourced_bind (ha _) (fun x => sourced_bind (hb x.next) (fun _ => sourced_ok _))

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem layer_source (p : Policy) (s : String) (n : Nat) :
    (∀ i, Sourced ((layer p s n).leaf i)) ∧ (∀ i, Sourced ((layer p s n).cat i)) ∧
    (∀ i, Sourced ((layer p s n).branches i)) ∧ (∀ i, Sourced ((layer p s n).alt i)) := by
  induction n with
  | zero =>
    rw [layer]
    refine ⟨?_,?_,?_,?_⟩ <;> intro i <;> exact sourced_err (abortAt s i) ⟨.at296,rfl⟩
  | succ n ih =>
    rw [layer]
    obtain ⟨a,c,b,t⟩ := ih
    exact ⟨fun i => atom_source p s _ i t,concat_source p s _ _ a c,
      branch_source s _ _ c b,alt_source s _ _ c b⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem complete_source (s : String) (x : Parsed) : Sourced (complete s x) := by
  unfold complete; split
  · exact sourced_ok _
  next c _ => exact sourced_err _ ⟨.at68 c,rfl⟩

theorem anchor_source (x : Parsed) : Sourced (anchor x) := by
  unfold anchor; split
  · exact sourced_ok _
  next e _ =>
    rcases e with ⟨k,l⟩
    cases k
    · exact sourced_err _ ⟨.at555,rfl⟩
    · exact sourced_err _ ⟨.at561,rfl⟩
    · exact sourced_err _ ⟨.at578,rfl⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem parse_source (p : Policy) (s : String) : Sourced (parse p s) :=
  sourced_bind (sourced_bind ((layer_source p s _).2.2.2 0) (complete_source s)) anchor_source

theorem coverage (p : Policy) (s : String) (f : Fault) (h : parse p s = .error f) :
    ∃ a, (site a).key ∈ catalog.map (fun e => (site e).key) ∧
      (site a).emit (locationOf f.report) = f.report ∧
      (site a).route.kind = severity f.report ∧ formatted (site a).fmt = messageOf f.report ∧
      (site a).route.tip = guidance f.report := by
  obtain ⟨a,e⟩ := parse_source p s f h
  obtain ⟨k,_,m,t⟩ := site_fields (site a) (locationOf f.report)
  rw [e] at k m t
  exact ⟨a,catalog_complete a,e,k.symm,m.symm,t.symm⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
def prepareAt (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) : Option Outcome :=
  match parse q.policy q.pattern with
  | .error f => some (rejectedBy q m f.report)
  | .ok x => do
    let g ← RustNfaCompile.fromExpr rs x.expr
    let c := context q rs dbg ns g
    let o ← engine c
    return .result (.normal (materialize q.policy c m o))

def execute (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) :=
  (prepareAt engine rs dbg ns q m).bind (MatchCLI.run ci)

theorem preserve (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (x : Parsed)
    (ok : parse q.policy q.pattern = .ok x) :
    execute engine rs dbg ns q m ci = evaluate engine rs dbg ns q m ci := by
  rw [execute,evaluate,prepareAt,prepare,ok,(success_iff ..).mpr ((parse_ok ..).mp ok)]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
theorem rejected_run (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (f : Fault)
    (h : parse q.policy q.pattern = .error f) :
    execute engine rs dbg ns q m ci = MatchCLI.run ci (rejectedBy q m f.report) := by
  rw [execute,prepareAt,h]; rfl

theorem ignored_subject (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (f : Fault)
    (h : parse q.policy q.pattern = .error f) (s : String) (b v : Nat) :
    execute engine rs dbg ns {q with subject := s} {m with buildMs := b,validationMs := v} ci =
    execute engine rs dbg ns q m ci := by
  rw [rejected_run _ _ _ _ {q with subject := s} _ _ f h,rejected_run _ _ _ _ q _ _ f h,
    independent_input]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
theorem execute_iff (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (x : Process) :
    execute engine rs dbg ns q m ci = some x ↔
      ∃ o, prepareAt engine rs dbg ns q m = some o ∧ FitsTime o ∧ Accurate ci o x := by
  simp only [execute,Option.bind_eq_some_iff,accuracy]

theorem strict (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (x : Process)
    (h : execute engine rs dbg ns q m ci = some x) :
    inspectProcess ci x = prepareAt engine rs dbg ns q m := by
  obtain ⟨o,b,_,r⟩ := (execute_iff ..).mp h
  exact r.1.trans b.symm

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
theorem recover (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (x : Process)
    (h : execute engine rs dbg ns q m ci = some x) (r : Rejection) :
    readFailure ci x = some r ↔ ∃ f, parse q.policy q.pattern = .error f ∧ f.report = r := by
  obtain ⟨o,b,_,a⟩ := (execute_iff ..).mp h
  rw [readFailure,a.1,Option.bind_some]
  unfold prepareAt at b
  cases t : parse q.policy q.pattern with
  | error f =>
    rw [t] at b
    cases b
    rw [invert_rejection]
    simp
  | ok y =>
    rw [t] at b
    obtain ⟨g,_,step⟩ := Option.bind_eq_some_iff.mp b
    obtain ⟨u,_,z⟩ := Option.bind_eq_some_iff.mp step
    cases z
    simp [rejectionOf]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
theorem decision (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (x : Process)
    (h : execute engine rs dbg ns q m ci = some x) :
    readFailure ci x = none ↔ RegexSourceLanguage.TextAdmission q.policy q.pattern.toList := by
  rw [admitted]
  cases e : parse q.policy q.pattern with
  | error f =>
    have t := (recover _ _ _ _ _ _ _ _ h f.report).mpr ⟨f,e,rfl⟩
    simp [t]
  | ok y =>
    cases t : readFailure ci x with
    | none => simp
    | some r =>
      obtain ⟨f,k,_⟩ := (recover _ _ _ _ _ _ _ _ h r).mp t
      rw [e] at k; contradiction

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
theorem process_origin (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (x : Process)
    (h : execute engine rs dbg ns q m ci = some x) (r : Rejection)
    (found : readFailure ci x = some r) :
    ∃ ev, (site ev).key ∈ catalog.map (fun e => (site e).key) ∧
      (site ev).emit (locationOf r) = r ∧ (site ev).route.kind = severity r ∧
      formatted (site ev).fmt = messageOf r ∧ (site ev).route.tip = guidance r := by
  obtain ⟨f,a,rfl⟩ := (recover _ _ _ _ _ _ _ _ h r).mp found
  exact coverage _ _ _ a

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
def Observed (q : Request) (ci : CI) (x : Process) :=
  ∃ engine rs dbg ns m, execute engine rs dbg ns q m ci = some x

theorem invariant_failure (q : Request) (a b : CI) (x y : Process)
    (hx : Observed q a x) (hy : Observed q b y) : readFailure a x = readFailure b y := by
  obtain ⟨_,_,_,_,_,u⟩ := hx
  obtain ⟨_,_,_,_,_,v⟩ := hy
  have eq (r : Rejection) : readFailure a x = some r ↔ readFailure b y = some r :=
    (recover _ _ _ _ _ _ _ _ u r).trans (recover _ _ _ _ _ _ _ _ v r).symm
  cases e : readFailure a x with
  | some r => exact ((eq r).mp e).symm
  | none =>
    cases w : readFailure b y with
    | none => rfl
    | some r => have := (eq r).mpr w; rw [e] at this; contradiction

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
theorem invalid_process (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (f : Fault)
    (h : parse q.policy q.pattern = .error f) (e : SyntaxError)
    (badSyntax : f.report = .invalid e) :
    execute engine rs dbg ns q m ci = some ⟨2,ByteArray.empty,syntaxBytes e⟩ ∧
    readFailure ci (syntaxProcess e) = some f.report := by
  rw [rejected_run _ _ _ _ _ _ _ _ h,badSyntax]
  exact ⟨(success ci (.invalid e) (allowed_syntax e)).1,read_failure ci q m (.invalid e)⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
theorem unsupported_process (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (f : Fault)
    (h : parse q.policy q.pattern = .error f) (e : Issue) (category : f.report = .declined e)
    (fits : m.parsingMs + m.renderingMs < 2^128) :
    let doc := earlyDoc q m e
    let x := response ci (.declined doc)
    execute engine rs dbg ns q m ci = some x ∧ decodeIssue x.out = some doc ∧
    x.err = ByteArray.empty ∧ (x.code ≠ 0 ↔ ci.rule = .unknown ∨ ci.rule = .nonYes) ∧
    Ranges doc 0 := by
  rw [rejected_run _ _ _ _ _ _ _ _ h,category]
  exact ⟨(success ci (rejectedBy q m (.declined e)) fits).1,
    (issue_iff ..).mpr rfl,rfl,unsupported_fails ..,issue_ranges ..⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
theorem no_early_output (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (f : Fault)
    (h : parse q.policy q.pattern = .error f) :
    execute engine rs dbg ns q m ci = none ↔ severity f.report = .unsupported ∧
      2^128 ≤ m.parsingMs + m.renderingMs := by
  rw [rejected_run _ _ _ _ _ _ _ _ h,over_limit,← Nat.not_lt]
  change ¬ FitsTime (rejectedBy q m f.report) ↔ _
  rw [rejection_fits]
  simp only [Classical.not_imp,Nat.not_lt]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
theorem early_exact (engine : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (f : Fault)
    (h : parse q.policy q.pattern = .error f) (ok : FitsTime (rejectedBy q m f.report)) :
    let o := rejectedBy q m f.report
    let x := deliver ci o
    execute engine rs dbg ns q m ci = some x ∧ Accurate ci o x ∧
      readFailure ci x = some f.report ∧ Origin f.report := by
  rw [rejected_run _ _ _ _ _ _ _ _ h]
  exact ⟨(MatchCLI.success ci _ ok).1,accurate ..,read_failure ..,parse_source _ _ f h⟩

theorem observable (q : Request) (ci : CI) (r : Rejection) :
    (∃ x, Observed q ci x ∧ readFailure ci x = some r) ↔
      ∃ f, parse q.policy q.pattern = .error f ∧ f.report = r := by
  constructor
  · rintro ⟨x,⟨_,_,_,_,_,h⟩,b⟩
    exact (recover _ _ _ _ _ _ _ _ h r).mp b
  · rintro ⟨f,h,rfl⟩
    let m : Measured := ⟨0,0,0,0⟩
    have ok : FitsTime (rejectedBy q m f.report) :=
      (rejection_fits ..).mpr (by intro _; decide)
    have w := early_exact tableEngine ⟨0,0,0⟩ false (fun _ => 0) q m ci f h ok
    exact ⟨_,⟨_,_,_,_,_,w.1⟩,w.2.2.1⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources)
theorem previous_run (eng : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (f : Fault)
    (h : parse q.policy q.pattern = .error f) :
    evaluate eng rs dbg ns q m ci =
      MatchCLI.run ci (rejectedBy q m (diagnose q.policy q.pattern f.raw)) := by
  have failure := (parse_eq q.policy q.pattern).symm.trans (congrArg forget h)
  have old := (failure_iff q.policy q.pattern (diagnose q.policy q.pattern f.raw)).mpr
    ⟨f.raw,failure,rfl⟩
  rw [evaluate,bypass _ _ _ _ _ _ _ old]; rfl

theorem compare_process (eng : Engine) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (ci : CI) (f : Fault)
    (h : parse q.policy q.pattern = .error f) (fits : m.parsingMs + m.renderingMs < 2^128) :
    execute eng rs dbg ns q m ci = evaluate eng rs dbg ns q m ci ↔
      f.report = diagnose q.policy q.pattern f.raw := by
  have form (r : Rejection) := (MatchCLI.success ci _
    ((rejection_fits q m r).mpr (fun _ => fits))).1
  rw [previous_run _ _ _ _ _ _ _ _ h,rejected_run _ _ _ _ _ _ _ _ h,form,form,Option.some.injEq]
  constructor
  · intro eq
    exact Option.some.inj ((read_failure ci q m _).symm.trans
      ((congrArg (readFailure ci) eq).trans (read_failure ci q m _)))
  · intro eq; rw [eq]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open RustNfaArena (Resources Nfa)
theorem normal_bytes (text : String) (rs : Resources) (dbg : Bool) (ns : Nat → Nat)
    (q : Request) (m : Measured) (x : Parsed) (g : Nfa) (o : MirLocals.Raw)
    (parsed : parse q.policy q.pattern = .ok x)
    (built : RustNfaCompile.fromExpr rs x.expr = some g)
    (ret : Outer.interpret text (context q rs dbg ns g) = some o)
    (ci : CI) :
    (execute (Outer.interpret text) rs dbg ns q m ci).map Process.out =
      runJSON text q.policy (context q rs dbg ns g) m := by
  rw [preserve _ _ _ _ _ _ _ _ parsed]
  exact normal_stdout _ _ _ _ _ _ x g o ((parse_ok ..).mp parsed) built ret ci

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

theorem execute_listing (text : String) (image : text = MirBlocks.listing) :
    execute (Outer.interpret text) = execute tableEngine := by
  rw [listing_engine text image]

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

abbrev Key := Nat × RegexSourceLanguage.ErrorCategory × String × String
def keys : List Key := catalog.map (fun e => (site e).key)

theorem inventory : keys.length = 31 ∧ (keys.map Prod.fst).Nodup := by
  decide +kernel

theorem observed_site (q : Request) (ci : CI) (x : Process)
    (hx : Observed q ci x) (r : Rejection) (found : readFailure ci x = some r) :
    ∃ a, (site a).key ∈ keys ∧ (site a).emit (locationOf r) = r := by
  obtain ⟨_,_,_,_,_,h⟩ := hx
  obtain ⟨a,mem,eq,_⟩ := process_origin _ _ _ _ _ _ _ _ h r found
  exact ⟨a,mem,eq⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

def BoundOutput (rows : List Key) (q : Request) (ci : CI) (x : Process) :=
  (readFailure ci x = none ↔ RegexSourceLanguage.TextAdmission q.policy q.pattern.toList) ∧
  (∀ r, readFailure ci x = some r ↔ ∃ f, parse q.policy q.pattern = .error f ∧ f.report = r) ∧
  (∀ r, readFailure ci x = some r →
    ∃ a, (site a).key ∈ rows ∧ (site a).emit (locationOf r) = r)

theorem bind_output (rows : List Key) (pin : rows = keys) (q : Request) (ci : CI)
    (x : Process) (h : Observed q ci x) : BoundOutput rows q ci x := by
  subst rows
  have t := observed_site q ci x h
  obtain ⟨_,_,_,_,_,u⟩ := h
  exact ⟨decision _ _ _ _ _ _ _ _ u,recover _ _ _ _ _ _ _ _ u,t⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open AnalysisFiles (Input pinned)
open RustNfaArena (Resources)
def Refusal (src : Input) (dbg : Bool) (rs : Resources) (ns : Nat → Nat)
    (q : Request) (f : Fault) : Prop :=
  Rejected src dbg rs ns q f.raw ∧ Origin f.report ∧
  ¬ RegexSourceLanguage.TextAdmission q.policy q.pattern.toList ∧
  ∀ engine m ci,
    let o := rejectedBy q m f.report
    let x := deliver ci o
    (execute engine rs dbg ns q m ci = none ↔
      severity f.report = .unsupported ∧ 2^128 ≤ m.parsingMs + m.renderingMs) ∧
    (FitsTime o → execute engine rs dbg ns q m ci = some x ∧ Accurate ci o x ∧
      readFailure ci x = some f.report ∧ Origin f.report)

theorem refusal (src : Input) (ok : src = pinned) (dbg : Bool) (rs : Resources)
    (ns : Nat → Nat) (q : Request) (f : Fault) (h : parse q.policy q.pattern = .error f) :
    Refusal src dbg rs ns q f := by
  have u : RustParserAnchors.checkedWhole q.policy q.pattern = .error f.raw :=
    (parse_eq ..).symm.trans (congrArg forget h)
  exact ⟨rejected_source src ok dbg rs ns q f.raw u,parse_source _ _ f h,
    (refused ..).mpr ⟨f,h⟩,fun eng m ci =>
      ⟨no_early_output eng rs dbg ns q m ci f h,early_exact eng rs dbg ns q m ci f h⟩⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open AnalysisFiles (extract pinned)
open RustNfaArena (Resources)
def Acceptance (cs ns a t text : String) (dbg : Bool) (rs : Resources) (q : Request)
    (clock : Nat → Nat) (y : Parsed) : Prop :=
  Accepted cs ns a t text dbg q.policy rs q.pattern q.subject q.cap q.deadline clock y ∧
  y.expr.denote = RegexSourceLanguage.PatternLanguage q.policy q.pattern.toList ∧
  RustParserSound.AllSpans q.pattern y.expr ∧
  ∀ eng m ci, execute eng rs dbg clock q m ci = evaluate eng rs dbg clock q m ci

theorem acceptance (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing) (dbg : Bool) (rs : Resources) (q : Request)
    (clock : Nat → Nat) (room : Admissible rs q) (y : Parsed)
    (h : parse q.policy q.pattern = .ok y) :
    Acceptance cs ns a t text dbg rs q clock y := by
  have old := (parse_ok ..).mp h
  rw [Admissible,old] at room
  obtain ⟨word,pos,rep,build,fit⟩ := room
  have ⟨_,spans,_,meaning⟩ := sound _ _ _ pos rep h
  exact ⟨successful cs ns a t text ok image dbg q.policy rs q.pattern q.subject
    q.cap q.deadline clock y word pos rep old build fit,meaning,spans,
    fun eng m ci => preserve eng rs dbg clock q m ci y h⟩

end RegexRel.ParserSites

namespace RegexRel.ParserSites

open MatchJSON MatchCLI

open RegexSourceLanguage (Policy Diagnostic ClassToken ClassItem)
open RustParserStream (peek sourceSpan currentOffset byteWidth)
open RustAstAdapter (Span Expr)
open RustParserLeaves (Failure)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)

open AnalysisFiles (extract pinned)
open RustNfaArena (Resources)
theorem contract (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing) (rows : List Key) (catalogPin : rows = keys)
    (dbg : Bool) (rs : Resources) (q : Request) (clock : Nat → Nat) (room : Admissible rs q) :
    execute (Outer.interpret text) = execute tableEngine ∧
    (∀ m ci x, execute tableEngine rs dbg clock q m ci = some x →
       BoundOutput rows q ci x) ∧
    (match parse q.policy q.pattern with
    | .error f => Refusal (extract cs ns a t) dbg rs clock q f
    | .ok y => Acceptance cs ns a t text dbg rs q clock y) := by
  refine ⟨execute_listing text image,?_,?_⟩
  · intro m ci x h
    exact bind_output rows catalogPin q ci x ⟨tableEngine,rs,dbg,clock,m,h⟩
  · cases got : parse q.policy q.pattern with
    | error f => exact refusal _ ok dbg rs clock q f got
    | ok y => exact acceptance cs ns a t text ok image dbg rs q clock room y got

end RegexRel.ParserSites
