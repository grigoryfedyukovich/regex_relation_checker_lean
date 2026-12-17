module

import all Batteries.Data.Except
public import RegexRel.RustParserNumber
public import RegexRel.RustParserLeaves

@[expose] public section

namespace RegexRel.RustParserRepeat

open RegexSourceLanguage (Policy Diagnostic)
open RustAstAdapter (Expr Span)
open RustParserLeaves (Failure)
open RustParserStream (peek sourceSpan currentOffset)

structure Bounds where
  lo : Nat
  hi : Option Nat
  next : Nat
  explicit : Bool
  deriving DecidableEq

def localNumber (policy : Policy) (input : String) (cursor : Nat) : Except Failure (Option Nat × Nat) :=
  (RustParserNumber.parseNumber input policy.wordMax cursor).mapError
    (fun error => ⟨.countOverflow, error.span⟩)

def oneCharSpan (input : String) (cursor : Nat) : Span :=
  sourceSpan input cursor (cursor + 1)

def closeBraces (policy : Policy) (input : String) (start close : Nat) (lo : Nat) (hi : Option Nat) :
    Except Failure Bounds :=
  let whole := sourceSpan input start (close + 1)
  if ((peek input close).map RustParserStream.Entry.character) = some '}' then
    match RegexSourceLanguage.enforceRepeat policy lo hi with
    | .error kind => .error ⟨kind, whole⟩
    | .ok bounded => .ok ⟨bounded.1, bounded.2, close + 1, true⟩
  else .error ⟨.malformedCount, oneCharSpan input close⟩

def parseBraces (policy : Policy) (input : String) (start : Nat) : Except Failure Bounds := do
  let (low, next) ← localNumber policy input (start + 1)
  let some lo := low | throw ⟨.malformedCount, sourceSpan input start next⟩
  match (peek input next).map RustParserStream.Entry.character with
  | some '}' => closeBraces policy input start next lo (some lo)
  | some ',' =>
    let (hi, close) ← localNumber policy input (next + 1)
    closeBraces policy input start close lo hi
  | _ => throw ⟨.malformedCount, oneCharSpan input next⟩

def quantifier (policy : Policy) (input : String) (cursor : Nat) : Except Failure (Option Bounds) :=
  match (peek input cursor).map RustParserStream.Entry.character with
  | some '*' => .ok (some ⟨0, none, cursor + 1, false⟩)
  | some '+' => .ok (some ⟨1, none, cursor + 1, false⟩)
  | some '?' => .ok (some ⟨0, some 1, cursor + 1, false⟩)
  | some '{' => (parseBraces policy input cursor).map some
  | _ => .ok none

def suffix (input : String) (atCursor : Nat) : Option Failure :=
  match (peek input atCursor).map RustParserStream.Entry.character with
  | some '?' | some '+' => some ⟨.lazyOrPossessive, oneCharSpan input atCursor⟩
  | some '*' | some '{' => some ⟨.repeatedQuantifier, oneCharSpan input atCursor⟩
  | _ => none

def repeated (input : String) (body : Expr) (bounds : Bounds) : Expr :=
  .repeat body bounds.lo bounds.hi ⟨body.span.start, currentOffset input bounds.next⟩

def parseRepeat (policy : Policy) (input : String) (body : Expr) (cursor : Nat) :
    Except Failure (Expr × Nat) := do
  match ← quantifier policy input cursor with
  | none => pure (body, cursor)
  | some bounds =>
    match suffix input bounds.next with
    | some reason => throw reason
    | none => pure (repeated input body bounds, bounds.next)

def OrderedBounds (minimum : Nat) (maximum : Option Nat) : Prop :=
  ∀ hi, maximum = some hi → minimum ≤ hi

def Configured (policy : Policy) (bounds : Bounds) : Prop :=
  bounds.explicit = true → bounds.hi.getD bounds.lo ≤ policy.maxRepeat

theorem counted_bounds (policy : Policy) (lo : Nat) (hi : Option Nat) (actual : Nat × Option Nat)
    (accepted : RegexSourceLanguage.enforceRepeat policy lo hi = .ok actual) :
    actual = (lo, hi) ∧ OrderedBounds lo hi ∧ hi.getD lo ≤ policy.maxRepeat := by
  cases hi with
  | none =>
    simp only [RegexSourceLanguage.enforceRepeat] at accepted
    split at accepted
    · exact ⟨(Except.ok.inj accepted).symm, by simp [OrderedBounds], by assumption⟩
    · contradiction
  | some upper =>
    simp only [RegexSourceLanguage.enforceRepeat] at accepted
    split at accepted
    · contradiction
    · split at accepted
      next ordered fits =>
        refine ⟨(Except.ok.inj accepted).symm, ?_, fits⟩
        intro hi same
        obtain rfl := Option.some.inj same
        exact Nat.le_of_not_gt ordered
      next _ _ => contradiction

private theorem closed_bounds (policy : Policy) (input : String) (start atCursor lo : Nat)
    (hi : Option Nat) (result : Bounds) (ran : closeBraces policy input start atCursor lo hi = .ok result) :
    OrderedBounds result.lo result.hi ∧ Configured policy result ∧ result.explicit = true := by
  unfold closeBraces at ran
  split at ran
  · split at ran
    · contradiction
    next actual admitted =>
      obtain rfl := (Except.ok.inj ran).symm
      obtain ⟨rfl, ordered, fit⟩ := counted_bounds policy lo hi actual admitted
      exact ⟨ordered, fun _ => fit, rfl⟩
  · contradiction

theorem braced_bounds (policy : Policy) (input : String) (start : Nat) (result : Bounds)
    (ran : parseBraces policy input start = .ok result) :
    OrderedBounds result.lo result.hi ∧ Configured policy result ∧ result.explicit = true := by
  unfold parseBraces at ran
  cases lower : localNumber policy input (start + 1) with
  | error reason => simp [lower, bind, Except.bind] at ran
  | ok received =>
    obtain ⟨minimum, next⟩ := received
    simp only [lower, bind, Except.bind] at ran
    cases minimum with
    | none => contradiction
    | some lo =>
      simp only at ran
      split at ran
      · exact closed_bounds policy input _ _ _ _ _ ran
      · cases higher : localNumber policy input (next + 1) with
        | error err => simp [higher] at ran
        | ok pair =>
          obtain ⟨hi, close⟩ := pair
          simp only [higher] at ran
          exact closed_bounds policy input _ _ _ _ _ ran
      · contradiction

theorem quantifier_bounds (policy : Policy) (input : String) (cursor : Nat) (result : Bounds)
    (ran : quantifier policy input cursor = .ok (some result)) :
    OrderedBounds result.lo result.hi ∧ Configured policy result := by
  unfold quantifier at ran
  split at ran
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    simp [OrderedBounds, Configured]
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    simp [OrderedBounds, Configured]
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    simp [OrderedBounds, Configured]
  · cases braced : parseBraces policy input cursor with
    | error err => simp [braced, Except.map] at ran
    | ok value =>
      simp [braced, Except.map] at ran
      subst result
      obtain ⟨ordered, configured, _⟩ := braced_bounds policy input cursor value braced
      exact ⟨ordered, configured⟩
  · simp at ran

theorem quantifier_word_bounds (policy : Policy) (input : String) (cursor limit : Nat) (result : Bounds)
    (unit : 1 ≤ limit) (counted : policy.maxRepeat ≤ limit)
    (ran : quantifier policy input cursor = .ok (some result)) :
    result.lo ≤ limit ∧ ∀ hi, result.hi = some hi → hi ≤ limit := by
  unfold quantifier at ran
  split at ran
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    simp
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    simp [unit]
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    simp [unit]
  · cases braced : parseBraces policy input cursor with
    | error err => simp [braced, Except.map] at ran
    | ok value =>
      simp [braced, Except.map] at ran
      subst result
      obtain ⟨ordered, configured, explicit⟩ := braced_bounds policy input cursor value braced
      have bounded := (configured explicit).trans counted
      cases hi : value.hi with
      | none => simpa [hi] using bounded
      | some top =>
        refine ⟨(ordered top hi).trans (by simpa [hi] using bounded), ?_⟩
        intro ceiling seen
        have same := Option.some.inj seen
        simpa [hi, ← same] using bounded
  · simp at ran

private theorem local_number_in_bounds (policy : Policy) (input : String) (start next : Nat)
    (value : Option Nat) (room : start ≤ input.toList.length)
    (accepted : localNumber policy input start = .ok (value, next)) :
    start ≤ next ∧ next ≤ input.toList.length := by
  have exactScan := RustParserNumber.parse_number_contract input policy.wordMax start room
  unfold localNumber at accepted
  cases parsed : RustParserNumber.parseNumber input policy.wordMax start with
  | error refusal => simp [parsed, Except.mapError] at accepted
  | ok pair =>
    obtain ⟨read, nextCursor⟩ := pair
    simp [parsed, Except.mapError] at accepted
    obtain ⟨rfl, rfl⟩ := accepted
    rw [parsed] at exactScan
    obtain ⟨ending, fits, _⟩ := exactScan
    exact ⟨ending.symm ▸ Nat.le_add_right _ _, fits⟩

private theorem peek_char_in_bounds (input : String) (cursor : Nat) (ch : Char)
    (read : (peek input cursor).map RustParserStream.Entry.character = some ch) :
    cursor < input.toList.length := by
  obtain ⟨entry, readEntry, _⟩ := Option.map_eq_some_iff.mp read
  exact (RustParserStream.bump_success input cursor entry readEntry).2.1

private theorem close_progress (policy : Policy) (input : String) (start atCursor lo : Nat)
    (hi : Option Nat) (result : Bounds) (ran : closeBraces policy input start atCursor lo hi = .ok result) :
    result.next = atCursor + 1 ∧ result.next ≤ input.toList.length := by
  unfold closeBraces at ran
  split at ran
  next close =>
    split at ran
    · contradiction
    · obtain rfl := (Except.ok.inj ran).symm
      exact ⟨rfl, peek_char_in_bounds input atCursor '}' close⟩
  next _ => contradiction

theorem braced_progress (policy : Policy) (input : String) (cursor : Nat) (result : Bounds)
    (room : cursor < input.toList.length) (ran : parseBraces policy input cursor = .ok result) :
    cursor < result.next ∧ result.next ≤ input.toList.length := by
  unfold parseBraces at ran
  cases lower : localNumber policy input (cursor + 1) with
  | error reason => simp [lower, bind, Except.bind] at ran
  | ok received =>
    obtain ⟨minimum, next⟩ := received
    have parsed := local_number_in_bounds policy input (cursor + 1) next minimum room lower
    simp only [lower, bind, Except.bind] at ran
    cases minimum with
    | none => contradiction
    | some lo =>
      simp only at ran
      split at ran
      · obtain ⟨stop, fits⟩ := close_progress policy input _ _ _ _ _ ran
        exact ⟨by omega, fits⟩
      next comma =>
        have nextFits := peek_char_in_bounds input next ',' comma
        cases higher : localNumber policy input (next + 1) with
        | error err => simp [higher] at ran
        | ok pair =>
          obtain ⟨hi, close⟩ := pair
          have later := local_number_in_bounds policy input (next + 1) close hi nextFits higher
          simp only [higher] at ran
          obtain ⟨stop, fits⟩ := close_progress policy input _ _ _ _ _ ran
          exact ⟨by omega, fits⟩
      · contradiction

theorem quantifier_progress (policy : Policy) (input : String) (cursor : Nat) (result : Bounds)
    (ran : quantifier policy input cursor = .ok (some result)) :
    cursor < result.next ∧ result.next ≤ input.toList.length := by
  unfold quantifier at ran
  split at ran
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    exact ⟨Nat.lt_succ_self _, peek_char_in_bounds input cursor '*' (by assumption)⟩
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    exact ⟨Nat.lt_succ_self _, peek_char_in_bounds input cursor '+' (by assumption)⟩
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    exact ⟨Nat.lt_succ_self _, peek_char_in_bounds input cursor '?' (by assumption)⟩
  · have room := peek_char_in_bounds input cursor '{' (by assumption)
    cases braced : parseBraces policy input cursor with
    | error err => simp [braced, Except.map] at ran
    | ok value =>
      simp [braced, Except.map] at ran
      subst result
      exact braced_progress policy input cursor value room braced
  · simp at ran

theorem parse_repeat_contract (policy : Policy) (input : String) (body : Expr) (cursor : Nat)
    (out : Expr) (next : Nat) (accepted : parseRepeat policy input body cursor = .ok (out, next)) :
    (quantifier policy input cursor = .ok none ∧ out = body ∧ next = cursor) ∨
      ∃ bounds, quantifier policy input cursor = .ok (some bounds) ∧
        suffix input bounds.next = none ∧ out = repeated input body bounds ∧ next = bounds.next ∧
        OrderedBounds bounds.lo bounds.hi ∧ Configured policy bounds ∧
        out.denote = match bounds.hi with
          | none => body.denote ^ bounds.lo * KStar.kstar body.denote
          | some hi => body.denote ^ bounds.lo * (1 + body.denote) ^ (hi - bounds.lo) := by
  unfold parseRepeat at accepted
  cases parsed : quantifier policy input cursor with
  | error refusal => simp [parsed, bind, Except.bind] at accepted
  | ok repetition =>
    cases repetition with
    | none =>
      simp [parsed, bind, pure, Except.bind, Except.pure] at accepted
      exact .inl ⟨rfl, accepted.1.symm, accepted.2.symm⟩
    | some bounds =>
      cases guard : suffix input bounds.next with
      | some refused => simp [parsed, guard, bind, Except.bind, throw] at accepted
      | none =>
        simp [parsed, guard, bind, pure, Except.bind, Except.pure] at accepted
        obtain ⟨rfl, rfl⟩ := accepted
        obtain ⟨ordered, fits⟩ := quantifier_bounds policy input cursor bounds parsed
        refine .inr ⟨bounds, rfl, guard, rfl, rfl, ordered, fits, ?_⟩
        cases upper : bounds.hi <;> simp [repeated, upper, Expr.denote]

namespace Controls

def ascii : Policy := ⟨.ascii, false, 10, 255⟩

theorem braced_forms :
    parseBraces ascii "a{2}" 1 = .ok ⟨2, some 2, 4, true⟩ ∧
    parseBraces ascii "a{2,}" 1 = .ok ⟨2, none, 5, true⟩ ∧
    parseBraces ascii "a{2,5}" 1 = .ok ⟨2, some 5, 6, true⟩ := by decide +kernel

theorem suffix_and_malformed_controls :
    (suffix "a*?" 2).map Failure.reason = some .lazyOrPossessive ∧
    (suffix "a*+" 2).map Failure.reason = some .lazyOrPossessive ∧
    (suffix "a**" 2).map Failure.reason = some .repeatedQuantifier ∧
    (parseBraces ascii "a{abc}" 1).isOk = false ∧
    (parseBraces ascii "a{2,1}" 1).isOk = false ∧
    (parseBraces ascii "a{11}" 1).isOk = false := by decide +kernel

end Controls

end RegexRel.RustParserRepeat
