module

public import RegexRel.RustParserLeaves
public import RegexRel.RustCharsetAlphabet

@[expose] public section

namespace RegexRel.RustParserClass

open RegexSourceLanguage (Policy ClassToken ClassItem)
open RustParserLeaves (Failure)
open RustParserStream (peek peekN sourceSpan)
open RustCharsetPrimitives (u32Max)
open RustCharsetNormalize (Bounded)

def token (input : String) (cursor : Nat) : Option (ClassToken × Nat) := do
  let raw ← peek input cursor
  if raw.character = '\\' then
    let escaped ← peekN input cursor 1
    pure (.escaped escaped.character, cursor + 2)
  else pure (.raw raw.character, cursor + 1)

theorem token_progress (input : String) (cursor next : Nat) (part : ClassToken)
    (ran : token input cursor = some (part, next)) : cursor < next ∧ next ≤ input.toList.length := by
  unfold token at ran
  obtain ⟨raw, picked, tail⟩ := Option.bind_eq_some_iff.mp ran
  split at tail
  · obtain ⟨escaped, second, same⟩ := Option.bind_eq_some_iff.mp tail
    have enough := (RustParserStream.bump_success input (cursor + 1) escaped second).2.1
    have nextAt := congrArg Prod.snd (Option.some.inj same)
    change cursor + 2 = next at nextAt
    omega
  · have enough := (RustParserStream.bump_success input cursor raw picked).2.1
    have nextAt := congrArg Prod.snd (Option.some.inj tail)
    change cursor + 1 = next at nextAt
    omega

def canExtendRange (input : String) (cursor : Nat) : Bool :=
  match peek input cursor, peekN input cursor 1 with
  | some first, some second => first.character == '-' && second.character != ']'
  | _, _ => false

def readItem (input : String) (cursor : Nat) : Option (ClassItem × Nat) := do
  let (first, after) ← token input cursor
  if canExtendRange input after then
    let (last, finished) ← token input (after + 1)
    pure (.range first last, finished)
  else pure (.unit first, after)

theorem item_progress (input : String) (cursor next : Nat) (item : ClassItem)
    (ran : readItem input cursor = some (item, next)) : cursor < next ∧ next ≤ input.toList.length := by
  unfold readItem at ran
  obtain ⟨⟨first, after⟩, read, remaining⟩ := Option.bind_eq_some_iff.mp ran
  have firstProgress := token_progress input cursor after first read
  change (if canExtendRange input after then (token input (after + 1)).bind
    (fun pair => some (ClassItem.range first pair.1, pair.2))
    else some (ClassItem.unit first, after)) = some (item, next) at remaining
  by_cases extendsRange : canExtendRange input after = true
  · rw [ite_eq_left extendsRange] at remaining
    obtain ⟨⟨last, finished⟩, nextRead, same⟩ := Option.bind_eq_some_iff.mp remaining
    have nextProgress := token_progress input (after + 1) finished last nextRead
    have eq := congrArg Prod.snd (Option.some.inj same)
    change finished = next at eq
    omega
  · rw [ite_eq_right extendsRange] at remaining
    have eq := congrArg Prod.snd (Option.some.inj remaining)
    change after = next at eq
    exact eq ▸ firstProgress

structure ClassWalk where
  entries : List (ClassItem × CharClass)
  stop : Nat

def walk (policy : Policy) (input : String) (classStart : Nat) :
    Nat → Bool → Nat → Except Failure ClassWalk
  | 0, _, cursor => .error ⟨.unterminatedClass, sourceSpan input classStart cursor⟩
  | fuel + 1, seen, cursor =>
    match peek input cursor with
    | none => .error ⟨.unterminatedClass, sourceSpan input classStart cursor⟩
    | some current =>
      if seen && current.character == ']' then .ok ⟨[], cursor + 1⟩
      else
        match readItem input cursor with
        | none => .error ⟨.trailingBackslash, sourceSpan input cursor input.toList.length⟩
        | some (item, next) =>
          match item.meaning policy (!seen) with
          | .error reason => .error ⟨reason, sourceSpan input cursor next⟩
          | .ok value =>
            (walk policy input classStart fuel true next).map
              (fun continued => ⟨(item, value) :: continued.entries, continued.stop⟩)

inductive Trace (policy : Policy) (input : String) : Bool → Nat → List (ClassItem × CharClass) → Nat → Prop where
  | close {cursor : Nat} {entry : RustParserStream.Entry}
      (read : peek input cursor = some entry) (right : entry.character = ']') :
      Trace policy input true cursor [] (cursor + 1)
  | add {seen : Bool} {cursor next stop : Nat} {item : ClassItem} {value : CharClass}
      {entry : RustParserStream.Entry} {rest : List (ClassItem × CharClass)}
      (read : peek input cursor = some entry) (openClass : (seen && entry.character == ']') = false)
      (parsed : readItem input cursor = some (item, next))
      (denoted : item.meaning policy (!seen) = .ok value)
      (later : Trace policy input true next rest stop) :
      Trace policy input seen cursor ((item, value) :: rest) stop

theorem walk_trace (policy : Policy) (input : String) (classStart fuel : Nat)
    (seen : Bool) (cursor : Nat) (result : ClassWalk)
    (ran : walk policy input classStart fuel seen cursor = .ok result) :
    Trace policy input seen cursor result.entries result.stop := by
  induction fuel generalizing seen cursor result with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at ran
    cases lead : peek input cursor with
    | none => simp [lead] at ran
    | some entry =>
      simp only [lead] at ran
      by_cases closing : (seen && entry.character == ']') = true
      · simp only [closing, ite_true, Except.ok.injEq] at ran
        subst result
        have both : seen = true ∧ entry.character = ']' := by simpa using closing
        exact both.1.symm ▸ Trace.close lead both.2
      · have noClose := Bool.eq_false_iff.mpr closing
        simp only [noClose, Bool.false_eq_true, ite_false] at ran
        cases parsed : readItem input cursor with
        | none => simp [parsed] at ran
        | some packet =>
          obtain ⟨item, next⟩ := packet
          simp only [parsed] at ran
          cases denoted : item.meaning policy (!seen) with
          | error reason => simp [denoted] at ran
          | ok value =>
            simp only [denoted] at ran
            cases rest : walk policy input classStart fuel true next with
            | error reason => simp [rest, Except.map] at ran
            | ok more =>
              simp only [rest, Except.map, Except.ok.injEq] at ran
              subst result
              exact Trace.add lead noClose parsed denoted (ih true next more rest)

theorem trace_progress {policy : Policy} {input : String} {seen : Bool} {start stop : Nat}
    {entries : List (ClassItem × CharClass)} (track : Trace policy input seen start entries stop) :
    start < stop ∧ stop ≤ input.toList.length ∧ (seen = false → entries ≠ []) := by
  induction track with
  | @close cursor entry read right =>
    have within := (RustParserStream.bump_success input cursor entry read).2.1
    exact ⟨Nat.lt_succ_self cursor, within, by simp⟩
  | @add seen cursor next stop item value entry rest _ _ parsed _ _ ih =>
    exact ⟨(item_progress input cursor next item parsed).1.trans ih.1, ih.2.1, by simp⟩

private theorem char_fits (ch : Char) : ch.toNat ≤ u32Max :=
  RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar ch)

private theorem atom_set_fits (policy : Policy) (first : Bool) (part : ClassToken) (set : CharClass)
    (ran : part.meaning policy first = .ok (.charSet set)) : RustCharsetAlphabet.Encodable set := by
  cases part with
  | raw ch =>
    simp only [ClassToken.meaning] at ran
    repeat' split at ran
    all_goals simp at ran
  | escaped ch =>
    unfold ClassToken.meaning at ran
    cases encoded : RegexSourceLanguage.escape true ch with
    | error reason => simp [encoded, bind, Except.bind] at ran
    | ok tag =>
      cases tag with
      | literal value =>
        simp only [encoded, bind, Except.bind] at ran
        split at ran <;> simp [pure, Except.pure] at ran
      | charSet setValue =>
        simp [encoded, bind, pure, Except.bind, Except.pure] at ran
        subst set
        exact RustParserLeaves.escape_set_fits true ch setValue encoded

private theorem item_fits (policy : Policy) (first : Bool) (item : ClassItem) (set : CharClass)
    (ran : item.meaning policy first = .ok set) : RustCharsetAlphabet.Encodable set := by
  cases item with
  | unit part =>
    unfold ClassItem.meaning at ran
    cases observed : part.meaning policy first with
    | error err => simp [observed, bind, Except.bind] at ran
    | ok shape =>
      cases shape with
      | literal value =>
        simp [observed, bind, pure, Except.bind, Except.pure] at ran
        subst set
        exact char_fits value
      | charSet label =>
        simp [observed, bind, pure, Except.bind, Except.pure] at ran
        subst set
        exact atom_set_fits policy first part label observed
  | range firstToken lastToken =>
    unfold ClassItem.meaning at ran
    cases lower : firstToken.meaning policy first with
    | error err => simp [lower, bind, Except.bind] at ran
    | ok fromToken =>
      cases upper : lastToken.meaning policy false with
      | error err => simp [lower, upper, bind, Except.bind] at ran
      | ok toToken =>
        cases fromToken <;> cases toToken <;> simp [lower, upper, bind, pure, Except.bind, Except.pure] at ran
        split at ran
        · obtain rfl := (Except.ok.inj ran).symm
          exact char_fits _
        · contradiction

theorem trace_fits {policy : Policy} {input : String} {seen : Bool} {start stop : Nat}
    {entries : List (ClassItem × CharClass)} (track : Trace policy input seen start entries stop) :
    ∀ entry ∈ entries, RustCharsetAlphabet.Encodable entry.2 := by
  induction track with
  | close => simp
  | @add seen cursor next stop item value entry rest _ _ _ denoted _ ih =>
    intro current member
    rcases List.mem_cons.mp member with rfl | tail
    · exact item_fits policy (!seen) item value denoted
    · exact ih current tail

def numericUnion (mode : Alphabet) (entries : List (ClassItem × CharClass)) : List Interval :=
  entries.foldl (fun soFar entry => RustCharsetUnion.union u32Max soFar
    (RustCharsetAlphabet.encodeClass mode entry.2)) []

def spelledSet (entries : List (ClassItem × CharClass)) : CharClass :=
  entries.foldl (fun soFar entry => .union soFar entry.2) (.interval ⟨1, 0⟩)

private theorem accumulate (mode : Alphabet) (entries : List (ClassItem × CharClass))
    (fit : ∀ item ∈ entries, RustCharsetAlphabet.Encodable item.2)
    (base : List Interval) (source : CharClass)
    (bounds : Bounded u32Max base) (normal : RustIntervals.Normalized base)
    (meaning : ∀ letter, RustIntervals.test base letter = source.test mode letter) :
    let out := entries.foldl (fun soFar entry => RustCharsetUnion.union u32Max soFar
      (RustCharsetAlphabet.encodeClass mode entry.2)) base
    Bounded u32Max out ∧ RustIntervals.Normalized out ∧
      ∀ letter, RustIntervals.test out letter =
        (entries.foldl (fun soFar entry => .union soFar entry.2) source).test mode letter := by
  induction entries generalizing base source with
  | nil => exact ⟨bounds, normal, meaning⟩
  | cons next rest ih =>
    obtain ⟨boundsNext, normalizedNext, meaningNext⟩ :=
      RustCharsetAlphabet.encode_class_correct mode next.2 (fit next (by simp))
    obtain ⟨boundsMore, normalMore, unionMeaning, _, _, _⟩ := RustCharsetUnion.union_contract u32Max
      base (RustCharsetAlphabet.encodeClass mode next.2) bounds boundsNext normal normalizedNext
    exact ih (fun entry member => fit entry (List.mem_cons_of_mem _ member)) _ _ boundsMore normalMore
      (fun letter => Bool.eq_iff_iff.mpr (by simp [unionMeaning, meaning, meaningNext, CharClass.test]))

def finish (policy : Policy) (negated : Bool) (entries : List (ClassItem × CharClass)) : List Interval :=
  let items := numericUnion policy.alphabet entries
  if negated then RustCharsetAlphabet.complement policy.alphabet items
  else RustCharsetAlphabet.clipped policy.alphabet items

theorem finish_contract (policy : Policy) (negated : Bool) (entries : List (ClassItem × CharClass))
    (fit : ∀ entry ∈ entries, RustCharsetAlphabet.Encodable entry.2) :
    RustIntervals.Normalized (finish policy negated entries) ∧
    ∀ letter, RustIntervals.test (finish policy negated entries) letter =
      (if negated then (spelledSet entries).complement else spelledSet entries).test policy.alphabet letter := by
  have emptyMeaning (letter : Scalar) :
      RustIntervals.test [] letter = (CharClass.interval ⟨1, 0⟩).test policy.alphabet letter := by
    simp [CharClass.test, Interval.contains]
    omega
  obtain ⟨bounds, normal, meaning⟩ := accumulate policy.alphabet entries fit [] (.interval ⟨1, 0⟩)
    (by simp [Bounded]) (by simp [RustIntervals.Normalized, RustIntervals.WellFormed]) emptyMeaning
  cases negated
  · obtain ⟨_, exactShape, exactClip⟩ :=
      RustCharsetAlphabet.clipped_contract policy.alphabet (numericUnion policy.alphabet entries) bounds normal
    refine ⟨exactShape, fun letter => ?_⟩
    change RustIntervals.test (RustCharsetAlphabet.clipped policy.alphabet
      (numericUnion policy.alphabet entries)) letter = (spelledSet entries).test policy.alphabet letter
    rw [exactClip]
    rw [show RustIntervals.test (numericUnion policy.alphabet entries) letter =
      (spelledSet entries).test policy.alphabet letter from meaning letter]
    cases hit : (spelledSet entries).test policy.alphabet letter
    · simp
    · simpa only [Bool.and_true] using CharClass.test_admits _ _ _ hit
  · obtain ⟨_, exactShape, exactNegate⟩ :=
      RustCharsetAlphabet.complement_contract policy.alphabet (numericUnion policy.alphabet entries) bounds normal
    exact ⟨exactShape, fun letter => by
      change RustIntervals.test (RustCharsetAlphabet.complement policy.alphabet
        (numericUnion policy.alphabet entries)) letter = (policy.alphabet.admits letter &&
          !(spelledSet entries).test policy.alphabet letter)
      rw [exactNegate, show RustIntervals.test (numericUnion policy.alphabet entries) letter =
        (spelledSet entries).test policy.alphabet letter from meaning letter]⟩

theorem parse_class_contract (policy : Policy) (input : String) (classStart cursor fuel : Nat) (negated : Bool)
    (result : ClassWalk) (parsed : walk policy input classStart fuel false cursor = .ok result) :
    Trace policy input false cursor result.entries result.stop ∧
    cursor < result.stop ∧ result.stop ≤ input.toList.length ∧ result.entries ≠ [] ∧
    RustIntervals.Normalized (finish policy negated result.entries) ∧
    ∀ letter, RustIntervals.test (finish policy negated result.entries) letter =
      (if negated then (spelledSet result.entries).complement else spelledSet result.entries).test policy.alphabet letter := by
  have exactTrace := walk_trace policy input classStart fuel false cursor result parsed
  obtain ⟨advance, bounded, nonempty⟩ := trace_progress exactTrace
  exact ⟨exactTrace, advance, bounded, nonempty rfl,
    finish_contract policy negated result.entries (trace_fits exactTrace)⟩

def startsNegated (input : String) (classStart : Nat) : Bool :=
  ((peek input (classStart + 1)).map RustParserStream.Entry.character) == some '^'

def parseClass (policy : Policy) (input : String) (classStart : Nat) :
    Except Failure (List Interval × Nat) := do
  let negated := startsNegated input classStart
  let body := classStart + (if negated then 2 else 1)
  let parsed ← walk policy input classStart (input.toList.length + 1) false body
  pure (finish policy negated parsed.entries, parsed.stop)

theorem parsed_class_uses_the_initial_caret (policy : Policy) (input : String) (classStart : Nat)
    (ranges : List Interval) (stop : Nat) (ran : parseClass policy input classStart = .ok (ranges, stop)) :
    let negated := startsNegated input classStart
    let body := classStart + (if negated then 2 else 1)
    ∃ entries, Trace policy input false body entries stop ∧
      body < stop ∧ stop ≤ input.toList.length ∧ RustIntervals.Normalized ranges ∧
      ∀ letter, RustIntervals.test ranges letter =
        (if negated then (spelledSet entries).complement else spelledSet entries).test policy.alphabet letter := by
  dsimp only
  unfold parseClass at ran
  cases exactWalk : walk policy input classStart (input.toList.length + 1) false
      (classStart + if startsNegated input classStart then 2 else 1) with
  | error err => simp [exactWalk, bind, Except.bind] at ran
  | ok read =>
    simp only [exactWalk, bind, pure, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    obtain ⟨record, follows, within, _, valid, meaning⟩ := parse_class_contract policy input classStart
      _ (input.toList.length + 1) (startsNegated input classStart) read exactWalk
    exact ⟨read.entries, record, follows, within, valid, meaning⟩

namespace Controls

def ascii : Policy := ⟨.ascii, false, 1000, 2 ^ 32 - 1⟩

theorem first_bracket_requires_another :
    (walk ascii "[]" 0 2 false 1).isOk = false ∧ (walk ascii "[]]" 0 3 false 1).isOk = true := by decide +kernel

theorem hyphen_and_reversed_range :
    (walk ascii "[-a-]" 0 5 false 1).isOk = true ∧
    (walk ascii "[z-a]" 0 5 false 1).isOk = false ∧
    (walk ascii "[é]" 0 3 false 1).isOk = false := by decide +kernel

end Controls

end RegexRel.RustParserClass
