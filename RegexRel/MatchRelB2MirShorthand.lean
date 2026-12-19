module

public import RegexRel.MatchRelA3CharsetShorthandRefine
public import RegexRel.MatchRelA3CharsetSetOpsRefine
public import RegexRel.MatchRelB2MirGroupRefine

@[expose] public section
namespace RegexRel.MatchRelB2MirShorthand

open MatchRelA3Charset
open RegexSourceLanguage (Escape)

structure Plan where
  digits : Char
  inverseDigits : Char
  word : Char
  inverseWord : Char
  space : Char
  inverseSpace : Char

def standard : Plan := ⟨'d', 'D', 'w', 'W', 's', 'S'⟩

inductive ClassCall where
  | digits | word | space

def ClassCall.construct : ClassCall → Option UInt64 → Except Fault (List Interval)
  | .digits => pinnedDigits.execute
  | .word => pinnedWord.execute
  | .space => pinnedSpace.execute

def ClassCall.logical : ClassCall → CharClass
  | .digits => digit
  | .word => wordClass
  | .space => spaceClass

def Plan.select (p : Plan) (c : Char) : Option (ClassCall × Bool) :=
  if c = p.digits then some (.digits, false)
  else if c = p.inverseDigits then some (.digits, true)
  else if c = p.word then some (.word, false)
  else if c = p.inverseWord then some (.word, true)
  else if c = p.space then some (.space, false)
  else if c = p.inverseSpace then some (.space, true)
  else none

/-- None takes the MIR non-shorthand branch. Only the uppercase dispatch
    calls the compiled complement body with the original policy alphabet. -/
def Plan.run (p : Plan) (cfg : RegexSourceLanguage.Policy) (address : Option UInt64) (c : Char) :
    Except (Fault ⊕ SetFault) (Option (List Interval)) := do
  match p.select c with
  | none => pure none
  | some (call, negate) =>
    let ranges ← (call.construct address).mapError Sum.inl
    if negate then some <$> (complementCaptured pinnedSubtract cfg.alphabet ranges).mapError Sum.inr
    else pure (some ranges)

def Plan.model (p : Plan) (c : Char) : Option CharClass :=
  (p.select c).map fun (call, negate) =>
    if negate then .complement call.logical else call.logical

private theorem positive_exact (mode : Alphabet) (addr : UInt64)
    (aligned : addr &&& (intervalBox.alignment - 1) = 0) (live : addr ≠ 0)
    (call : ClassCall) :
    call.construct (some addr) = .ok (RustCharsetAlphabet.encodeClass mode call.logical) := by
  cases call <;> rw [ClassCall.construct]
  all_goals first
    | rw [pinned_digits_exact addr aligned live]
    | rw [pinned_word_exact addr aligned live]
    | rw [pinned_space_exact addr aligned live]
  all_goals
    cases mode <;> simp [ClassCall.logical, digit, wordClass, spaceClass, literal,
      RustCharsetPrimitives.digits, RustCharsetPrimitives.word, RustCharsetPrimitives.space,
      RustCharsetPrimitives.digitsRaw, RustCharsetPrimitives.wordRaw, RustCharsetPrimitives.spaceRaw,
      RustCharsetPrimitives.alphabetIntervals, RustCharsetAlphabet.encodeClass,
      RustCharsetAlphabet.clipped, RustCharsetIntersection.intersect, RustCharsetIntersection.emit,
      RustCharsetIntersection.common, RustCharsetUnion.union, RustCharsetUnion.selected,
      RustCharsetNormalize.normalizeIntervals, RustCharsetNormalize.sortIntervals,
      RustCharsetNormalize.pushMerged, RustCharsetNormalize.saturatingSuccessor,
      RustCharsetNormalize.lexOrder, RustCharsetPrimitives.u32Max]
  all_goals
    rw [List.mergeSort_of_pairwise (by decide)]
    rfl

theorem run_exact (p : Plan) (cfg : RegexSourceLanguage.Policy) (addr : UInt64)
    (aligned : addr &&& (intervalBox.alignment - 1) = 0) (live : addr ≠ 0) (c : Char) :
    p.run cfg (some addr) c = .ok ((p.model c).map (RustCharsetAlphabet.encodeClass cfg.alphabet)) := by
  unfold Plan.run Plan.model
  cases h : p.select c with
  | none => rfl
  | some pair =>
    obtain ⟨kind, negate⟩ := pair
    cases negate
    · simp [positive_exact cfg.alphabet addr aligned live, bind, Except.bind, pure, Except.pure, Except.mapError]
    · simp [positive_exact cfg.alphabet addr aligned live, bind, Except.bind, captured_complement_exact,
        RustCharsetAlphabet.encodeClass, Functor.map, Except.map, Except.mapError]


end RegexRel.MatchRelB2MirShorthand
