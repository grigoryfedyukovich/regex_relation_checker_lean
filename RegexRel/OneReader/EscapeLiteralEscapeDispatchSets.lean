import RegexRel.OneReader.EscapeLiteralEscapeTails
import RegexRel.OneReader.EscapeLiteralConstructorsFacts

namespace RegexRel.OneReader.EscapeLiteral
open EscapeLiteralCode
open RustCharsetPrimitives (word space digitsRaw wordRaw spaceRaw u32Max)
open RustCharsetNormalize (Bounded)
open RegexSourceLanguage
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

theorem digitEscape {img} (ok : EscapeReady img) (s : Store) :
    (escapeWorld img).call "CharSet::ascii_digits" [] s = some (CharSets.charset RustCharsetPrimitives.digits,s) := by
  change (do let v ← ConstructorWorld.runDigits img; some (v,s)) = _
  simp [ConstructorWorld.digits_exact ok.digits ok.range ok.interval ok.norm]

theorem wordEscape {img} (ok : EscapeReady img) (s : Store) :
    (escapeWorld img).call "CharSet::ascii_word" [] s = some (CharSets.charset word,s) := by
  change (do let v ← ConstructorWorld.runWord img; some (v,s)) = _
  simp [ConstructorWorld.word_exact ok.word ok.interval ok.norm]

theorem spaceEscape {img} (ok : EscapeReady img) (s : Store) :
    (escapeWorld img).call "CharSet::ascii_space" [] s = some (CharSets.charset space,s) := by
  change (do let v ← ConstructorWorld.runSpace img; some (v,s)) = _
  simp [ConstructorWorld.space_exact ok.space ok.interval ok.norm]

theorem digits_model (mode : Alphabet) : RustCharsetAlphabet.encodeClass mode digit = RustCharsetPrimitives.digits := by
  cases mode <;> simp [digit,wordClass,spaceClass,RegexRel.literal,RustCharsetAlphabet.encodeClass,
    RustCharsetAlphabet.clipped,RustCharsetPrimitives.alphabetIntervals,
    RustCharsetPrimitives.digits,ConstructorWorld.word_raw,ConstructorWorld.space_raw,
    digitsRaw,wordRaw,spaceRaw,RustCharsetNormalize.normalizeIntervals,
    RustCharsetNormalize.sortIntervals,RustCharsetNormalize.pushMerged,RustCharsetNormalize.saturatingSuccessor,
    RustCharsetNormalize.lexOrder,RustCharsetUnion.union,RustCharsetUnion.selected,
    RustCharsetIntersection.intersect,RustCharsetIntersection.emit,RustCharsetIntersection.common,u32Max]

theorem word_model (mode : Alphabet) : RustCharsetAlphabet.encodeClass mode wordClass = word := by
  cases mode <;> simp [digit,wordClass,spaceClass,RegexRel.literal,RustCharsetAlphabet.encodeClass,
    RustCharsetAlphabet.clipped,RustCharsetPrimitives.alphabetIntervals,
    RustCharsetPrimitives.digits,ConstructorWorld.word_raw,ConstructorWorld.space_raw,
    digitsRaw,wordRaw,spaceRaw,RustCharsetNormalize.normalizeIntervals,
    RustCharsetNormalize.sortIntervals,RustCharsetNormalize.pushMerged,RustCharsetNormalize.saturatingSuccessor,
    RustCharsetNormalize.lexOrder,RustCharsetUnion.union,RustCharsetUnion.selected,
    RustCharsetIntersection.intersect,RustCharsetIntersection.emit,RustCharsetIntersection.common,u32Max]

theorem space_model (mode : Alphabet) : RustCharsetAlphabet.encodeClass mode spaceClass = space := by
  cases mode <;> simp [digit,wordClass,spaceClass,RegexRel.literal,RustCharsetAlphabet.encodeClass,
    RustCharsetAlphabet.clipped,RustCharsetPrimitives.alphabetIntervals,
    RustCharsetPrimitives.digits,ConstructorWorld.word_raw,ConstructorWorld.space_raw,
    digitsRaw,wordRaw,spaceRaw,RustCharsetNormalize.normalizeIntervals,
    RustCharsetNormalize.sortIntervals,RustCharsetNormalize.pushMerged,RustCharsetNormalize.saturatingSuccessor,
    RustCharsetNormalize.lexOrder,RustCharsetUnion.union,RustCharsetUnion.selected,
    RustCharsetIntersection.intersect,RustCharsetIntersection.emit,RustCharsetIntersection.common,u32Max]

theorem digits_bound : Bounded u32Max RustCharsetPrimitives.digits := by
  simp [Bounded, RustCharsetPrimitives.digits, digitsRaw, RustCharsetNormalize.normalizeIntervals,
    RustCharsetNormalize.sortIntervals, RustCharsetNormalize.pushMerged, u32Max]

theorem word_bound : Bounded u32Max word := by
  simp [Bounded, ConstructorWorld.word_raw, wordRaw, u32Max]

theorem space_bound : Bounded u32Max space := by
  simp [Bounded, ConstructorWorld.space_raw, spaceRaw, u32Max]

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,parserOwner,configOwner,parserRef,configRef,
      ConstructorWorld.charCast,dropArgs,finishDrop,dropEscape,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))


theorem lowerD {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'd') (hs : s 17 = FrontendErrors.span lo hi)
    (free : retired s) :
    Within (escapeWorld img) escapeCode 7 14 s
      (resultAt (escapeOutput mode inClass 'd' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  have out : escapeOutput mode inClass 'd' lo hi = setValue RustCharsetPrimitives.digits lo hi := by
    simp [escapeOutput,RegexSourceLanguage.escape,RustCharsetAlphabet.encodeClass,digits_model]
  rw [out]
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  go [hc]
  go [digitEscape ok]
  go []
  apply setTail ok _ _ RustCharsetPrimitives.digits lo hi
  · simpa [Store.set,parserOwner,configRef,configOwner] using owner
  · simp [Store.set,CharSets.charset,CharSets.vector]
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem upperD {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'D') (hs : s 17 = FrontendErrors.span lo hi)
    (free : retired s) :
    Within (escapeWorld img) escapeCode 8 14 s
      (resultAt (escapeOutput mode inClass 'D' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  have out : escapeOutput mode inClass 'D' lo hi = setValue (RustCharsetAlphabet.complement mode RustCharsetPrimitives.digits) lo hi := by
    simp [escapeOutput,RegexSourceLanguage.escape,RustCharsetAlphabet.encodeClass,digits_model]
  rw [out]
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  go [hc]
  go [digitEscape ok]
  let u := ((((s.set 200 (.nat 68)).set 25 (CharSets.charset RustCharsetPrimitives.digits)).set 24 (.ref 25 [])).set 61 (.ref 181 [])).set 26 (ScalarIntervals.tag mode)
  have called := complementEscape ok u (.ref 25 []) RustCharsetPrimitives.digits mode
    (by simp [u,Decimal.readRef,sub,Store.set]) digits_bound
  go [called,u,Decimal.readRef,self,owner,cfg]
  go [CharSets.charset,CharSets.vector]
  apply setTail ok _ _ (RustCharsetAlphabet.complement mode RustCharsetPrimitives.digits) lo hi
  · simpa [Store.set,parserOwner,configRef,configOwner] using owner
  · simp [Store.set,CharSets.charset,CharSets.vector]
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem lowerW {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'w') (hs : s 17 = FrontendErrors.span lo hi)
    (free : retired s) :
    Within (escapeWorld img) escapeCode 7 14 s
      (resultAt (escapeOutput mode inClass 'w' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  have out : escapeOutput mode inClass 'w' lo hi = setValue word lo hi := by
    simp [escapeOutput,RegexSourceLanguage.escape,RustCharsetAlphabet.encodeClass,word_model]
  rw [out]
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  go [hc]
  go [wordEscape ok]
  go []
  apply setTail ok _ _ word lo hi
  · simpa [Store.set,parserOwner,configRef,configOwner] using owner
  · simp [Store.set,CharSets.charset,CharSets.vector]
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem upperW {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'W') (hs : s 17 = FrontendErrors.span lo hi)
    (free : retired s) :
    Within (escapeWorld img) escapeCode 8 14 s
      (resultAt (escapeOutput mode inClass 'W' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  have out : escapeOutput mode inClass 'W' lo hi = setValue (RustCharsetAlphabet.complement mode word) lo hi := by
    simp [escapeOutput,RegexSourceLanguage.escape,RustCharsetAlphabet.encodeClass,word_model]
  rw [out]
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  go [hc]
  go [wordEscape ok]
  let u := ((((s.set 200 (.nat 87)).set 30 (CharSets.charset word)).set 29 (.ref 30 [])).set 62 (.ref 181 [])).set 31 (ScalarIntervals.tag mode)
  have called := complementEscape ok u (.ref 30 []) word mode
    (by simp [u,Decimal.readRef,sub,Store.set]) word_bound
  go [called,u,Decimal.readRef,self,owner,cfg]
  go [CharSets.charset,CharSets.vector]
  apply setTail ok _ _ (RustCharsetAlphabet.complement mode word) lo hi
  · simpa [Store.set,parserOwner,configRef,configOwner] using owner
  · simp [Store.set,CharSets.charset,CharSets.vector]
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem lowerS {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 's') (hs : s 17 = FrontendErrors.span lo hi)
    (free : retired s) :
    Within (escapeWorld img) escapeCode 7 14 s
      (resultAt (escapeOutput mode inClass 's' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  have out : escapeOutput mode inClass 's' lo hi = setValue space lo hi := by
    simp [escapeOutput,RegexSourceLanguage.escape,RustCharsetAlphabet.encodeClass,space_model]
  rw [out]
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  go [hc]
  go [spaceEscape ok]
  go []
  apply setTail ok _ _ space lo hi
  · simpa [Store.set,parserOwner,configRef,configOwner] using owner
  · simp [Store.set,CharSets.charset,CharSets.vector]
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem upperS {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'S') (hs : s 17 = FrontendErrors.span lo hi)
    (free : retired s) :
    Within (escapeWorld img) escapeCode 8 14 s
      (resultAt (escapeOutput mode inClass 'S' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  have out : escapeOutput mode inClass 'S' lo hi = setValue (RustCharsetAlphabet.complement mode space) lo hi := by
    simp [escapeOutput,RegexSourceLanguage.escape,RustCharsetAlphabet.encodeClass,space_model]
  rw [out]
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  go [hc]
  go [spaceEscape ok]
  let u := ((((s.set 200 (.nat 83)).set 35 (CharSets.charset space)).set 34 (.ref 35 [])).set 63 (.ref 181 [])).set 36 (ScalarIntervals.tag mode)
  have called := complementEscape ok u (.ref 35 []) space mode
    (by simp [u,Decimal.readRef,sub,Store.set]) space_bound
  go [called,u,Decimal.readRef,self,owner,cfg]
  go [CharSets.charset,CharSets.vector]
  apply setTail ok _ _ (RustCharsetAlphabet.complement mode space) lo hi
  · simpa [Store.set,parserOwner,configRef,configOwner] using owner
  · simp [Store.set,CharSets.charset,CharSets.vector]
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

end RegexRel.OneReader.EscapeLiteral
