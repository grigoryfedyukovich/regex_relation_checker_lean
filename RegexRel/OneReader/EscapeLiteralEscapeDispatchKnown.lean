import RegexRel.OneReader.EscapeLiteralEscapeTails

namespace RegexRel.OneReader.EscapeLiteral
open EscapeLiteralCode
open RegexSourceLanguage
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,parserOwner,configOwner,parserRef,configRef,
      ConstructorWorld.charCast,binaryValue,compareUnsigned,binary,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem knownOther6 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'n') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass 'n' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass 'n' lo hi = literalOutput mode '\n' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '\n' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther7 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'r') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass 'r' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass 'r' lo hi = literalOutput mode '\r' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '\r' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther8 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 't') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass 't' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass 't' lo hi = literalOutput mode '\t' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '\t' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther9 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '0') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '0' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '0' lo hi = literalOutput mode '\x00' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '\x00' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther10 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'b') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass 'b' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  cases inClass
  · have out : escapeOutput mode false 'b' lo hi = refusedEscape .assertion 'b' lo hi := by rfl
    rw [out]
    go [hc]
    go [inside]
    go [inside]
    apply Within.widen (fuel := 3) (by decide)
    apply boundaryTail ok _ _ lo hi
    · simpa [parserOwner,configOwner,configRef,Store.set] using owner
    · simpa [Store.set] using hs
    · simp [retired,Store.set,f25,f30,f35]
  · have out : escapeOutput mode true 'b' lo hi = literalOutput mode '\x08' lo hi := by rfl
    rw [out]
    go [hc]
    go [inside]
    go []
    apply Within.widen (fuel := 2) (by decide)
    apply literalTail ok _ mode input entries position cfgTail '\x08' lo hi
    · simpa [parserRef,parserOwner,Store.set] using self
    · simpa [parserOwner,configOwner,configRef,Store.set] using owner
    · simpa [configOwner,Store.set] using cfg
    · rfl
    · simpa [Store.set] using hs
    · simp [retired,Store.set,f25,f30,f35]

theorem knownOther11 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'A') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass 'A' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  cases inClass
  · have out : escapeOutput mode false 'A' lo hi =
        refusedEscape .assertion 'A' lo hi := by rfl
    rw [out]
    go [hc]
    go [inside]
    apply Within.widen (fuel := 3) (by decide)
    apply assertionTail ok _ _ 'A' lo hi
    · simpa [parserOwner,configOwner,configRef,Store.set] using owner
    · decide
    · simpa [Store.set] using hs
    · simp [retired,Store.set,f25,f30,f35]
  · have out : escapeOutput mode true 'A' lo hi =
        refusedEscape .unknownEscape 'A' lo hi := by rfl
    rw [out]
    go [hc]
    go [inside]
    apply Within.widen (fuel := 8) (by decide)
    apply unknownTail ok _ _ 'A' lo hi
    · simpa [parserOwner,configOwner,configRef,Store.set] using owner
    · simpa [Store.set] using hc
    · simpa [Store.set] using hs
    · simp [retired,Store.set,f25,f30,f35]

theorem knownOther12 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'z') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass 'z' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  cases inClass
  · have out : escapeOutput mode false 'z' lo hi =
        refusedEscape .assertion 'z' lo hi := by rfl
    rw [out]
    go [hc]
    go [inside]
    apply Within.widen (fuel := 3) (by decide)
    apply assertionTail ok _ _ 'z' lo hi
    · simpa [parserOwner,configOwner,configRef,Store.set] using owner
    · decide
    · simpa [Store.set] using hs
    · simp [retired,Store.set,f25,f30,f35]
  · have out : escapeOutput mode true 'z' lo hi =
        refusedEscape .unknownEscape 'z' lo hi := by rfl
    rw [out]
    go [hc]
    go [inside]
    apply Within.widen (fuel := 8) (by decide)
    apply unknownTail ok _ _ 'z' lo hi
    · simpa [parserOwner,configOwner,configRef,Store.set] using owner
    · simpa [Store.set] using hc
    · simpa [Store.set] using hs
    · simp [retired,Store.set,f25,f30,f35]

theorem knownOther13 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'Z') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass 'Z' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  cases inClass
  · have out : escapeOutput mode false 'Z' lo hi =
        refusedEscape .assertion 'Z' lo hi := by rfl
    rw [out]
    go [hc]
    go [inside]
    apply Within.widen (fuel := 3) (by decide)
    apply assertionTail ok _ _ 'Z' lo hi
    · simpa [parserOwner,configOwner,configRef,Store.set] using owner
    · decide
    · simpa [Store.set] using hs
    · simp [retired,Store.set,f25,f30,f35]
  · have out : escapeOutput mode true 'Z' lo hi =
        refusedEscape .unknownEscape 'Z' lo hi := by rfl
    rw [out]
    go [hc]
    go [inside]
    apply Within.widen (fuel := 8) (by decide)
    apply unknownTail ok _ _ 'Z' lo hi
    · simpa [parserOwner,configOwner,configRef,Store.set] using owner
    · simpa [Store.set] using hc
    · simpa [Store.set] using hs
    · simp [retired,Store.set,f25,f30,f35]

theorem knownOther14 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char 'G') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass 'G' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  cases inClass
  · have out : escapeOutput mode false 'G' lo hi =
        refusedEscape .assertion 'G' lo hi := by rfl
    rw [out]
    go [hc]
    go [inside]
    apply Within.widen (fuel := 3) (by decide)
    apply assertionTail ok _ _ 'G' lo hi
    · simpa [parserOwner,configOwner,configRef,Store.set] using owner
    · decide
    · simpa [Store.set] using hs
    · simp [retired,Store.set,f25,f30,f35]
  · have out : escapeOutput mode true 'G' lo hi =
        refusedEscape .unknownEscape 'G' lo hi := by rfl
    rw [out]
    go [hc]
    go [inside]
    apply Within.widen (fuel := 8) (by decide)
    apply unknownTail ok _ _ 'G' lo hi
    · simpa [parserOwner,configOwner,configRef,Store.set] using owner
    · simpa [Store.set] using hc
    · simpa [Store.set] using hs
    · simp [retired,Store.set,f25,f30,f35]

theorem knownOther15 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '\\') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '\\' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '\\' lo hi = literalOutput mode '\\' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '\\' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther16 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '.') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '.' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '.' lo hi = literalOutput mode '.' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '.' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther17 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '+') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '+' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '+' lo hi = literalOutput mode '+' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '+' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther18 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '*') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '*' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '*' lo hi = literalOutput mode '*' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '*' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther19 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '?') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '?' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '?' lo hi = literalOutput mode '?' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '?' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther20 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '(') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '(' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '(' lo hi = literalOutput mode '(' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '(' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther21 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char ')') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass ')' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass ')' lo hi = literalOutput mode ')' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail ')' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther22 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '[') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '[' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '[' lo hi = literalOutput mode '[' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '[' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther23 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char ']') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass ']' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass ']' lo hi = literalOutput mode ']' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail ']' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther24 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '{') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '{' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '{' lo hi = literalOutput mode '{' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '{' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther25 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '}') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '}' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '}' lo hi = literalOutput mode '}' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '}' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther26 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '|') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '|' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '|' lo hi = literalOutput mode '|' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '|' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther27 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '^') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '^' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '^' lo hi = literalOutput mode '^' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '^' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther28 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '$') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '$' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '$' lo hi = literalOutput mode '$' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '$' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther29 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '-') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '-' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '-' lo hi = literalOutput mode '-' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '-' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

theorem knownOther30 {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char '/') (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass '/' lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have out : escapeOutput mode inClass '/' lo hi = literalOutput mode '/' lo hi := by
    cases inClass <;> rfl
  rw [out]
  go [hc]
  go [hc]
  apply Within.widen (fuel := 2) (by decide)
  apply literalTail ok _ mode input entries position cfgTail '/' lo hi
  · simpa [parserRef,parserOwner,Store.set] using self
  · simpa [parserOwner,configOwner,configRef,Store.set] using owner
  · simpa [configOwner,Store.set] using cfg
  · rfl
  · simpa [Store.set] using hs
  · simp [retired,Store.set,f25,f30,f35]

end RegexRel.OneReader.EscapeLiteral
