import RegexRel.OneReader.EscapeLiteralEscapeTails

namespace RegexRel.OneReader.EscapeLiteral
open EscapeLiteralCode
open RegexSourceLanguage
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

theorem neNumeral {c d : Char} (h : c ≠ d) : d.toNat ≠ c.toNat :=
  fun e => h (Char.toNat_inj.mp e.symm)

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,parserOwner,configOwner,parserRef,configRef,
      ConstructorWorld.charCast,binaryValue,compareUnsigned,binary,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem fallbackDispatch {img} (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inClass : Bool) (c : Char) (lo hi : Nat)
    (self : s 1 = parserRef) (owner : s parserOwner = .node "Parser" [input,entries,position,configRef])
    (cfg : s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail))
    (hc : s 14 = .char c) (hs : s 17 = FrontendErrors.span lo hi) (inside : s 2 = .bool inClass)
    (free : retired s)
    (h0 : c ≠ 'd')
    (h1 : c ≠ 'D')
    (h2 : c ≠ 'w')
    (h3 : c ≠ 'W')
    (h4 : c ≠ 's')
    (h5 : c ≠ 'S')
    (h6 : c ≠ 'n')
    (h7 : c ≠ 'r')
    (h8 : c ≠ 't')
    (h9 : c ≠ '0')
    (h10 : c ≠ 'b')
    (h11 : c ≠ 'A')
    (h12 : c ≠ 'z')
    (h13 : c ≠ 'Z')
    (h14 : c ≠ 'G')
    (h15 : c ≠ '\\')
    (h16 : c ≠ '.')
    (h17 : c ≠ '+')
    (h18 : c ≠ '*')
    (h19 : c ≠ '?')
    (h20 : c ≠ '(')
    (h21 : c ≠ ')')
    (h22 : c ≠ '[')
    (h23 : c ≠ ']')
    (h24 : c ≠ '{')
    (h25 : c ≠ '}')
    (h26 : c ≠ '|')
    (h27 : c ≠ '^')
    (h28 : c ≠ '$')
    (h29 : c ≠ '-')
    (h30 : c ≠ '/')
    : Within (escapeWorld img) escapeCode 11 34 s
      (resultAt (escapeOutput mode inClass c lo hi) (.node "Parser" [input,entries,position,configRef])) := by
  simp only [parserOwner,configOwner,parserRef,configRef] at self owner cfg
  rcases free with ⟨f25,f30,f35⟩
  have n6 : 110 ≠ c.toNat := neNumeral h6
  have n7 : 114 ≠ c.toNat := neNumeral h7
  have n8 : 116 ≠ c.toNat := neNumeral h8
  have n9 : 48 ≠ c.toNat := neNumeral h9
  have n10 : 98 ≠ c.toNat := neNumeral h10
  have n11 : 65 ≠ c.toNat := neNumeral h11
  have n12 : 122 ≠ c.toNat := neNumeral h12
  have n13 : 90 ≠ c.toNat := neNumeral h13
  have n14 : 71 ≠ c.toNat := neNumeral h14
  have n15 : 92 ≠ c.toNat := neNumeral h15
  have n16 : 46 ≠ c.toNat := neNumeral h16
  have n17 : 43 ≠ c.toNat := neNumeral h17
  have n18 : 42 ≠ c.toNat := neNumeral h18
  have n19 : 63 ≠ c.toNat := neNumeral h19
  have n20 : 40 ≠ c.toNat := neNumeral h20
  have n21 : 41 ≠ c.toNat := neNumeral h21
  have n22 : 91 ≠ c.toNat := neNumeral h22
  have n23 : 93 ≠ c.toNat := neNumeral h23
  have n24 : 123 ≠ c.toNat := neNumeral h24
  have n25 : 125 ≠ c.toNat := neNumeral h25
  have n26 : 124 ≠ c.toNat := neNumeral h26
  have n27 : 94 ≠ c.toNat := neNumeral h27
  have n28 : 36 ≠ c.toNat := neNumeral h28
  have n29 : 45 ≠ c.toNat := neNumeral h29
  have n30 : 47 ≠ c.toNat := neNumeral h30
  have punctuation : escapedPunctuation.contains c = false := by
    simp [escapedPunctuation,ne_comm,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30]
  have assertChars : ['A','z','Z','G'].contains c = false := by
    simp [ne_comm,h11,h12,h13,h14]
  have model := RegexSourceLanguage.escape.eq_12 inClass c h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [punctuation, Bool.false_eq_true, ite_false, assertChars, Bool.and_false] at model
  go [n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22,n23,n24,n25,n26,n27,n28,n29,n30,hc]
  by_cases lower : 49 ≤ c.toNat
  · have lowerC : '1' ≤ c := (Char.le_def.trans UInt32.le_iff_toNat_le).mpr lower
    go [lower,hc]
    by_cases upper : c.toNat ≤ 57
    · have upperC : c ≤ '9' := (Char.le_def.trans UInt32.le_iff_toNat_le).mpr upper
      have out : escapeOutput mode inClass c lo hi = refusedEscape .backreference c lo hi := by
        simp [escapeOutput,model,lowerC,upperC]
      rw [out]
      go [upper,hc]
      apply Within.widen (fuel := 3) (by decide)
      apply backrefTail ok _ _ c lo hi
      · simpa [parserOwner,configOwner,configRef,Store.set] using owner
      · simpa [Store.set] using hs
      · simp [retired,Store.set,f25,f30,f35]
    · have upperC : ¬ c ≤ '9' := fun h => upper ((Char.le_def.trans UInt32.le_iff_toNat_le).mp h)
      have out : escapeOutput mode inClass c lo hi = refusedEscape .unknownEscape c lo hi := by
        simp [escapeOutput,model,upperC]
      rw [out]
      go [upper,hc]
      apply Within.widen (fuel := 8) (by decide)
      apply unknownTail ok _ _ c lo hi
      · simpa [parserOwner,configOwner,configRef,Store.set] using owner
      · simpa [Store.set] using hc
      · simpa [Store.set] using hs
      · simp [retired,Store.set,f25,f30,f35]
  · have lowerC : ¬ '1' ≤ c := fun h => lower ((Char.le_def.trans UInt32.le_iff_toNat_le).mp h)
    have out : escapeOutput mode inClass c lo hi = refusedEscape .unknownEscape c lo hi := by
      simp [escapeOutput,model,lowerC]
    rw [out]
    go [lower,hc]
    apply Within.widen (fuel := 8) (by decide)
    apply unknownTail ok _ _ c lo hi
    · simpa [parserOwner,configOwner,configRef,Store.set] using owner
    · simpa [Store.set] using hc
    · simpa [Store.set] using hs
    · simp [retired,Store.set,f25,f30,f35]

end RegexRel.OneReader.EscapeLiteral
