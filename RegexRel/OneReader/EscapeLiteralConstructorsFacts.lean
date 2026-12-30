import RegexRel.OneReader.EscapeLiteralConstructorBasicFacts

namespace RegexRel.OneReader.EscapeLiteral.ConstructorWorld
open EscapeLiteralCode
open RustCharsetPrimitives
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,boxWorld,boxName,slot,boxed,backing,blank,
      charCast,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem word_exact {img : Array String} (cap : asciiWordCheck img = true)
    (intr : intervalNewCheck img = true) (norm : AlphabetUniverse.check img = true) :
    runWord img = some (CharSets.charset word) := by
  have ran : Within (boxWorld img 4) asciiWordCode 10 0 blank
      (fun t => t 0 = CharSets.charset word ∧ t slot = .released) := by
    refine Within.back rfl (by decide) rfl ?_
    go [interval_exact intr]
    go [interval_exact intr]
    go [interval_exact intr]
    go [interval_exact intr]
    refine Within.back rfl (by decide) rfl ?_
    refine Within.back rfl (by decide) rfl ?_
    refine Within.back rfl (by decide) rfl ?_
    have normalized : runNormalize img (.node "slice" [CharSets.interval ⟨48,57⟩,CharSets.interval ⟨65,90⟩,CharSets.interval ⟨95,95⟩,CharSets.interval ⟨97,122⟩]) =
      some (CharSets.charset word,.released) := normalize_word_exact norm
    go [normalized]
    refine Within.done rfl rfl rfl ?_
    exact ⟨rfl,rfl⟩
  obtain ⟨t,⟨value,freed⟩,done⟩ := ran
  unfold runWord
  rw [cap,show oneGate img = true from intr,norm,asciiWordLowered cap]
  simp [guard,done,value,freed]

theorem space_exact {img : Array String} (cap : asciiSpaceCheck img = true)
    (intr : intervalNewCheck img = true) (norm : AlphabetUniverse.check img = true) :
    runSpace img = some (CharSets.charset space) := by
  have ran : Within (boxWorld img 2) asciiSpaceCode 8 0 blank
      (fun t => t 0 = CharSets.charset space ∧ t slot = .released) := by
    refine Within.back rfl (by decide) rfl ?_
    go [interval_exact intr]
    go [interval_exact intr]
    refine Within.back rfl (by decide) rfl ?_
    refine Within.back rfl (by decide) rfl ?_
    refine Within.back rfl (by decide) rfl ?_
    have normalized : runNormalize img (.node "slice" [CharSets.interval ⟨9,13⟩,CharSets.interval ⟨32,32⟩]) =
      some (CharSets.charset space,.released) := normalize_space_exact norm
    go [normalized]
    refine Within.done rfl rfl rfl ?_
    exact ⟨rfl,rfl⟩
  obtain ⟨t,⟨value,freed⟩,done⟩ := ran
  unfold runSpace
  rw [cap,show oneGate img = true from intr,norm,asciiSpaceLowered cap]
  simp [guard,done,value,freed]

end RegexRel.OneReader.EscapeLiteral.ConstructorWorld
