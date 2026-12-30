import RegexRel.OneReader.EscapeLiteralNormalize

namespace RegexRel.OneReader.EscapeLiteral.ConstructorWorld
open EscapeLiteralCode
open RustCharsetPrimitives
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,boxWorld,boxName,slot,boxed,backing,blank,
      charCast,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem singleton_exact {img : Array String} (cap : singletonCheck img = true)
    (intr : intervalNewCheck img = true) (c : Char) :
    runSingleton img c = some (CharSets.charset (singleton (RustDebugChar.ofChar c))) := by
  have ran : Within (boxWorld img 1) singletonCode 6 0 (blank.set 1 (.char c))
      (fun t => t 0 = CharSets.charset (singleton (RustDebugChar.ofChar c)) ∧ t slot = .released) := by
    go []
    go [interval_exact intr]
    refine Within.back rfl (by decide) rfl ?_
    refine Within.back rfl (by decide) rfl ?_
    refine Within.back rfl (by decide) rfl ?_
    refine Within.done rfl rfl rfl ?_
    exact ⟨rfl,rfl⟩
  obtain ⟨t,⟨value,freed⟩,done⟩ := ran
  unfold runSingleton
  rw [cap,show oneGate img = true from intr,singletonLowered cap]
  simp [guard,done,value,freed] <;> rfl

theorem modelRange (lo hi : Char) (h : lo.toNat ≤ hi.toNat) :
    checkedRange (RustDebugChar.ofChar lo) (RustDebugChar.ofChar hi) =
      some [⟨lo.toNat,hi.toNat⟩] := by
  simp [checkedRange,range,RustDebugChar.ofChar,h,RustCharsetNormalize.normalizeIntervals,
    RustCharsetNormalize.sortIntervals,RustCharsetNormalize.pushMerged]

theorem modelRange_none (lo hi : Char) (h : ¬lo.toNat ≤ hi.toNat) :
    checkedRange (RustDebugChar.ofChar lo) (RustDebugChar.ofChar hi) = none := by
  simp [checkedRange,RustDebugChar.ofChar,h]

theorem orderedInterval_exact {img : Array String} (cap : fromIntervalCheck img = true)
    (intr : intervalNewCheck img = true) (norm : AlphabetUniverse.check img = true)
    (lo hi : Char) (h : lo.toNat ≤ hi.toNat) :
    runFromInterval img lo hi = some (CharSets.charset [⟨lo.toNat,hi.toNat⟩]) := by
  have ran : Within (boxWorld img 1) fromIntervalCode 7 0 ((blank.set 1 (.char lo)).set 2 (.char hi))
      (fun t => t 0 = CharSets.charset [⟨lo.toNat,hi.toNat⟩] ∧ t slot = .released) := by
    go []
    go [interval_exact intr,h]
    refine Within.back rfl (by decide) rfl ?_
    refine Within.back rfl (by decide) rfl ?_
    refine Within.back rfl (by decide) rfl ?_
    have normalized : runNormalize img (.node "slice" [CharSets.interval ⟨lo.toNat,hi.toNat⟩]) =
        some (CharSets.charset [⟨lo.toNat,hi.toNat⟩],.released) := normalize_single_exact norm _
    go [normalized]
    refine Within.done rfl rfl rfl ?_
    exact ⟨rfl,rfl⟩
  obtain ⟨t,⟨value,freed⟩,done⟩ := ran
  unfold runFromInterval
  rw [cap,show oneGate img = true from intr,norm,fromIntervalLowered cap]
  simp [guard,done,value,freed] <;> rfl

theorem reversedInterval_refused {img : Array String} (cap : fromIntervalCheck img = true)
    (intr : intervalNewCheck img = true) (norm : AlphabetUniverse.check img = true)
    (lo hi : Char) (h : ¬lo.toNat ≤ hi.toNat) :
    runFromInterval img lo hi = none := by
  let f := (blank.set 1 (.char lo)).set 2 (.char hi)
  let entered := (f.set slot (backing 1)).set 4 (boxed 1)
  let bb0 := fromIntervalCode[0]?.getD ⟨[],.ret⟩
  let bb1 := fromIntervalCode[1]?.getD ⟨[],.ret⟩
  have firstStep : advance (boxWorld img 1) bb0 f = some (1,entered) := rfl
  have first : run (boxWorld img 1) fromIntervalCode 7 0 f =
      run (boxWorld img 1) fromIntervalCode 6 1 entered :=
    PushMerged.advanceRun (pc := 0) (k := 6) rfl (by decide) firstStep
  have failed : advance (boxWorld img 1) bb1 entered = none := by
    simp [bb1,fromIntervalCode,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,boxWorld,boxName,slot,boxed,backing,blank,
      charCast,interval_exact intr,h,entered,f]
  have fail : run (boxWorld img 1) fromIntervalCode 6 1 entered = none := by
    have atPc : fromIntervalCode[1]? = some bb1 := rfl
    have live : bb1.last ≠ .ret := by decide
    unfold advance at failed
    cases hassign : assignAll (boxWorld img 1) entered bb1.body with
    | none =>
      rw [run,atPc]
      simp [hassign]
    | some t =>
      simp only [hassign,Option.bind_some] at failed
      rw [run,atPc]
      simp [hassign,live,failed]
  unfold runFromInterval
  rw [cap,show oneGate img = true from intr,norm,fromIntervalLowered cap]
  simp only [guard,Bool.and_self,↓reduceIte,Option.bind_some]
  change (run (boxWorld img 1) fromIntervalCode 7 0 f).bind _ = none
  rw [first,fail]
  rfl

theorem fromInterval_exact {img : Array String} (cap : fromIntervalCheck img = true)
    (intr : intervalNewCheck img = true) (norm : AlphabetUniverse.check img = true)
    (lo hi : Char) :
    runFromInterval img lo hi =
      (checkedRange (RustDebugChar.ofChar lo) (RustDebugChar.ofChar hi)).map CharSets.charset := by
  by_cases h : lo.toNat ≤ hi.toNat
  · rw [modelRange lo hi h,orderedInterval_exact cap intr norm lo hi h]; rfl
  · rw [modelRange_none lo hi h,reversedInterval_refused cap intr norm lo hi h]; rfl

theorem digits_exact {img : Array String} (cap : asciiDigitsCheck img = true)
    (dep : fromIntervalCheck img = true) (intr : intervalNewCheck img = true)
    (norm : AlphabetUniverse.check img = true) :
    runDigits img = some (CharSets.charset RustCharsetPrimitives.digits) := by
  have ran : Within (digitWorld img) asciiDigitsCode 2 0 blank
      (fun t => t 0 = CharSets.charset RustCharsetPrimitives.digits) := by
    refine Within.back rfl (by decide) (by
      simp [advance,assignAll,End.next,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        digitWorld,orderedInterval_exact dep intr norm '0' '9' (by decide)]
      <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_
    refine Within.done rfl rfl rfl ?_
    simp [Store.set,RustCharsetPrimitives.digits,RustCharsetPrimitives.digitsRaw,
      RustCharsetNormalize.normalizeIntervals,RustCharsetNormalize.sortIntervals,
      RustCharsetNormalize.pushMerged]
  obtain ⟨t,out,done⟩ := ran
  unfold runDigits
  rw [cap,dep,show oneGate img = true from intr,norm,asciiDigitsLowered cap]
  simp [guard,done,out]

end RegexRel.OneReader.EscapeLiteral.ConstructorWorld
