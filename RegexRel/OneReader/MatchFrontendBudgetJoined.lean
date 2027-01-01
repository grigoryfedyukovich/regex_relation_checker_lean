import RegexRel.OneReader.MatchFrontendBudgetPath
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]
def budgetPrefixRun (img : Array String) (e : MatchRoute.Calls) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (sf B R d bf : Nat)
    (s : Store) (pattern input : String) (backend : Val) (pcs : List Nat) : Option Store := do
  guard (MatchRoute.check img)
  let code ← compile MatchRoute.coreText
  follow (installBudget (frontendWorld e img pb cfg form sf B R d bf) img cfg form) code pcs
    (callerInitial s cfg form pattern input backend)

theorem canonicalBudgetPrefix {img : Array String} {cfg : NativeConfig} {pattern : String}
    {tree : Parsed} {n : Nat} (callerGate : MatchRoute.check img = true) (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (entryGate : BuilderEntry.check img = true)
    (builderGate : repeatGate img = true) (budgetGate : RemainingBudget.admitted img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (e : MatchRoute.Calls) (form : ConfigForm) (s : Store) (input : String) (backend : Val)
    (extra ms : Nat) (buildClock : e.buildTime = .nat ms) (width : ms < 2^128) :
    ∃ pb, budgetPrefixRun img e pb cfg form (2*sizeOf tree.expr+2) (bodyFuel tree.expr).1 (bodyFuel tree.expr).2
      (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra) s pattern input backend
        [0,1,2,5,12,13,15,17,18,19,21,if (SourceMatch.Guarded.remaining cfg ms).isSome then 22 else 23] =
        (SourceMatch.Build.run (ArenaPlan.reserve tree) tree).map
          (fun g => afterBudget (builderAfter (builtBefore e s cfg form pattern input backend tree n)
            (BuilderEntry.encodeNfa g)) cfg form ms) := by
  obtain ⟨pb,hp⟩ := canonicalBuiltPrefix callerGate parserGate sizeGate entryGate builderGate texts scope member parsed sized
    e form s input backend extra
  refine ⟨pb,?_⟩
  let w := frontendWorld e img pb cfg form (2*sizeOf tree.expr+2) (bodyFuel tree.expr).1 (bodyFuel tree.expr).2
    (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra)
  let v := installBudget w img cfg form
  let t := callerInitial s cfg form pattern input backend
  have compiled := callerGate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at compiled
  unfold prefixRun at hp
  rw [callerGate,compiled.2.1] at hp
  change follow w MatchRoute.coreCode [0,1,2,5,12,13,15,17,18] t = _ at hp
  unfold budgetPrefixRun
  rw [callerGate,compiled.2.1]
  change follow v MatchRoute.coreCode ([0,1,2,5,12,13,15,17] ++ 18::[19,21,
    if (SourceMatch.Guarded.remaining cfg ms).isSome then 22 else 23]) t = _
  rw [follow_splice]
  simp only [List.cons_append,List.nil_append]
  change (follow (installBudget w img cfg form) MatchRoute.coreCode [0,1,2,5,12,13,15,17,18] t).bind _ = _
  rw [budget_independent_prefix,hp]
  cases built : SourceMatch.Build.run (ArenaPlan.reserve tree) tree with
  | none => rfl
  | some g =>
    let u := builderAfter (builtBefore e s cfg form pattern input backend tree n) (BuilderEntry.encodeNfa g)
    have r : u 3 = .ref 70 [] := by
      simp [u,builderAfter,builderFrame,builtBefore,afterSize,requiredAfter,requiredFrame,beforeSize,sizeStart,timedAt,acceptedAt,parsedAt,started,callerInitial,MatchRoute.initial]
    have c : u 70 = form.packet cfg := by
      simp [u,builderAfter,builderFrame,builtBefore,afterSize,requiredAfter,requiredFrame,beforeSize,sizeStart,timedAt,acceptedAt,parsedAt,started,callerInitial,MatchRoute.initial]
    have clock : w.call "Instant::elapsed" [.ref 36 []] (buildElapsedFrame u) =
        some (.nat ms,buildElapsedFrame u) := by simp [w,frontendWorld,install,installReportParser,MatchRoute.world,buildClock]
    exact budgetSuffix form ms r c clock budgetGate width rfl rfl

end RegexRel.OneReader.MatchSizeBuilderCalls
