import RegexRel.OneReader.MatchFinalWorldExtension
import RegexRel.OneReader.MatchClosedParseRefusal
import RegexRel.OneReader.MatchClosedRefusals
import RegexRel.OneReader.MatchCheckedEntry
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError)
open MatchSource (Samples)
open MatchCheckedEntry
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

theorem entered_noWorker (s : Store) (pat input cfg : Val) :
    (entered s pat input cfg).set 94 MatchParserRefusal.noWorker = entered s pat input cfg := by
  funext k
  by_cases h : k = 94
  · subst k; exact (by simp [Store.set,entered,entryFrame,seed])
  · simp [Store.set,h]

theorem finalPublicParseRefusal {img : Array String} {cfg : NativeConfig}
    (gate : FullMatchGates img) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (e : FrontendError)
    (refused : SourceMatch.Guarded.parse cfg pattern = .error e)
    (samples : Samples) (form : ConfigForm) (s : Store) (r : Runtime) (enc : Value → Val)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build : Nat) (fits : parse < 2^128) :
    ∃ pb fuel obs,
      obs.result = MatchParserRefusal.expected r enc cfg parse e ∧
      obs.callerDrops = s 73 ∧ obs.worker = MatchParserRefusal.noWorker ∧
      ∀ k, runPublic img (finalWorld img samples pb cfg form r enc parse build 0 0 0 0 0 0 0)
        s (.str pattern) (.str input) (form.packet cfg) (fuel+k) = some obs := by
  let t := entered s (.str pattern) (.str input) (form.packet cfg)
  have owner : t 71 = graphWorkerBackend := (promotion_seed s _ _ _).1
  obtain ⟨pb,proved⟩ := closedParseRefusal gate.parser gate.errorLeaves gate.unsupported samples cfg form r enc
    parse build 0 0 0 0 0 fits t owner texts scope pattern input member e refused
  have seedEq : t.set 94 MatchParserRefusal.noWorker = t := entered_noWorker s _ _ _
  rw [seedEq] at proved
  let w := finalWorld img samples pb cfg form r enc parse build 0 0 0 0 0 0 0
  have live := finalWorld_returns gate samples pb cfg form r enc runtime parse build 0 0 0 0 0 0 0 proved
  obtain ⟨fuel,out,post,ran⟩ := returns_public gate.caller gate.promoted w s (.str pattern) (.str input)
    (form.packet cfg) _ live
  have log : t 73 = s 73 := (promotion_seed s _ _ _).2.2.1
  simp only [Prod.mk.injEq] at post
  exact ⟨pb,fuel,observe out,post.1.1,post.1.2.trans log,post.2,ran⟩

theorem finalPublicSizeRefusal {img : Array String} {cfg : NativeConfig} {tree : Parsed}
    (gate : FullMatchGates img) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (why : Refusal) (refused : required tree.expr cfg.cap.toNat = .error why)
    (samples : Samples) (form : ConfigForm) (s : Store) (r : Runtime) (enc : Value → Val)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (parse build : Nat) (fits : parse < 2^128) :
    ∃ pb fuel obs, obs.result = .node "Ok" [MatchSizeRefusal.reportValue r enc cfg why parse] ∧
      obs.callerDrops = MatchRoute.record (s 73) 6 (ParserGroup.modelValue tree.expr) ∧
      obs.reportDrops = BuildRefusal.expectedLog r enc ∧ obs.worker = MatchParserRefusal.noWorker ∧
      ∀ k, runPublic img (finalWorld img samples pb cfg form r enc parse build (2*sizeOf tree.expr+2) 0 0 0 0 0 0)
        s (.str pattern) (.str input) (form.packet cfg) (fuel+k) = some obs := by
  let t := entered s (.str pattern) (.str input) (form.packet cfg)
  have owner : t 71 = graphWorkerBackend := (promotion_seed s _ _ _).1
  obtain ⟨pb,proved⟩ := closedSizeRefusal gate.caller gate.parser gate.size gate.refusal texts scope member
    parsed why refused form t input samples r enc parse build 0 0 0 0 fits owner
  have seedEq : t.set 94 MatchParserRefusal.noWorker = t := entered_noWorker s _ _ _
  rw [seedEq] at proved
  let sf := 2*sizeOf tree.expr+2
  let w := finalWorld img samples pb cfg form r enc parse build sf 0 0 0 0 0 0
  have live := finalWorld_returns gate samples pb cfg form r enc runtime parse build sf 0 0 0 0 0 0 proved
  obtain ⟨fuel,out,post,ran⟩ := returns_public gate.caller gate.promoted w s (.str pattern) (.str input)
    (form.packet cfg) _ live
  have log : t 73 = s 73 := (promotion_seed s _ _ _).2.2.1
  refine ⟨pb,fuel,observe out,post.1,?_,post.2.2.2.1,post.2.2.2.2,ran⟩
  exact post.2.2.1.trans (congrArg (fun x => MatchRoute.record x 6 (ParserGroup.modelValue tree.expr)) log)

theorem finalPublicTimeout {img : Array String} {cfg : NativeConfig} {tree : Parsed} {n : Nat}
    (gate : FullMatchGates img) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n)
    (samples : Samples) (form : ConfigForm) (s : Store) (r : Runtime) (enc : Value → Val)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc cfg.settings)
    (extra parse build : Nat) (fits : parse+build < 2^128)
    (timeout : SourceMatch.Guarded.remaining cfg build = none) :
    ∃ pb g fuel obs, SourceMatch.Build.run (ArenaPlan.reserve tree) tree = some g ∧
      obs.result = .node "Ok" [MatchSizeRefusal.timeoutReportValue r enc cfg n parse build] ∧
      obs.callerDrops = MatchRoute.record (MatchRoute.record (s 73) 37 (BuilderEntry.encodeNfa g))
        6 (ParserGroup.modelValue tree.expr) ∧ obs.reportDrops = BuildRefusal.expectedLog r enc ∧
      obs.worker = MatchParserRefusal.noWorker ∧
      ∀ k, runPublic img (finalWorld img samples pb cfg form r enc parse build (2*sizeOf tree.expr+2)
        (bodyFuel tree.expr).1 (bodyFuel tree.expr).2 (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth
        (3+extra) 0 0) s (.str pattern) (.str input) (form.packet cfg) (fuel+k) = some obs := by
  let t := entered s (.str pattern) (.str input) (form.packet cfg)
  have owner : t 71 = graphWorkerBackend := (promotion_seed s _ _ _).1
  obtain ⟨pb,g,built,proved⟩ := closedTimeout gate.caller gate.parser gate.size gate.builderEntry gate.builderBody
    gate.budget gate.refusal texts scope member parsed sized form t input samples r enc extra parse build fits timeout owner
  have seedEq : t.set 94 MatchParserRefusal.noWorker = t := entered_noWorker s _ _ _
  rw [seedEq] at proved
  let sf := 2*sizeOf tree.expr+2
  let B := (bodyFuel tree.expr).1
  let R := (bodyFuel tree.expr).2
  let d := (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth
  let bf := 3+extra
  let w := finalWorld img samples pb cfg form r enc parse build sf B R d bf 0 0
  have live := finalWorld_returns gate samples pb cfg form r enc runtime parse build sf B R d bf 0 0 proved
  obtain ⟨fuel,out,post,ran⟩ := returns_public gate.caller gate.promoted w s (.str pattern) (.str input)
    (form.packet cfg) _ live
  have log : t 73 = s 73 := (promotion_seed s _ _ _).2.2.1
  refine ⟨pb,g,fuel,observe out,built,post.1,?_,post.2.2.2.2.1,post.2.2.2.2.2,ran⟩
  exact post.2.2.2.1.trans (congrArg (fun x => MatchRoute.record (MatchRoute.record x 37 (BuilderEntry.encodeNfa g))
    6 (ParserGroup.modelValue tree.expr)) log)
end RegexRel.OneReader.MatchSizeBuilderCalls
