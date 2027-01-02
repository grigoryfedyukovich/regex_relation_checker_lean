import RegexRel.OneReader.RefusalFitRoot
import RegexRel.OneReader.RefusalFitMatchSource

namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ValueMemory ParserOuter
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

/-- A report-specific view of the records produced by the reference world.
The source adapter witnesses the original packet and exact result before
the installed evaluator is replayed. -/
structure PacketSource (w : World) (cfg : NativeConfig) (form : ConfigForm)
    (rt : Runtime) (enc : Value → Val) (p : Portal) : Prop where
  unsupported : ∀ {args s t v}, w.call "unsupported_report" args s = some (v,t) →
    ∃ q label e owner backend parse,
      args = unsupportedArgs q label e owner backend parse ∧
      s owner = form.packet cfg ∧ parse < 2^128 ∧
      (v,t) = (UnsupportedReport.expected rt enc (.node q []) label e cfg.settings parse,s)
  build : ∀ {args s t v}, w.call "build_refusal_report" args s = some (v,t) →
    ∃ (q : String) (input : BuildRefusal.Input) (owner : Nat) (backend : Val),
      input.config = cfg.settings ∧ args = buildArgs q input owner backend ∧
      s owner = form.packet cfg ∧ input.parseElapsed+input.buildElapsed < 2^128 ∧
      (v,t) = (refusalReportValue rt enc (.node q []) input (.node "Some" [.str input.label]) (.node "None" []),
        s.set (refusalDestination p) (BuildRefusal.expectedLog rt enc))

theorem packet_config (c : NativeConfig) (f : ConfigForm) :
    f.packet c = reportConfig c.settings (f.tail c) := by
  rw [← form_nativeCfg]
  unfold nativeParserCfg reportConfig ParserAtomLeaves.leafCfg MatchRelG3RawNfa.NativeConfig.settings MatchJSON.settings
  cases c.policy.alphabet <;> rfl

theorem packet_tail_inert (c : NativeConfig) (f : ConfigForm) (k : Nat) :
    (f.tail c).map (ClosedStack.push k) = f.tail c := by cases f <;> rfl

end RegexRel.OneReader.RefusalFit
