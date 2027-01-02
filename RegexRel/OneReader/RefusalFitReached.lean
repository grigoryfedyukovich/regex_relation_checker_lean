import RegexRel.OneReader.RefusalFitInstalled
import RegexRel.OneReader.RefusalFitPacketSource
import RegexRel.OneReader.RankFrontier

/-! Eliminate both refusal report obligations on the recorded historical
packets. The answer and full caller Store follow from the selected report
bodies and the scoped external contracts. -/
namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ValueMemory ParserOuter
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000

def RefusalName (n : String) : Prop := n = "unsupported_report" ∨ n = "build_refusal_report"

theorem reached_exact (obs : Bool) (a : ClosedRegistry.Invocation) (w : World)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val)
    {address journal} (ext : ReportE3 a.setup address journal) (allocation : AllocationFit address)
    (gates : ReportGates a.setup) (select : refusalGate a.setup.pin a.setup.img = true)
    (source : PacketSource w cfg form rt enc a.command.portal)
    (metadataFit : ReportBackendMetadata.Fits rt enc) (runtime : ReportAssumptionsAdapter.RuntimeFits rt enc cfg.settings)
    (depth : 4 ≤ a.depth) {r : CallRecord} (reached : r ∈ a.reached w) (refusal : RefusalName r.name) :
    r.Exact ((machineFor (a.rooted w).setup obs).eval a.depth a.command.portal.core) := by
  let root := (a.rooted w).setup
  have library : ReportE3 root address journal :=
    ⟨ext.toOwned,ext.clone,ext.millis,ext.zero,ext.drop,ext.messageTag,
      ext.assumptionsAlign,ext.assumptionsSize,ext.assumptionsOutside,ext.assumptionsDrop⟩
  have tree : ReportGates root := ⟨gates.children,gates.alphabet,gates.fuel⟩
  have body : refusalGate root.pin root.img = true := select
  have words : ReportAssumptions.WordFit cfg.settings := ReportAssumptionsAdapter.native_word_fit cfg
  have old := a.recorded w reached
  change w.call r.name r.args r.caller = some (r.result,r.returned) at old
  change ((machineFor root obs).eval a.depth a.command.portal.core).call r.name r.args r.caller = _
  rcases refusal with selected|selected
  · rw [selected] at old ⊢
    obtain ⟨q,label,e,owner,backend,parse,args,borrow,fit,out⟩ := source.unsupported old
    rw [packet_config] at borrow
    obtain ⟨d,fuel⟩ := Nat.exists_eq_add_of_le (show 3 ≤ a.depth from by omega)
    rw [fuel,Nat.add_comm 3,args,out]
    exact unsupported_call root obs a.command.portal d library allocation tree body rt enc metadataFit cfg.settings
      q label e _ _ _ r.caller borrow (packet_tail_inert cfg form) parse fit runtime words
  · rw [selected] at old ⊢
    obtain ⟨q,input,owner,backend,same,args,borrow,fit,out⟩ := source.build old
    rw [packet_config,← same] at borrow
    have cfgWord : ReportAssumptions.WordFit input.config := same.symm ▸ words
    have callRuntime : ReportAssumptionsAdapter.RuntimeFits rt enc input.config := same.symm ▸ runtime
    obtain ⟨d,fuel⟩ := Nat.exists_eq_add_of_le depth
    rw [fuel,Nat.add_comm 4,args,out]
    exact build_call root obs a.command.portal d library allocation tree body rt enc metadataFit input q _ _ _ r.caller
      borrow (packet_tail_inert cfg form) fit callRuntime cfgWord

def ReducedRemaining (a : ClosedRegistry.Invocation) (w : World) : Prop :=
  ∀ r ∈ a.reached w, r.name ∈ a.command.portal.unresolved → ¬ RefusalName r.name →
    r.Exact (a.rooted w).evaluator

def ReducedPending (a : ClosedRegistry.Invocation) (w : World) : Prop :=
  ∀ r ∈ a.reached w, r.name ∈ a.command.portal.unresolved → ¬ LiveRelation.AbsentCall a r → ¬ RefusalName r.name →
    r.Exact (LiveRelation.evaluator (a.rooted w))

theorem remaining_iff (a : ClosedRegistry.Invocation) (w : World)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val)
    {address journal} (ext : ReportE3 a.setup address journal) (allocation : AllocationFit address)
    (gates : ReportGates a.setup) (select : refusalGate a.setup.pin a.setup.img = true)
    (source : PacketSource w cfg form rt enc a.command.portal)
    (metadataFit : ReportBackendMetadata.Fits rt enc) (runtime : ReportAssumptionsAdapter.RuntimeFits rt enc cfg.settings)
    (depth : 4 ≤ a.depth) :
    a.remaining w ↔ ReducedRemaining a w := by
  rw [a.remaining_iff w]
  refine ⟨fun complete r member entry _ => complete r member entry,?_⟩
  intro reduced r member entry
  by_cases known : RefusalName r.name
  · exact reached_exact false a w cfg form rt enc ext allocation gates select source metadataFit runtime depth member known
  · exact reduced r member entry known

theorem pending_iff (a : ClosedRegistry.Invocation) (w : World)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val)
    {address journal} (ext : ReportE3 a.setup address journal) (allocation : AllocationFit address)
    (gates : ReportGates a.setup) (select : refusalGate a.setup.pin a.setup.img = true)
    (source : PacketSource w cfg form rt enc a.command.portal)
    (metadataFit : ReportBackendMetadata.Fits rt enc) (runtime : ReportAssumptionsAdapter.RuntimeFits rt enc cfg.settings)
    (depth : 4 ≤ a.depth) :
    LiveRelation.pending a w ↔ ReducedPending a w := by
  rw [a.pending_iff w]
  refine ⟨fun complete r member entry absent _ => complete r member entry absent,?_⟩
  intro reduced r member entry absent
  by_cases known : RefusalName r.name
  · exact reached_exact true a w cfg form rt enc ext allocation gates select source metadataFit runtime depth member known
  · exact reduced r member entry absent known

end RegexRel.OneReader.RefusalFit
