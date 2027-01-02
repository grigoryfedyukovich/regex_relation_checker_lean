import RegexRel.OneReader.RefusalFitPacketSource
import RegexRel.OneReader.ClosedCanonicalMatch

namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ParserOuter MatchSizeBuilderCalls
open MatchRelA4BaseReport (Runtime Value)
open MatchRelG3RawNfa (NativeConfig)
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

theorem match_packet_source (img : Array String) (c : NativeConfig) (f : ConfigForm)
    (time : SourceMatch.Public.Time) (budget : PublicVMPlan) (check : nativeStrictMatchCheck img = true) :
    PacketSource (matchReference img c f time budget) c f (nativeRuntime c) nativeOpaque .membership := by
  have all := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1
  have body := fullMatchGates_of_check all.1
  have metadataGate := ReportBackendMetadata.gates all.2
  have fit := ReportBackendMetadata.native_fits c.settings nativeOpaque rfl
  have runtime := ReportAssumptionsAdapter.native_runtime_fit c.settings .automata .forward nativeOpaque (fun _ => rfl)
  constructor
  · intro args s t v ran
    obtain ⟨e,parse,packet,config,width,out⟩ := matched_unsupported (base := matchReference img c f time budget)
      ⟨body.unsupported,body.assumptions,metadataGate⟩ fit runtime ran
    exact ⟨"Match","regex",e,70,matchReceiver,parse,packet,config,width,out⟩
  · intro args s t v ran
    obtain ⟨input,same,packet,config,width,out⟩ := matched_build (base := matchReference img c f time budget)
      body.refusal body.assumptions metadataGate fit runtime ran
    exact ⟨"Match",input,70,matchReceiver,same,packet,config,width,out⟩

end RegexRel.OneReader.RefusalFit
