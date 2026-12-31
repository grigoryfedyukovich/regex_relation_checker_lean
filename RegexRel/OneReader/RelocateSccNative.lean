import RegexRel.OneReader.RelocateSccRun
import RegexRel.OneReader.ParserAtomNextReportCall
import RegexRel.OneReader.ParserAtomNextPublicScope

/-! Instantiate the relocated SCC on either public parser configuration
using the existing checked atom layer and source request bounds. -/
namespace RegexRel.OneReader.Relocate
open RustParserStream
open ParserOuter (ConfigForm nativeParserCfg form_nativeCfg)
open MatchRelG3RawNfa (NativeConfig)
open ParserGroup (Owner)
set_option maxRecDepth 20000

theorem form_repeat_limit (cfg : NativeConfig) (form : ConfigForm) :
    sub (form.packet cfg) [3] = some (.nat cfg.policy.maxRepeat) := by
  rw [← form_nativeCfg]
  rfl

theorem form_config_solid (cfg : NativeConfig) (form : ConfigForm) : solid (form.packet cfg) = true := by
  rw [← form_nativeCfg]
  have alphabet := (ParserGroup.nativePolicy_fields cfg).1
  cases form <;> simp [nativeParserCfg,ParserAtomLeaves.leafCfg,ClassParser.cfgValue,ConfigForm.tail,alphabet,
    solid,solidList] <;> cases cfg.alphabet <;> rfl

theorem tokenSccSchedule_native {img : Array String} (gate : ParserGroup.sccCheck img = true)
    (cfg : NativeConfig) (form : ConfigForm) (input : String)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) (depth : Nat) :
    ∃ schedule, TokenSccSchedule img cfg.policy input (form.packet cfg) depth schedule := by
  have phase := gate
  simp only [ParserGroup.sccCheck,Bool.and_eq_true] at phase
  have atom : ParserGroup.SccAtomWithAlt img cfg.policy input (form.packet cfg) := by
    rw [← form_nativeCfg]
    exact ParserGroup.sccAtomWithAlt_checked phase.2 cfg.policy input
      (.nat cfg.cap.toNat) (.nat cfg.deadline.toNat) (.nat cfg.policy.maxRepeat) (form.tail cfg) len scalarFits bytes
  have word := (ParserGroup.nativePolicy_fields cfg).2.2.2
  have clen : input.toList.length < Decimal.bound := by unfold Decimal.bound; omega
  exact tokenSccSchedule_exists gate cfg.policy word input (form.packet cfg) atom len clen bytes depth

theorem tokenSccSchedule_scoped {img : Array String} (gate : ParserGroup.sccCheck img = true)
    (cfg : NativeConfig) (form : ConfigForm) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (input : String) (member : input ∈ texts) (depth : Nat) :
    ∃ schedule, TokenSccSchedule img cfg.policy input (form.packet cfg) depth schedule := by
  obtain ⟨entries,scalar,bytes⟩ := ParserGroup.nativeParserScopeFits cfg texts scope input member
  exact tokenSccSchedule_native gate cfg form input entries scalar bytes depth

end RegexRel.OneReader.Relocate
