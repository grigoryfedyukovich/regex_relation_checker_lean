import RegexRel.OneReader.RefusalFitAssumptionsCalls
import RegexRel.OneReader.RefusalFitReportValues
import RegexRel.OneReader.ReportBackendMetadata
import RegexRel.OneReader.ReportAssumptionsNative

namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ClosedImage ValueMemory
open MatchRelA4BaseReport (Runtime Value)
open MatchJSON (Settings)

set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false

structure ReportGates (cfg : Setup) : Prop where
  children : descendantsGate cfg.pin cfg.img = true
  alphabet : alphabetGate cfg.img = true
  fuel : 29 ≤ cfg.fuel

theorem duration_call (cfg : Setup) (obs : Bool) (d : Nat) {address journal}
    (ext : ReportE3 cfg address journal) {ctx : String} (context : ctx = "unsupported_report" ∨ ctx = "base_report")
    (s : Store) (i n : Nat) (held : s i = .nat n) :
    (inside cfg obs d ctx).call "Duration::as_millis" [.ref i []] s = some (.nat n,s) := by
  obtain rfl|rfl := context
  all_goals
    rw [external_unobserved cfg obs d (n := "Duration::as_millis") (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ext.millis _ s i n (by simp) held

theorem toOwned_call (cfg : Setup) (obs : Bool) (d : Nat) {address journal}
    (ext : ReportE3 cfg address journal) {ctx : String}
    (context : ctx = "unsupported_report" ∨ ctx = "build_refusal_report" ∨ ctx = "base_report")
    (s : Store) (text : String) :
    (inside cfg obs d ctx).call "<str as ToOwned>::to_owned" [.str text] s = some (.str text,s) := by
  rcases context with rfl|rfl|rfl
  · rw [external_unobserved cfg obs d (n := "<str as ToOwned>::to_owned") (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ext.toOwned _ text s (.inl rfl)
  · rw [ordinary_external cfg obs "build_refusal_report" (n := "<str as ToOwned>::to_owned")
      (by decide) (by decide)]
    change (cfg.services.world (.direct "build_refusal_report")).call "<str as ToOwned>::to_owned" [.str text] s = _
    exact ext.toOwned _ text s (.inr (.inl rfl))
  · rw [external_unobserved cfg obs d (n := "<str as ToOwned>::to_owned") (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ext.toOwned _ text s (.inr (.inr rfl))

theorem base_drop_call (cfg : Setup) (obs : Bool) (d : Nat) {address journal}
    (ext : ReportE3 cfg address journal) (s : Store) (v : Val) (held : s 8 = v) :
    (inside cfg obs d "base_report").call "@drop" [.ref 8 [],v] s = some (.node "()" [],s) := by
  rw [external_unobserved cfg obs d (caller := "base_report") (n := "@drop")
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact ext.drop _ s 8 [] v (.inl rfl) (by simpa [sub] using congrArg some held)

theorem refusal_drop_call (cfg : Setup) (obs : Bool) (d : Nat) {address journal}
    (ext : ReportE3 cfg address journal) (s : Store) (path : List Nat) (v : Val) (items : List Val)
    (log : s privateRefusalLog = BuildRefusal.dropLog items) (held : sub (s 18) path = some v) :
    (inside cfg obs d "build_refusal_report").call "@drop" [.ref 18 path,v] s =
      some (.node "()" [],s.set privateRefusalLog (BuildRefusal.dropLog (items++[BuildRefusal.dropItem path v]))) := by
  rw [ordinary_external cfg obs "build_refusal_report" (n := "@drop") (by decide) (by decide)]
  change ((cfg.services.world (.direct "build_refusal_report")).call "@drop" [.ref 18 path,v] s).map
    (SyncReport.recordDrop s [.ref 18 path,v]) = _
  rw [ext.drop _ _ _ _ _ (.inr rfl) held]
  change s 198 = .node "Drops" items at log
  simp [SyncReport.recordDrop,log,BuildRefusal.dropLog,BuildRefusal.dropItem,SyncReport.localSlot,privateRefusalLog]

theorem unsupported_ops (cfg : Setup) (obs : Bool) (d : Nat)
    {address journal} (ext : ReportE3 cfg address journal) (alloc : AllocationFit address)
    (gates : ReportGates cfg) (r : Runtime) (enc : Value → Val) (metadataFit : ReportBackendMetadata.Fits r enc)
    (c : Settings) (owner : Nat) (tail : List Val) (backend : Val) (parse : Nat)
    (tailInert : ∀ k, tail.map (ClosedStack.push k) = tail)
    (fit : parse < 2^128) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc c)
    (words : ReportAssumptions.WordFit c) :
    UnsupportedOps (inside cfg obs (d+2) "unsupported_report") r enc c owner tail backend parse := by
  have leaf := fun (l : ConstLeaf) =>
    const_leaf_call cfg obs "unsupported_report" l (descendants_ready cfg gates.children l.child)
      (by decide) (by decide) (d+1) (by have := gates.fuel; omega) backend
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s
    rw [metadataFit.name]
    exact leaf .name s
  · intro s
    rw [metadataFit.version]
    exact leaf .version s
  · intro s
    rw [metadataFit.orientation]
    exact leaf .orientation s
  · exact toOwned_call cfg obs (d+2) ext (.inl rfl)
  · intro s text h
    rw [external_unobserved cfg obs (d+2) (caller := "unsupported_report")
      (n := "<std::string::String as Clone>::clone") (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact ext.clone s text h
  · intro s held
    rw [← assumptions_encoding runtime]
    exact assumptions_call cfg obs "unsupported_report" d ext alloc gates.children gates.alphabet
      (by decide) (by decide) gates.fuel s owner c tail held tailInert words
  · intro s held
    exact duration_call cfg obs (d+2) ext (.inl rfl) s 5 parse held
  · exact default_timing_call cfg obs "unsupported_report" (descendants_ready cfg gates.children .default)
      (by decide) (by decide) ext (d+1) (by have := gates.fuel; omega)
  · intro s held
    have full := refresh_call cfg obs "unsupported_report" (descendants_ready cfg gates.children .refresh)
      (by decide) (by decide) (d+1) (by have := gates.fuel; omega) s 32 parse 0 0 0 0 0 (.nat 0)
      held (fun _ => rfl) (by simpa using fit)
    simpa [ReportChild.nameOf,Nat.add_assoc] using full
  · intro s held
    rw [metadataFit.witness]
    exact semantics_call cfg obs "unsupported_report" gates.children (by decide) (by decide)
      d (by have := gates.fuel; omega) s owner c tail tailInert backend held

theorem base_ops (cfg : Setup) (obs : Bool) (d : Nat)
    {address journal} (ext : ReportE3 cfg address journal) (alloc : AllocationFit address)
    (gates : ReportGates cfg) (r : Runtime) (enc : Value → Val) (metadataFit : ReportBackendMetadata.Fits r enc)
    (a : BuildRefusal.Input) (owner : Nat) (tail : List Val) (backend : Val)
    (tailInert : ∀ k, tail.map (ClosedStack.push k) = tail)
    (fit : a.parseElapsed+a.buildElapsed < 2^128) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc a.config)
    (words : ReportAssumptions.WordFit a.config) :
    BaseOps (inside cfg obs (d+2) "base_report") r enc owner tail backend a := by
  have leaf := fun (l : ConstLeaf) =>
    const_leaf_call cfg obs "base_report" l (descendants_ready cfg gates.children l.child)
      (by decide) (by decide) (d+1) (by have := gates.fuel; omega) backend
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s
    rw [metadataFit.name]
    exact leaf .name s
  · intro s
    rw [metadataFit.version]
    exact leaf .version s
  · intro s
    rw [metadataFit.orientation]
    exact leaf .orientation s
  · intro s
    rw [metadataFit.selection]
    exact leaf .selection s
  · exact toOwned_call cfg obs (d+2) ext (.inr (.inr rfl))
  · intro s held
    rw [← assumptions_encoding runtime]
    exact assumptions_call cfg obs "base_report" d ext alloc gates.children gates.alphabet
      (by decide) (by decide) gates.fuel s owner a.config tail held tailInert words
  · exact duration_call cfg obs (d+2) ext (.inr rfl)
  · exact default_timing_call cfg obs "base_report" (descendants_ready cfg gates.children .default)
      (by decide) (by decide) ext (d+1) (by have := gates.fuel; omega)
  · intro s held
    have full := refresh_call cfg obs "base_report" (descendants_ready cfg gates.children .refresh)
      (by decide) (by decide) (d+1) (by have := gates.fuel; omega) s 13 a.parseElapsed a.buildElapsed 0 0 0 0
      (.nat 0) held (fun _ => rfl) (by simpa using fit)
    simpa [finalBaseTimings,ReportChild.nameOf,Nat.add_assoc] using full
  · intro s held
    rw [metadataFit.witness]
    exact semantics_call cfg obs "base_report" gates.children (by decide) (by decide)
      d (by have := gates.fuel; omega) s owner a.config tail tailInert backend held
  · intro s held
    exact base_drop_call cfg obs (d+2) ext s _ held

end RegexRel.OneReader.RefusalFit
