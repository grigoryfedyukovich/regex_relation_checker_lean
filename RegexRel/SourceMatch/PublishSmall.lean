module
public import RegexRel.SourceMatch.PublishReserve
public import RegexRel.SourceMatch.NfaReserveLayout

/-! Numeric corollary for the forward automata worker. The graph and
worker inequalities apply to the actual receipt in the publication proof.
The two peak allowances are added conservatively. -/

@[expose] public section
namespace RegexRel.SourceMatch
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3CliControl (AnalysisError RunError)
open MatchCLI (Reply)
open MatchConfig (Job Checked request)
open RegexConfig (Selection)
open Public (Time Domain Member Answer)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {header : ByteArray} {t : Time} {states edges ns : Nat}
  {input : Input} {fs : Services I S} {fmt : Format I S}
  {j : Job} {r : Receipt} {sel : Selection} {ext : RegexConfig.Error → String}

namespace SmallNfa
variable {pinFiles : ProcessPin.Files} {svc : Argv.Services} {args : List String}
  {io : Emit.Service} {ans : Reply}
open MatchRelG3MeterWidths (DurationReading)

open MatchRelC3Timed (Invocation)
open MatchRelG3CliEndpoint (defaultSelection)

theorem auxiliary {x : Invocation} (n : x.graph.states.length ≤ 102)
    (small : x.subject.utf8ByteSize ≤ 2^20) : NfaReserve.peak x ≤ 2^31 := by
  have len := MatchRelA3Counters.scalar_count_le_utf8_bytes x.subject
  change (RustPublicParsedMatch.sourceWord x.subject).length ≤ _ at len
  rw [MatchSubjectIdentity.source_length] at len
  have q : Seen.limit x ≤ 2^20 + 1 :=
    (Nat.min_le_right _ _).trans (Nat.succ_le_succ (len.trans small))
  have key : Seen.limit x * (8 * x.graph.states.length) ≤ (2^20 + 1) * (8 * 102) :=
    Nat.mul_le_mul q (Nat.mul_le_mul_left _ n)
  unfold NfaReserve.peak NfaReserve.scratch NfaReserve.cache MatchRelC1NfaResource.requestCeiling
  omega

def worker (input : Input) (fs : Services I S) (t : Time) (cfg : NativeConfig) (r : Receipt) :=
  Public.invocation (input.job fs 102 204).rs t.worker cfg r.analysis.graph input.subject

theorem qualified (pin : ProcessPin.load pinFiles = some p)
    (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (selection : input.options.selection = defaultSelection)
    (frag : Fragment cfg input.pattern) (small : input.subject.utf8ByteSize ≤ 2^20)
    (valid : t.Valid input.subject.length)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (rendered : DurationReading ns) :
    let rs := (input.job fs 102 204).rs
    ∃ r, Publish.Published pinFiles 102 204 t ns svc args input fs fmt cfg header r ∧
      Covered rs input.pattern r ∧
      Builtin.nfa rs t.worker r.analysis.graph input.subject (cfg.request input.pattern input.subject) =
        some r.analysis.raw ∧
      NfaReserve.Envelope rs (worker input fs t cfg r) ∧
      Platform rs (worker input fs t cfg r) 64 ∧
      Build.inputBytes cfg input.pattern + NfaReserve.peak (worker input fs t cfg r) ≤ 6 * 2^30 := by
  let rs := (input.job fs 102 204).rs
  have space : Build.InputSpace rs cfg input.pattern := frag.space rfl le_rfl le_rfl
  have domain := Public.input_domain rfl frag.parser (by omega : input.subject.utf8ByteSize + 1 < 2^57)
    valid space
  obtain ⟨r,h,_⟩ := match_process_source_qualified pin ordinary start domain admitted rendered
  have sizes := covered frag rfl le_rfl le_rfl h.detail
  have fired := h.detail.worker
  rw [selection,Publish.direct] at fired
  have wf := h.detail.model.2.1.compiled.1.2.1
  have env : NfaReserve.Envelope rs (worker input fs t cfg r) :=
    ⟨wf,wf.stateSlots,sizes.states.trans (by decide),sizes.links.trans (by decide),
      small.trans (by decide),cfg.cap.toNat_lt,cfg.deadline.toNat_lt,valid.duration⟩
  have aux : NfaReserve.peak (worker input fs t cfg r) ≤ 2^31 := auxiliary sizes.states small
  have graph := frag.peak
  exact ⟨r,h,sizes,fired,env,NfaReserve.platform env,by omega⟩

end SmallNfa
end RegexRel.SourceMatch
