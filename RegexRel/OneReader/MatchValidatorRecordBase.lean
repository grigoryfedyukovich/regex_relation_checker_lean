import RegexRel.OneReader.MatchValidatorWorld

/-! Reconnect the actual pinned validator packet to the pre-existing report
model. A graph, report, and clock sample are inputs, but its matcher answer,
refresh result, status and post-report are derived, never supplied. -/
namespace RegexRel.OneReader.MatchValidatorService

open RustNfaArena (Nfa NfaWF interpret)
open BaseReport (OpaqueValue)
open MatchRelA4BaseReport (Runtime)
open Validate (Report report times)

def verdictOf : MatchCLI.Status → Validate.Verdict
  | .yes => .yes
  | .no => .no
  | .unknown => .unknown
  | .unsupported => .unsupported

def packRecord (runtime : Runtime) (enc : OpaqueValue) (x : MatchReport.Record) : Report :=
  ⟨verdictOf x.verdict,x.witness.map fun w => (.str w.value,.str w.relation,.nat w.codepoints),
    (.str "1", .str "0.1.2",
      .node "BackendInfo" [.str runtime.name,.str runtime.version,.str runtime.orientation,enc runtime.selection],
      BaseReport.queryValue .«match»),
    .node "Diagnostic" [.str x.id,.str x.detail,BaseReport.optionValue .str x.input,.node "None" [],enc runtime.assumptions],
    (.nat x.counters.left,.node "None" [],.nat x.counters.visited,.nat x.counters.generated,
      .nat x.cfg.cap,.nat x.cfg.timeout,BaseReport.alphabetValue x.cfg.ascii),
    (.nat x.phases.parse,.nat x.phases.build,.nat x.phases.backend,.nat x.phases.extract,
      .nat x.phases.validate,.nat 0,.nat x.total),
    .node "Semantics" [.str "full_string",.str runtime.witnessOrder,.str "ascii_defined",
      .bool x.cfg.dotNewline,.bool false]⟩

theorem packRecord_exact (runtime : Runtime) (enc : OpaqueValue) (x : MatchReport.Record) :
    report (packRecord runtime enc x) (times (packRecord runtime enc x).timings) =
      BaseReport.encodeRecord runtime enc .«match» none x := by
  rcases x with ⟨status,w,id,detail,input,cfg,counters,phases,total⟩
  cases status <;> cases w <;> rfl

/-- The raw value removed from the witness relation field, if that field
exists and a definite answer agrees. The event records the original value. -/
def retireRecord (x : MatchReport.Record) : Val :=
  match x.witness with
  | some w => .node "retired" [.str w.relation]
  | none => .released

def refreshedRecordTiming (x : MatchReport.Record) (elapsed : Nat) : Val :=
  Refresh.timings x.phases.parse x.phases.build x.phases.backend x.phases.extract
    elapsed 0 (.nat (MatchReport.commitCheck x elapsed).total)

theorem refreshRecord_body_exact {image : Array String}
    (gate : BaseReport.refreshCapture.check image = true)
    (typed : Refresh.admitted Refresh.text = true)
    (x : MatchReport.Record) (elapsed : Nat)
    (room : (MatchReport.commitCheck x elapsed).total < 2^128) :
    BaseReport.refreshValue image (Refresh.timings x.phases.parse x.phases.build x.phases.backend x.phases.extract elapsed 0 (.nat x.total)) =
      some (refreshedRecordTiming x elapsed) := by
  have fit : Refresh.total x.phases.parse x.phases.build x.phases.backend x.phases.extract elapsed 0 <
      340282366920938463463374607431768211456 := by
    rw [← Refresh.limit_eq]
    exact room
  have lowering : Refresh.admitted BaseReport.refreshCapture.text = true := typed
  simp only [BaseReport.refreshValue,gate,ite_true,Refresh.runTyped_eq lowering]
  change (Refresh.runBody _ (Refresh.entered BaseReport.scratch (Refresh.timings
    x.phases.parse x.phases.build x.phases.backend x.phases.extract elapsed 0 (.nat x.total)))).map (· 17) = _
  -- First obtain the exact pair and project its timing component.
  have proj (w : World) := congrArg (Option.map Prod.snd) (Refresh.exact w BaseReport.scratch
    x.phases.parse x.phases.build x.phases.backend x.phases.extract elapsed 0 (.nat x.total) fit)
  simp only [Option.map_map,Function.comp_def,Option.map_some,Prod.snd] at proj
  exact proj _

end RegexRel.OneReader.MatchValidatorService
