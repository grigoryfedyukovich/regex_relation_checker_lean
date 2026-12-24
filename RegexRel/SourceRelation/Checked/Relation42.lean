module

public import RegexRel.SourceRelation.Checked.RelationRun
public import RegexRel.SourceRelation.Checked.RelationCanonical

/-! M19. A single typed result for both the public library and the CLI.
The scope, alphabet, memory and clock assumptions concern the inputs.
All analysis and validation evidence is produced by the theorem. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Relation42

open SourceMatch SourceMatch.Trust
open BuilderDispatch (Memory)
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RustNfaBackend (BackendReport project)
open RelationModel (Request)

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

variable {pin : Canonical.Capture} {m : Memory} {cfg : NativeConfig} {x : Request}

def Correct (c : Certificate pin) (cfg : NativeConfig) (x : Request) (t : Time) (out : Outcome) : Prop :=
  (∃ issue, Guarded.FirstOf (Guarded.order cfg x t.buildMillis) issue ∧ out = first issue) ∨
  ∃ ready : Guarded.Ready, ∃ b : Prepared, ∃ seen : Observed.Run b, ∃ reply : BackendReport,
    out = .report reply (ReportReturn.measuredFields x cfg.settings b reply seen.timed.trace.phases) ∧
    Decision c cfg x t ready b seen reply ∧
    Canonical42 cfg x ready.query b t.buildMillis t.clock seen reply

variable {t : Time}

/-- Both callers produce the very same value, including the visible
diagnostic or refusal fields and the timing fields of a worker report. -/
theorem common (c : Certificate pin) (scope : Scope.Canonical cfg (Guarded.texts x))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : t.valid = true) :
    ∃ out, (∀ caller, run c m caller cfg x t = some out) ∧ Correct c cfg x t out := by
  have stage := prepare_exact c t.buildMillis scope mem
  have selected (caller : Caller) := select c caller scope ascii
  have same (via : Bool) : (TextEntry.expected via x).request = x := rfl
  cases admitted : Guarded.prepare cfg x t.buildMillis with
  | error issue =>
    rw [admitted] at stage
    refine ⟨first issue,?_,Or.inl ⟨issue,(Guarded.refusal_first ..).mp admitted,rfl⟩⟩
    intro caller
    simp only [run,selected,Bind.bind,Option.bind_some,same,stage,reject_exact]
  | ok ready =>
    rw [admitted] at stage
    obtain ⟨b,built,safe,prepared⟩ := stage
    obtain ⟨seen,reply,result,returned⟩ := decision c t admitted built safe scope.cap.1 clock
    have remaining := (Guarded.prepare_ok admitted).2.2
    have canonicalResult := canonical_of_certified remaining result.certified result.meaning result.readings
      (Guarded.read_model (Guarded.prepare_ok admitted).1)
    refine ⟨.report reply (ReportReturn.measuredFields x cfg.settings b reply seen.timed.trace.phases),
      ?_,Or.inr ⟨ready,b,seen,reply,rfl,result,canonicalResult⟩⟩
    intro caller
    simp only [run,selected,Bind.bind,Option.bind_some,same,prepared,result.scheduled,returned]

theorem complete (c : Certificate pin) (scope : Scope.Canonical cfg (Guarded.texts x))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : t.valid = true) :
    ∀ caller : Caller, ∃ out, run c m caller cfg x t = some out ∧ Correct c cfg x t out := by
  obtain ⟨out,ran,correct⟩ := common c scope ascii mem clock
  exact fun caller => ⟨out,ran caller,correct⟩

theorem identical (c : Certificate pin) (scope : Scope.Canonical cfg (Guarded.texts x))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : t.valid = true) :
    run c m .library cfg x t = run c m .command cfg x t := by
  obtain ⟨_,ran,_⟩ := common c scope ascii mem clock
  exact (ran .library).trans (ran .command).symm

end RegexRel.SourceRelation.Checked.Relation42
