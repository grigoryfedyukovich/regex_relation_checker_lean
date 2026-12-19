module

public import RegexRel.MatchRelG3TwoMaps
public import RegexRel.MatchRelD4Eager
public import RegexRel.MatchRelD4Terminal

@[expose] public section
namespace RegexRel.MatchRelD4CapturedAdmission

open RustResidualAlgebra (Reg)
open RustResidualMatch (run brzozowski antimirov)
open RustAntimirovSearch (NormalForm sourceForm)
open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources NfaWF)
open RustPublicMembership (Implementation)
open RustPublicParsedMatch (sourceWord)
open MatchRelD2MirFromExpr (Reserved captured_from_expr_exact)
open MatchRelD1MirInit (EdgeKey brzozowski_with_two_maps_exact antimirov_with_two_maps_exact)
open MatchRelG3LiveMaps (MapSeed oriented_subject_width)
open MatchRelG3Measured (Hashes)
open MatchRelG3TwoMaps (derivative partials)
open MatchRelG3NativeModel (Address)
open MatchRelD4Exact (Exact routeProfile)
open MatchRelD4Terminal (routeTerminal timed_residual_invoke_exact)
open MatchRelD4FirstStop (terminalIndex routeTests rawCursor codeOutcome raw_earliest_stop)
open MatchReport (RawResult claim)
open MatchSource (Samples limits clock)
open MatchCLI (Request)
open MatchOrient (Mode orient send receive)

structure Maps (B A T : Type) where
  derivativeIds : MapSeed Reg B
  partialIds : MapSeed NormalForm A
  transitions : MapSeed EdgeKey T

/-- Prepare the oriented graph eagerly even though the residual call
does not read it. The source residual branches carry both maps. -/
def execute (maps : Maps B A T) (address : Address) (reserve : Nat → Bool) (wordMax : Nat)
    (hashes : Hashes) (samples : Samples) (graph : Nfa) (expr : Expr) (impl : Implementation)
    (mode : Mode) (subject : String) (request : Request) : Option RawResult := do
  let _ ← MatchRelD4Eager.prepareGraph mode graph
  let input := send mode subject
  let tree := orient mode expr
  let raw ← match impl with
    | .nfa => none
    | .derivative =>
      derivative maps.derivativeIds maps.transitions address.value reserve wordMax
        hashes.derivative samples tree input request
    | .antimirov =>
      partials maps.partialIds maps.transitions address.value reserve wordMax
        hashes.partials samples tree input request
  pure (receive mode raw)

theorem captured_oriented_invoke {rs : Resources} {graph : Nfa} (wf : NfaWF rs graph)
    (maps : Maps B A T) (address : Address) (reserve : Nat → Bool) (wordMax : Nat)
    (hashes : Hashes) (samples : Samples) (expr : Expr) (impl : Implementation)
    (residual : impl ≠ .nfa) (mode : Mode) (subject : String) (request : Request)
    (reserved : Reserved reserve wordMax (orient mode expr)) (bytes : subject.utf8ByteSize < 2^64) :
    let lim := limits request.cap request.deadline samples
    let ms := clock samples (routeTerminal impl residual mode expr subject lim)
    execute maps address reserve wordMax hashes samples graph expr impl mode subject request =
      MatchArena.invoke rs graph expr impl mode lim subject ms := by
  have width := oriented_subject_width mode subject bytes
  let cfg : MatchRelD3MirAntimirov.Config := ⟨request.cap,request.deadline,2^64 - 1⟩
  have fits : (sourceWord (send mode subject)).length ≤ cfg.wordMax := by
    change (sourceWord (send mode subject)).length ≤ 2^64 - 1
    omega
  have converted := captured_from_expr_exact address.value address.aligned address.live reserve wordMax
    (orient mode expr) reserved
  rw [execute.eq_def,MatchRelD4Eager.prepare_graph_exact wf mode]
  cases impl with
  | nfa => exact False.elim (residual rfl)
  | derivative =>
    simp only [bind,Option.bind,derivative,converted]
    rw [brzozowski_with_two_maps_exact maps.derivativeIds.calls maps.derivativeIds.laws
      maps.derivativeIds.empty maps.derivativeIds.absent maps.transitions.calls maps.transitions.laws
      maps.transitions.empty maps.transitions.absent (fun key => [key]) (fun _ => rfl)
      hashes.derivative (Reg.fromExpr (orient mode expr)) (send mode subject) cfg samples fits]
    rfl
  | antimirov =>
    let report := run antimirov (limits request.cap request.deadline samples)
      (sourceForm (orient mode expr)) (sourceWord (send mode subject))
    have exactRaw : partials maps.partialIds maps.transitions address.value reserve wordMax
          hashes.partials samples (orient mode expr) (send mode subject) request =
        some (MatchOrient.residualRaw (send mode subject) (clock samples (MatchSource.residualPolls report)) report) := by
      unfold partials
      split
      · rename_i failed
        rw [converted] at failed
        cases failed
      · rename_i key succeeds
        have same := Option.some.inj (succeeds.symm.trans converted)
        subst key
        dsimp only
        rw [antimirov_with_two_maps_exact maps.partialIds.calls maps.partialIds.laws
          maps.partialIds.empty maps.partialIds.absent maps.transitions.calls maps.transitions.laws
          maps.transitions.empty maps.transitions.absent (fun key => [key]) (fun _ => rfl)
          hashes.partials (Reg.fromExpr (orient mode expr)) _ (send mode subject) cfg samples fits]
        rfl
    simp only [bind,Option.bind,exactRaw]
    rfl

/-- A sequentially checked composition of the actual residual entry,
orientation preparation, terminal observation and E2 admission profile. -/
theorem captured_oriented_admission {rs : Resources} {graph : Nfa} (wf : NfaWF rs graph)
    (maps : Maps B A T) (address : Address) (reserve : Nat → Bool) (wordMax : Nat)
    (hashes : Hashes) (samples : Samples) (expr : Expr) (impl : Implementation)
    (residual : impl ≠ .nfa) (mode : Mode) (subject : String) (request : Request)
    (reserved : Reserved reserve wordMax (orient mode expr)) (bytes : subject.utf8ByteSize < 2^64) :
    let lim := limits request.cap request.deadline samples
    ∃ raw, execute maps address reserve wordMax hashes samples graph expr impl mode subject request = some raw ∧
      raw.analysis = clock samples (terminalIndex raw) ∧
      Exact expr subject raw (routeProfile impl residual mode expr subject) lim ∧
      AnalysisFirstStop.Earliest lim.maxStates lim.deadline 0 (routeTests impl residual mode expr subject lim)
        (rawCursor raw) (codeOutcome raw.code) := by
  obtain ⟨raw,ran,milliseconds,exactResult⟩ :=
    timed_residual_invoke_exact rs graph expr impl residual mode subject samples request.cap request.deadline
  exact ⟨raw,(captured_oriented_invoke wf maps address reserve wordMax hashes samples expr impl residual
    mode subject request reserved bytes).trans ran,milliseconds,exactResult,raw_earliest_stop residual ran⟩

theorem captured_positive_threshold {rs : Resources} {graph : Nfa} (wf : NfaWF rs graph)
    (maps : Maps B A T) (address : Address) (reserve : Nat → Bool) (wordMax : Nat)
    (hashes : Hashes) (samples : Samples) (expr : Expr) (impl : Implementation)
    (residual : impl ≠ .nfa) (mode : Mode) (subject : String) (request : Request)
    (reserved : Reserved reserve wordMax (orient mode expr)) (bytes : subject.utf8ByteSize < 2^64)
    (capPositive : 0 < request.cap) (deadlinePositive : 0 < request.deadline) :
    let profile := routeProfile impl residual mode expr subject
    (∃ raw answer, execute maps address reserve wordMax hashes samples graph expr impl mode subject request =
      some raw ∧ claim raw.code = some answer) ↔
    profile.need ≤ request.cap ∧ MatchRelE3.leastDeadline samples profile.attempts ≤ request.deadline := by
  obtain ⟨raw,ran,_,exactResult,_⟩ :=
    captured_oriented_admission wf maps address reserve wordMax hashes samples expr impl residual mode
      subject request reserved bytes
  have projected :
      (∃ outcome answer, execute maps address reserve wordMax hashes samples graph expr impl mode subject request =
        some outcome ∧ claim outcome.code = some answer) ↔ ∃ answer, claim raw.code = some answer := by
    constructor
    · rintro ⟨outcome,answer,equal,claimed⟩
      exact ⟨answer,(Option.some.inj (equal.symm.trans ran)) ▸ claimed⟩
    · rintro ⟨answer,claimed⟩
      exact ⟨raw,answer,ran,claimed⟩
  rw [projected,exactResult.decides,MatchRelD4Exact.fits_absolute _ samples capPositive,
    MatchRelE3.Profile.fits_iff_bounds _ samples deadlinePositive]

end RegexRel.MatchRelD4CapturedAdmission
