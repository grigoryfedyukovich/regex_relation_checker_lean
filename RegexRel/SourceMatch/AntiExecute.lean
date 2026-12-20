module

public import RegexRel.SourceMatch.AntiRun
public import RegexRel.SourceMatch.ResidualMap

/-!
# Worker entry and exact public return

Conversion, initial allocation and the entire partial derivative loop
precede the final sampled report. The pinned facade ignores its NFA input.
The finite two-table implementation and byte execution produce the same
observable object, including the unmodified subject on the positive path.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Anti

open MatchRelD3MirAntimirov (captured walkImage captured_walk_exact captured_raw_exact
  captured_match_input_exact matchInput scalar_width_of_addressable_input)
open MatchRelD3MirRawConstruct (checkedMemo)
open MatchRelD2MirFromExpr (Reserved capturedFromExpr captured_from_expr_exact)
open MatchRelA3Charset (intervalBox)
open MatchRelD1MirInit (antiInitial)
open RustAntimirovSearch (NormalForm sourceForm)
open RustResidualMatch (State Report antimirov seed start_good)
open RustResidualAlgebra (Reg)
open MatchRelG3Measured (Hashes)
open RustPublicParsedMatch (sourceWord)
open RustAstAdapter (Expr)
open MatchSource (Samples clock limits residualPolls)
open MatchCLI (Request)
open MatchReport (RawResult)
open MatchOrient (residualRaw)
open RustNfaArena (Nfa)

def report (samples : Samples) (e : Expr) (s : String) (q : Request) : Report NormalForm :=
  RustResidualMatch.run antimirov (limits q.cap q.deadline samples) (sourceForm e) (sourceWord s)

def raw (samples : Samples) (e : Expr) (s : String) (q : Request) : RawResult :=
  let r := report samples e s q
  residualRaw s (clock samples (residualPolls r)) r

theorem width_of_bytes (s : String) (q : Request) (bytes : s.utf8ByteSize < 2^64) :
    (sourceWord s).length ≤ (config q).wordMax := by
  rw [MatchSubjectIdentity.source_length]
  exact scalar_width_of_addressable_input s bytes

/-- The expression converter supplies the actual seed. The only converter
premises concern live, aligned storage and successful reserve operations. -/
theorem converter_entry (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request)
    (address : UInt64) (aligned : address &&& (intervalBox.alignment - 1) = 0)
    (live : address ≠ 0) (reserve : Nat → Bool) (ready : Reserved reserve (config q).wordMax e) :
    ∃ r : Reg, ∃ normal : r.Normal,
      capturedFromExpr address reserve (config q).wordMax e = some r ∧
      r.denote = e.denote ∧
      invoke h samples e s q = byteWalk h.partials (config q) samples s.toByteArray
        (s.length+1) 0 (antiInitial r normal) [] 0 :=
  ⟨Reg.fromExpr e, Reg.fromExpr_normal e,
    captured_from_expr_exact address aligned live reserve _ e ready, Reg.fromExpr_correct e, rfl⟩

theorem invoke_exact (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request)
    (width : (sourceWord s).length ≤ (config q).wordMax) :
    let r := report samples e s q
    ∃ memo, invoke h samples e s q = some (.ok ⟨r,memo,residualPolls r⟩) ∧
      (checkedMemo h.partials).Valid memo := by
  have valid : (checkedMemo h.partials).Valid [] := by intro entry present; cases present
  have room : (seed (sourceForm e)).generated + (sourceWord s).length ≤ (config q).wordMax := by
    simpa only [seed,Nat.zero_add] using width
  obtain ⟨updated,ran,ok⟩ := captured_walk_exact antimirov (checkedMemo h.partials) (config q)
    samples (sourceWord s) (seed (sourceForm e)) [] (sourceForm e) (start_good _ _) rfl valid room
  exact ⟨updated,(invoke_eq h samples e s q).trans (congrArg some ran),ok⟩

theorem run_exact (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request)
    (width : (sourceWord s).length ≤ (config q).wordMax) :
    run h samples e s q = some (raw samples e s q) := by
  obtain ⟨memo,ran,_⟩ := invoke_exact h samples e s q width
  simp only [run,ran,terminal_eq,captured_raw_exact]
  rfl

theorem map_implementation (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request)
    (width : (sourceWord s).length ≤ (config q).wordMax) :
    (Residual.antiRaw h.partials (Reg.fromExpr e) (Reg.fromExpr_normal e) s (config q) samples).toOption =
      run h samples e s q := by
  rw [Residual.anti_exact _ _ _ _ _ _ width,run_exact h samples e s q width]
  rfl

theorem facade (h : Hashes) (samples : Samples) (e : Expr) (g : Nfa) (s : String) (q : Request)
    (width : (sourceWord s).length ≤ (config q).wordMax) :
    (matchInput captured h.partials () e g s (config q) samples).toOption =
      run h samples e s q := by
  rw [captured_match_input_exact _ _ _ _ _ _ width,run_exact h samples e s q width]
  rfl

theorem report_fields (samples : Samples) (e : Expr) (s : String) (q : Request) :
    let r := report samples e s q
    let out := raw samples e s q
    out.visited = r.after.states.length ∧ out.generated = r.after.generated ∧
      out.analysis = clock samples (residualPolls r) := by
  simp only [raw,residualRaw]
  cases (report samples e s q).stop with
  | decided b => cases b <;> exact ⟨rfl,rfl,rfl⟩
  | timeout | stateLimit | invalidStorage => exact ⟨rfl,rfl,rfl⟩

end RegexRel.SourceMatch.Anti
