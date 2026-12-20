module

public import RegexRel.SourceMatch.AntiControls

/-!
# Antimirov backend certificate

The total schedule is an interface for the clock service. For representable
Duration reads the byte worker compares the native second and nanosecond
fields. The clock lemma below only needs the bound at the terminal event.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3Measured (Hashes)
open MatchRelG3NativeModel (Address)
open MatchRelD3MirRawConstruct (checkedMemo)
open RustAstAdapter (Expr)
open RustPublicParsedMatch (sourceWord)
open RustResidualMatch (prefixes antimirov)
open RustAntimirovSearch (sourceForm)
open MatchSource (Samples residualPolls nanos)
open MatchCLI (Request)
open MatchOrient (Mode orient send receive)
open MatchRelD4FirstStop (rawCursor)

namespace Anti

theorem cursor_eq_applied (samples : Samples) (s : String)
    (r : RustResidualMatch.Report RustAntimirovSearch.NormalForm) (n : Nat)
    (generated : r.after.generated = n + r.stop.TriedExtra) :
    rawCursor (MatchOrient.residualRaw s (MatchSource.clock samples (residualPolls r)) r) = n := by
  obtain ⟨st,after⟩ := r
  cases st with
  | decided b =>
    cases b <;> simp [rawCursor,MatchOrient.residualRaw,MatchOrient.emit,MatchOrient.residualCode,
      MatchOrient.decision,RustResidualMatch.Stop.TriedExtra] at generated ⊢ <;> exact generated
  | timeout | stateLimit | invalidStorage =>
    simp [rawCursor,MatchOrient.residualRaw,MatchOrient.emit,MatchOrient.residualCode,
      RustResidualMatch.Stop.TriedExtra] at generated ⊢
    omega

theorem charged_prefix (samples : Samples) (e : Expr) (s : String) (q : Request) :
    let r := report samples e s q
    let n := rawCursor (raw samples e s q)
    n ≤ s.length ∧ r.after.states = inventory e s n ∧ r.after.states.Nodup ∧
      r.after.states.length = (prefixes antimirov (sourceForm e) ((sourceWord s).take n)).toFinset.card ∧
      ∀ key ∈ r.after.states, RustLinearForm.Canonical key.val := by
  obtain ⟨n,within,generated,arr,distinct,card,forms⟩ := frontier_order samples e s q
  have cursor : rawCursor (raw samples e s q) = n := cursor_eq_applied samples s _ n generated
  dsimp only
  rw [cursor]
  exact ⟨within,arr,distinct,card,forms⟩

structure Complete (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request) : Prop where
  returned : run h samples e s q = some (raw samples e s q)
  converted : ∀ a : Address, stored a h samples e s q = some (raw samples e s q)
  worker : let r := report samples e s q
    ∃ memo, invoke h samples e s q = some (.ok ⟨r,memo,residualPolls r⟩) ∧
      (checkedMemo h.partials).Valid memo
  maps : Storage h samples e s q
  receipt : Receipt .forward samples e s q (raw samples e s q)
  bounded : residualPolls (report samples e s q) ≤ (sourceWord s).length
  order : let r := report samples e s q
    let n := rawCursor (raw samples e s q)
    n ≤ s.length ∧ r.after.states = inventory e s n ∧ r.after.states.Nodup ∧
      r.after.states.length = (prefixes antimirov (sourceForm e) ((sourceWord s).take n)).toFinset.card ∧
      ∀ key ∈ r.after.states, RustLinearForm.Canonical key.val

theorem complete (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request)
    (width : (sourceWord s).length ≤ (config q).wordMax) :
    Complete h samples e s q := by
  have out := run_exact h samples e s q width
  exact ⟨out,fun a => (stored_exact a h samples e s q width).trans out,
    invoke_exact h samples e s q width,map_history h samples e s q width,
    receipt .forward samples e s q,terminal_bound samples e s q,charged_prefix samples e s q⟩

theorem native_readings (samples : Samples) (d n : Nat) (width : d < 2^64)
    (duration : nanos samples n < 2^64 * 1000000000) :
    (∀ i < n, expired samples d i = Clock.late (nanos samples i) d) ∧
    terminal samples n = Clock.reportMs (Clock.splitNs (nanos samples n)) ∧
    terminal samples n < 2^128 := by
  have last : terminal samples n = Clock.reportMs (Clock.splitNs (nanos samples n)) :=
    ite_eq_left duration
  refine ⟨?_,last,last.symm ▸ (Clock.split_exact duration).2.2.2⟩
  intro i hi
  have bound : nanos samples i < 2^64 * 1000000000 :=
    lt_of_le_of_lt (Nat.sub_le_sub_right (samples.ordered hi.le) samples.start) duration
  exact ite_eq_left ⟨bound,width⟩

end Anti

theorem antimirov_source_complete (h : Hashes) (samples : Samples) (e : Expr) (s : String)
    (q : Request) (bytes : s.utf8ByteSize < 2^64) :
    Anti.Complete h samples e s q :=
  Anti.complete h samples e s q (Anti.width_of_bytes s q bytes)

theorem antimirov_oriented_complete (mode : Mode) (h : Hashes) (samples : Samples) (e : Expr)
    (s : String) (q : Request) (bytes : s.utf8ByteSize < 2^64) :
    Anti.Complete h samples (orient mode e) (send mode s) q ∧
    ∃ out, (Anti.run h samples (orient mode e) (send mode s) q).map (receive mode) = some out ∧
      Anti.Receipt mode samples e s q out := by
  have width : (sourceWord (send mode s)).length ≤ (Anti.config q).wordMax := by
    rw [MatchOrient.send_length]
    exact MatchRelD3MirAntimirov.scalar_width_of_addressable_input s bytes
  have done := Anti.complete h samples (orient mode e) (send mode s) q width
  exact ⟨done,_,by rw [done.returned,Option.map_some],Anti.receipt mode samples e s q⟩

end RegexRel.SourceMatch
