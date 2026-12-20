module
public import RegexRel.SourceMatch.NfaReserveCache

/-! # The physical table at each insertion frontier -/
@[expose] public section
namespace RegexRel.SourceMatch.NfaReserve

open MatchRelC3Timed (Invocation)
open MatchRelC3Seen (LiveRunning)
open MatchRelA4Matches (Methods)
open RustNfaMatch (Report Key)
open Seen (Table Hash Valid project add copyVec)
open Timed (History Action Output)

variable {x : Invocation} {r : Report} {hash : Hash} {t : Table}
  {out : Output Table} {m : Methods}

def replay (hash : Hash) (t : Table) (ks : List Key) :=
  ks.foldl (fun table key => (add hash table (copyVec key)).2) t

/-- Extract exactly the clone/install operations from a completed worker
run. Hits, refusals and timeout add no rows. -/
theorem drive_replay {fuel off : Nat} {s : LiveRunning Table}
    (ran : Timed.drive (Seen.calls hash) m x fuel off s = .ok out) :
    replay hash s.seen (out.trace.filterMap Action.installed) = out.live.state.seen := by
  induction fuel generalizing off s out with
  | zero => simp [Timed.drive] at ran
  | succ fuel ih =>
    rw [Timed.drive] at ran
    cases read : Subject.read x.subject.toByteArray off with
    | none => simp [read] at ran
    | some iter =>
      rw [read] at ran
      cases iter with
      | none =>
        cases a : m.accept x.graph s.subset <;>
          simp only [Timed.eof, a, Except.ok.injEq, reduceCtorEq] at ran
        subst out
        rfl
      | some pair =>
        obtain ⟨ch, after⟩ := pair
        simp only [Timed.attempt] at ran
        split at ran
        · cases Except.ok.inj ran
          rfl
        split at ran
        · contradiction
        split at ran
        · contradiction
        simp only [Timed.retainKey] at ran
        split at ran
        · simp only [Except.map] at ran
          split at ran
          · contradiction
          · rename_i moved
            cases Except.ok.inj ran
            have later := ih moved
            exact later
        · split at ran
          · cases Except.ok.inj ran
            rfl
          · simp only [Except.map] at ran
            split at ran
            · contradiction
            · rename_i moved
              cases Except.ok.inj ran
              have later := ih moved
              exact later

theorem start_replay (ran : Timed.run (Seen.calls hash) m x = .ok out) :
    ∃ start, m.start x.graph x.slots = some start ∧
      replay hash (Seen.calls hash).new (start :: out.trace.filterMap Action.installed) =
        out.live.state.seen := by
  cases h : m.start x.graph x.slots with
  | none => simp [Timed.run,h] at ran
  | some start =>
    simp only [Timed.run,h] at ran
    exact ⟨start,rfl,drive_replay ran⟩

theorem replay_keys (hash : Hash) (t : Table) (ok : Valid hash t) (ks : List Key) :
    Valid hash (replay hash t ks) ∧
    project (replay hash t ks) = project t ∪ ks.toFinset := by
  induction ks generalizing t with
  | nil => simp [replay, ok]
  | cons key rest ih =>
    let u := (add hash t (copyVec key)).2
    have h := (Seen.laws hash).insertExact t ok (copyVec key)
    have eq : project u = insert (copyVec key) (project t) := h.2.1
    obtain ⟨valid,proj⟩ := ih u h.1
    refine ⟨valid,proj.trans ?_⟩
    rw [eq, Seen.copyVec_eq, List.toFinset_cons]
    ext k
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

end RegexRel.SourceMatch.NfaReserve
