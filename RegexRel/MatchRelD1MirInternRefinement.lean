module

public import RegexRel.MatchRelD1MirInternCaptured

@[expose] public section
namespace RegexRel.MatchRelD1MirIntern

open MatchRelD1MirInternCaptured (derivative antimirov derivative_control antimirov_control
  inclusiveChanged branchChanged hitIdChanged mapIdChanged freshIdChanged)
open RustResidualMatch (findState intern)

theorem derivative_exact {M : Type} (ops : Callees RustResidualAlgebra.Reg M) (laws : Laws ops)
    (old : Store RustResidualAlgebra.Reg M) (rep : Rep ops old)
    (key : RustResidualAlgebra.Reg) (cap : Nat) :
    let out := derivative.run ops old key cap
    project out = intern old.states key cap ∧ Rep ops out.2 := by
  rw [derivative_control]
  exact pinned_intern_exact ops laws old rep key cap

theorem antimirov_exact {M : Type} (ops : Callees RustAntimirovSearch.NormalForm M) (laws : Laws ops)
    (old : Store RustAntimirovSearch.NormalForm M) (rep : Rep ops old)
    (key : RustAntimirovSearch.NormalForm) (cap : Nat) :
    let out := antimirov.run ops old key cap
    project out = intern old.states key cap ∧ Rep ops out.2 := by
  rw [antimirov_control]
  exact pinned_intern_exact ops laws old rep key cap

/-- Give a list-based client the result of the captured interner using the
    logical inverse index as its initial map. Clients with a physical map
    can transport that map through the representation theorems instead. -/
def runInterner {K : Type} [DecidableEq K] (control : Control)
    (states : List K) (key : K) (cap : Nat) : Option (Nat × List K) :=
  project (control.run functionalCallees ⟨findState states, states⟩ key cap)

theorem runInterner_exact {K : Type} [DecidableEq K] (control : Control)
    (pinned : control = pinnedControl) (states : List K) (key : K) (cap : Nat) :
    runInterner control states key cap = intern states key cap := by
  subst control
  exact (pinned_intern_exact functionalCallees functionalLaws ⟨findState states, states⟩
    (fun _ => rfl) key cap).1

/-- When a fresh insertion is admitted, its id is representable and the
    new length is bounded by the same cap. The compared values are natural
    interpretations of the original usize values. -/
theorem admitted_fresh_width {K M : Type} [DecidableEq K] (ops : Callees K M)
    (laws : Laws ops) (old : Store K M) (rep : Rep ops old) (key : K) (cap wordMax : Nat)
    (fresh : key ∉ old.states) (fits : old.states.length < cap) (width : cap ≤ wordMax) :
    let out := pinnedControl.run ops old key cap
    out.1 = some old.states.length ∧
      old.states.length < wordMax ∧ out.2.states.length ≤ cap := by
  rw [pinned_fresh_exact ops laws old rep key cap fresh fits]
  exact ⟨rfl, fits.trans_le width, by simp; omega⟩

/-- The bucket representation preserves old ids for every hash function,
    including a constant hash. The new full key gets its own slot. -/
theorem bucket_fresh_distinct {K : Type} [DecidableEq K] (hash : K → UInt64)
    (old : Store K (List (RustResidualCache.Entry K Nat))) (rep : Rep (bucketCallees hash) old)
    (prior key : K) (id cap : Nat) (hit : findState old.states prior = some id)
    (fresh : key ∉ old.states) (fits : old.states.length < cap) :
    let out := pinnedControl.run (bucketCallees hash) old key cap
    (bucketCallees hash).get out.2.ids prior = some id ∧
      (bucketCallees hash).get out.2.ids key = some old.states.length := by
  have miss := (RustResidualMatch.findState_miss old.states key).mpr fresh
  have diff : prior ≠ key := by
    intro same
    rw [same, miss] at hit
    contradiction
  rw [pinned_fresh_exact (bucketCallees hash) (bucketLaws hash) old rep key cap fresh fits]
  simp [(bucketLaws hash).inserted, diff, (rep prior).trans hit]

/-- A deliberately colliding key gives different answers for every accepted
    control edit. The cap equality case separates the two comparisons. -/
theorem captured_intern_mutations :
    let ops := bucketCallees (fun _ : Nat => 0)
    let old : Store Nat (List (RustResidualCache.Entry Nat Nat)) := ⟨[⟨0, 2, 0⟩], [2]⟩
    let fresh := derivative.run ops old 3 2
    (derivative.run ops old 2 1).1 = some 0 ∧
    (antimirov.run ops old 3 1).1 = none ∧
    fresh.1 = some 1 ∧ fresh.2.states = [2, 3] ∧
    ops.get fresh.2.ids 2 = some 0 ∧ ops.get fresh.2.ids 3 = some 1 ∧
    (inclusiveChanged.run ops old 3 1).1 = some 1 ∧
    (branchChanged.run ops old 3 2).1 = none ∧
    (hitIdChanged.run ops old 2 1).1 = some 1 ∧
    ops.get (mapIdChanged.run ops old 3 2).2.ids 3 = some 2 ∧
    (freshIdChanged.run ops old 3 2).1 = some 2 := by
  decide +kernel

end RegexRel.MatchRelD1MirIntern
