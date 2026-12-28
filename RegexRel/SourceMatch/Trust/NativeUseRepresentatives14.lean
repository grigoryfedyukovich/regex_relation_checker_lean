module

public import RegexRel.SourceMatch.Trust.NativeUseCapture14

/-! Compute the search alphabet by borrowing the projected labels,
reading their interval slices, sorting the endpoints, and evaluating
the pinned character predicate in order on the same heap. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseRepresentatives14

open NativeParserStore14 (Arena)
open NativeLoan14 (Place)
open NativeDomainOwners14 (State)
open NativeUseBoundary14 (Labels sorted sorted_exact)
open NativeUseCapture14 (address test test_exact)
open NativeUseBorrow14 (Restored)
open NativeJointScoped14 (replace)
open NativeJointRestore14 (carries)
open RustNfaRepresentatives (representatives sortedBoundaries)
open RustAstAdapter (CheckedSet)
open Representatives (scalar)

def collect (ps : List Place) : List Nat → Arena → Option (List Nat × State)
  | [],a => some ([],a.u)
  | n::ns,a =>
    match scalar n with
    | none => collect ps ns a
    | some c => do
      let (keep,t) ← test a ps c
      let (tail,u) ← collect ps ns (replace a t)
      return (if keep then n::tail else tail,u)

def picks (xs : List CheckedSet) (ns : List Nat) :=
  ns.filter (fun n => decide (IsScalar n) && xs.any (fun x => RustIntervals.containsRaw x.val n))

theorem collected {a : Arena} {ps xs} (v : a.Valid) (ls : Labels a ps xs)
    (space : address a+4 ≤ 2^64) (ns : List Nat) :
    ∃ t, collect ps ns a = some (picks xs ns,t) ∧ Restored a.u t a.kept a.limit := by
  induction ns generalizing a with
  | nil => exact ⟨a.u,rfl,Restored.refl v.heap v.fence⟩
  | cons n ns ih =>
    by_cases valid : IsScalar n
    · let c : Scalar := ⟨n,valid⟩
      obtain ⟨t,ran,post⟩ := test_exact v ls space c
      obtain ⟨u,rest,last⟩ := ih (carries v post).valid (ls.later post) space
      refine ⟨u,?_,post.trans last⟩
      have value : scalar n = some c := by simp [scalar,valid,c]
      change test a ps c = some (xs.any (fun x => RustIntervals.containsRaw x.val n),t) at ran
      cases keep : xs.any (fun x => RustIntervals.containsRaw x.val n) <;>
        simp only [collect,value,ran,Option.bind_eq_bind,Option.bind_some,rest,picks,List.filter_cons,decide_eq_true valid,keep] <;> rfl
    · obtain ⟨t,rest,post⟩ := ih v ls space
      exact ⟨t,by simp [collect,scalar,valid,rest,picks],post⟩

def run (a : Arena) (ps : List Place) : Option (List Nat × State) := do
  let (ns,t) ← sorted a.u ps
  collect ps ns (replace a t)

theorem exact_run {a : Arena} {ps xs} (v : a.Valid) (ls : Labels a ps xs)
    (space : address a+4 ≤ 2^64) :
    ∃ u, run a ps = some (representatives xs,u) ∧ Restored a.u u a.kept a.limit := by
  obtain ⟨t,ran,post⟩ := sorted_exact v ls
  obtain ⟨u,rest,last⟩ := collected (carries v post).valid (ls.later post) space (sortedBoundaries xs)
  refine ⟨u,?_,post.trans last⟩
  rw [run,ran]
  exact rest

theorem captured {a : Arena} {ps xs} (v : a.Valid) (ls : Labels a ps xs)
    (space : address a+4 ≤ 2^64) {raw manifest}
    (im : NativeUseRepresentative14.Image raw manifest)
    (decoded : Representatives.decode im.raw.image = some Representatives.canonical) :
    ∃ u, run a ps = (Representatives.run im.raw.image xs).map (fun ids => (ids,u)) ∧
      Restored a.u u a.kept a.limit ∧ (replace a u).Valid := by
  obtain ⟨u,actual,post⟩ := exact_run v ls space
  exact ⟨u,by rw [Representatives.run_exact decoded xs ls.bounded]; exact actual,
    post,(carries v post).valid⟩

end RegexRel.SourceMatch.Trust.NativeUseRepresentatives14
