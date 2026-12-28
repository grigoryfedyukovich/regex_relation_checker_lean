module

public import RegexRel.SourceMatch.Trust.NativeJointProbe14

/-! The source reborrow ends after the clone. Its independent owner and
the clone are both available for the builder's transition continuation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointRelease14

open NativeVecPayStore14 (State withArena Carries)
open NativeUseClone14 (Handoff arguments)
open NativeJointHandoff14 (Ready after)
open NativeJointCursor14 (Active reattach)
open NativeJointLabel14 (Label)
open NativeJointScoped14 (Back replace)
open NativeLoan14 (Place Pointer borrow)
open NativeDomainOwners14 (releaseLocal)
open NativeClassEntry14 (Owned)
open NativeRepeatReturn14 (Expr)
open MirFrame14 (Frame)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)

structure Two (s : State) (xs : List Expr) (c : Cursor Policy) (loans gen)
    (x : Expr) (p : Place) (rows : List Interval) : Prop where
  active : Active s xs c loans gen
  original : Label s.arena x rows
  separate : x.place.address ≠ p.address
  tracked : p ∈ s.arena.kept
  owned : Owned s.arena.u.owners p
  cloned : s.arena.u.read p = some rows

variable {s : State} {xs : List Expr} {c : Cursor Policy} {loans gen}
    {x : Expr} {p : Place} {rows : List Interval}

theorem retained (both : Two s xs c loans gen x p rows) {u : NativeDomainOwners14.State}
    (back : Back s.arena u p) (own : Owned u.owners p) (read : u.read p = some rows) :
    Two (withArena s (replace s.arena u)) xs c loans gen x p rows := by
  refine ⟨back.active both.active,⟨both.original.resident,
    both.original.owner.frame (back.frame x.place.address both.separate),
    ?_,both.original.normalized⟩,both.separate,both.tracked,own,read⟩
  change u.read x.place = _
  simpa [NativeDomainOwners14.State.read,NativeDomainOwners14.State.slot,
    back.regions,back.bytes] using both.original.value

def settled (s : State) (h : Handoff) (u : NativeDomainOwners14.State) :=
  withArena s (replace (after s h).arena u)

theorem released {b src dst} {h : Handoff} (old : Label s.arena x rows)
    (ready : Ready s xs c loans gen x rows b src dst h) :
    ∃ u, releaseLocal h.copied.state h.receiver = some u ∧
      NativeHistory14.Expired u.owners h.receiver ∧
      Carries s.arena (settled s h u).arena ∧
      Two (settled s h u) xs c loans gen x h.copied.owner rows := by
  obtain ⟨u,released,done⟩ := NativeMemberUse14.close ready.live ready.single
  have current := ready.active.shared.storage.census
  have first : h.copied.owner ∈ (after s h).arena.kept := List.mem_cons_self
  have rest : x.place ∈ (after s h).arena.kept := List.mem_cons_of_mem _ old.resident
  have away : x.place.address ≠ h.copied.owner.address := by
    intro same
    have eq := current.exact.unique rest first same
    have different := (List.nodup_cons.mp current.exact.distinct).1
    exact different (eq ▸ old.resident)
  have frame := done.frame h.copied.owner.address (by rw [ready.token]; exact Ne.symm away)
  have step : Carries (after s h).arena (replace (after s h).arena u) := by
    obtain ⟨m,exit,eq⟩ := Option.map_eq_some_iff.mp released
    subst u
    refine ⟨⟨done.heap,done.fence,NativeCensusRegistry14.release_exact current.exact exit⟩,
      le_rfl,fun _ _ => rfl,fun _ mem => mem,fun p mem r value => .inl ⟨mem,?_⟩⟩
    exact (NativeDomainOwners14.release_owner exit p).symm.trans value
  exact ⟨u,released,done.retired,NativeJointHandoff14.compose ready.extendsArena step,
    reattach ready.active (NativeJointHeap14.extend (s := after s h) ready.active.shared step),
    ⟨rest,ready.token ▸ done.owned,(done.reads _).trans ready.source,old.normalized⟩,
    away,first,ready.owned.frame frame,(done.reads _).trans ready.label⟩

end RegexRel.SourceMatch.Trust.NativeJointRelease14
