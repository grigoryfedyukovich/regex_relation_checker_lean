module

public import RegexRel.SourceMatch.Trust.NativeJointTransition14

/-! The empty branch discards the temporary owner. Recover the exact
previous registry, retaining its histories and its old byte prefix. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointRetire14

open NativeVecPayStore14 (State withArena Carries)
open NativeJointCursor14 (Active reattach)
open NativeJointLabel14 (Label)
open NativeLoan14 (Place free)
open NativeNormalize14 (registered footprint clear)
open NativeParserStore14 (Arena)
open NativeJointTransition14 (Result Observed)
open NativeUseClone14 (drop)
open NativeRepeatReturn14 (Expr)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)

def retract (s a : State) (u : NativeDomainOwners14.State) :=
  withArena s ⟨u,s.arena.kept,a.arena.limit⟩

theorem restore {a b : Arena} {p : Place} {u : NativeDomainOwners14.State}
    (history : Carries a b) (head : b.kept = p :: a.kept)
    (released : drop b.u p = some u) :
    Carries a ⟨u,a.kept,b.limit⟩ ∧ NativeHistory14.Gone u.owners p ∧
      NativeLoan14.PreservesElsewhere b.u.owners u.owners p.address ∧
      u.owners.nextId = b.u.owners.nextId := by
  unfold drop at released
  obtain ⟨r,reg,tail⟩ := Option.bind_eq_some_iff.mp released
  obtain ⟨m,freed,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  have valid := history.valid
  have exactB := valid.exact
  rw [head] at exactB
  have fresh := (List.nodup_cons.mp exactB.distinct).1
  have above := (history.footprints p (by rw [head]; simp) r reg).resolve_left (fun h => fresh h.1)
  obtain ⟨post,_,gone,_⟩ := NativeCensus14.clear_free valid reg freed
  rw [head,exactB.without_head] at post
  obtain ⟨_,_,counter,frame⟩ := NativeLoan14.free_spec freed
  refine ⟨⟨post,history.forward,?_,fun _ h => h,?_⟩,gone,frame,counter⟩
  · intro j low
    have off : ¬ footprint p r j := fun hit => (above j hit).not_gt low
    change clear b.u.bytes p r j = _
    simpa [clear,off] using history.bytes j low
  · intro q mem t seen
    have diff : q.address ≠ p.address := by
      intro eq
      exact fresh ((exactB.unique (List.mem_cons_of_mem _ mem) List.mem_cons_self eq) ▸ mem)
    have before := (NativeHeapGuard14.registered_frame (p := q) (frame q.address diff)).symm.trans seen
    exact history.footprints q (history.oldOwners q mem) t before

variable {s : State} {xs : List Expr} {c : Cursor Policy} {loans gen}
    {x : Expr} {rows : List Interval} {b src dst letters} {o : Result}

theorem retired (h : Active s xs c loans gen)
    (out : Observed s xs c loans gen x rows b src dst letters o) :
    ∃ u, drop o.parts.arena.u o.slot = some u ∧
      Active (retract s o.parts u) xs c loans gen ∧
      Label (retract s o.parts u).arena x rows ∧
      NativeHistory14.Gone u.owners o.slot ∧ u.owners.nextId = o.parts.arena.u.owners.nextId ∧
      Carries s.arena (retract s o.parts u).arena := by
  have both := out.kept
  have different : o.slot ≠ x.place := by
    intro eq
    exact both.separate (congrArg NativeLoan14.Place.address eq.symm)
  obtain ⟨u,ran,read,gone,counter⟩ := NativeUseClone14.drop_independent
    out.history.valid.heap both.tracked both.original.resident different both.owned
  obtain ⟨step,_,frame,_⟩ := restore out.history out.keys ran
  have old : x.place ∈ s.arena.kept := by
    have listed := both.original.resident
    rw [out.keys] at listed
    exact (List.mem_cons.mp listed).resolve_left (Ne.symm different)
  exact ⟨u,ran,reattach h (NativeJointHeap14.extend h.shared step),
    ⟨old,both.original.owner.frame (frame _ both.separate),read.trans both.original.value,
     both.original.normalized⟩,gone,counter,step⟩

def finishEmpty (s : State) (o : Result) : Option State := do
  guard (o.branch == 4)
  let u ← drop o.parts.arena.u o.slot
  return retract s o.parts u

theorem empty (h : Active s xs c loans gen)
    (out : Observed s xs c loans gen x [] b src dst letters o) :
    ∃ final, finishEmpty s o = some final ∧ Active final xs c loans gen ∧
      Label final.arena x [] ∧ final.arena.kept = s.arena.kept ∧
      NativeHistory14.Gone final.arena.u.owners o.slot := by
  obtain ⟨u,ran,active,label,gone,_,_⟩ := retired h out
  exact ⟨retract s o.parts u,by simp [finishEmpty,out.switch,ran],active,label,rfl,gone⟩

end RegexRel.SourceMatch.Trust.NativeJointRetire14
