module
public import RegexRel.SourceMatch.Trust.NativeClassStep14

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassStepFrame14

open NativeClassUpdate14 (Initial Effect sourceLocals)
open NativeClassLocals14 (install)
open NativeClassStep14
open NativeFrame14 (setCell)
open MirPaid14 (Exec)

def locals : List Nat := [22,30,29,28,0]

private theorem effect_frame {k cap f s bytes m q out c raw manifest}
    {im : NativeClassUpdate14.Input raw manifest}
    {i : Initial k cap f (install k f s q) bytes m}
    (effect : Effect im i c out) (j : Nat) (member : j ∈ locals) :
    out.stack (f.base+j) = s (f.base+j) := by
  have away (h : Nat) (used : h ∈ sourceLocals k) : f.base+j ≠ f.base+h := by
    cases k <;> simp [sourceLocals,NativeClassUpdate14.Kind.site,
      NativeClassUpdate14.Kind.itemOwner,locals] at used member <;> omega
  have ownerAway : j ≠ k.itemOwner := by
    have h := away k.itemOwner (by simp [sourceLocals])
    omega
  rw [effect.stackFrame _ away]
  simp [install,setCell,ownerAway]

private theorem bind_some {α β} {a : Exec α} {k : α → Exec β} {x : β}
    (done : (MirPaid14.bind a k).output = .ok (some x)) :
    ∃ y, a.output = .ok (some y) ∧ (k y).output = .ok (some x) := by
  cases a with
  | mk events result =>
    cases result with
    | error e => simp [MirPaid14.bind,Journal.Receipt.bind] at done
    | ok o =>
      cases o with
      | none => simp [MirPaid14.bind,Journal.Receipt.bind,MirPaid14.lift,Journal.Receipt.pure,Journal.Receipt.prepend] at done
      | some y =>
        exact ⟨y,rfl,by simpa [MirPaid14.bind,Journal.Receipt.bind,Journal.Receipt.prepend] using done⟩

private theorem paid_frame {raw manifest k cap f s bytes m q out meter cursor endpoints kept pool}
    (im : NativeClassUpdate14.Input raw manifest)
    (i : Initial k cap f (install k f s q) bytes m)
    (track : NativeClassGuard14.Tracking i kept)
    (done : (NativeClassCost14.paidRun meter cursor k endpoints cap f
      (install k f s q) kept pool bytes m).output = .ok (some out)) :
    ∀ (j : Nat) (_member : j ∈ locals), out.stack (f.base+j) = s (f.base+j) := by
  rw [NativeClassCost14.paidRun,NativeClassCost14.operands_eq i] at done
  dsimp only at done
  split at done
  · simp [MirPaid14.lift,Journal.Receipt.pure] at done
  · unfold Journal.issue at done
    split at done
    · contradiction
    · simp only [Journal.Receipt.prepend,MirPaid14.lift,Journal.Receipt.pure,Except.ok.injEq] at done
      obtain ⟨_,_,effect,_⟩ := NativeClassGuard14.checked_preserves im i track done
      exact effect_frame effect

private theorem dropped_frame {cap f localId next out locals after remaining}
    (done : NativeClassCleanup14.drop cap f localId next out locals = some (after,remaining)) :
    after.stack = out.stack := by
  unfold NativeClassCleanup14.drop at done
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  rfl

private theorem cleanup_frame {cap f out locals after remaining}
    (done : NativeClassCleanup14.range cap f out locals = some (after,remaining)) :
    after.stack = out.stack := by
  unfold NativeClassCleanup14.range at done
  split at done
  · obtain ⟨⟨mid,frame⟩,first,second⟩ := Option.bind_eq_some_iff.mp done
    exact (dropped_frame second).trans (dropped_frame first)
  · contradiction

theorem preserved {cap cursor : Nat} {f : NativeFrame14.Region} {kept : List NativeLoan14.Place}
    {w actual : NativeClassStep14.Machine} {old : MirPaidClassUnion14.State} {x : NativeClassStep14.Member}
    {meter : MirPaid14.Meter} {events}
    (im : NativeClassRange14.Image raw manifest) (valid : Valid cap f kept w old)
    (order : x.ordered) (room : Room meter w.limit old x) (yes : x.cost old ≤ meter.bytes)
    (ran : advance meter cursor cap f w x kept = ⟨events,.ok (some actual)⟩) :
    ∀ (j : Nat) (_member : j ∈ locals), actual.stack (f.base+j) = w.stack (f.base+j) := by
  have done := congrArg Journal.Receipt.output ran
  rw [advance,valid.read] at done
  cases x with
  | unit tok words =>
    obtain ⟨r,unit,eq⟩ := bind_some done
    simp [MirPaid14.pure,Journal.Receipt.pure] at eq
    subst actual
    obtain ⟨q,b,m,prepared⟩ :=
      NativeClassRequests14.prepare_exact valid.loop valid.fence tok words (space_of_end room.source)
    obtain ⟨i,tr,_,oldEq,itemEq⟩ := prepared.initial valid.read
    rw [prepared.run_eq meter cursor oldEq itemEq] at unit
    exact paid_frame im.cleanup.update i tr unit
  | range l r lo hi a b =>
    obtain ⟨⟨finished,rem⟩,made,eq⟩ := bind_some done
    simp [MirPaid14.pure,Journal.Receipt.pure] at eq
    subst actual
    have dest := room.dest yes
    obtain ⟨st,entry,_,_,path⟩ := NativeClassRange14.branch im valid.loop valid.fence
      valid.vacant a b order (dest.forward.trans dest.endpoint) meter cursor
    rw [path] at made
    unfold NativeRangeFinish14.paid at made
    obtain ⟨res,issued,closed⟩ := bind_some made
    have same := cleanup_frame (show NativeClassCleanup14.range cap f res st.locals = some (finished,rem)
      from (by simpa [MirPaid14.lift,Journal.Receipt.pure] using closed))
    obtain ⟨ready⟩ := NativeRangeFinish14.prepared (u := w.heap) entry valid.read order
      (dest.forward.trans dest.endpoint)
    rw [NativeRangeCost14.run_eq ready.loop ready.made ready.i ready.left] at issued
    intro j member
    exact (congrFun same _).trans (paid_frame im.cleanup.update ready.i ready.tracking issued j member)

end RegexRel.SourceMatch.Trust.NativeClassStepFrame14
