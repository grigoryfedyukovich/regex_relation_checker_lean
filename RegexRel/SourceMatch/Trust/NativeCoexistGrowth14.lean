module

public import RegexRel.SourceMatch.Trust.NativeCoexistUnion14
public import RegexRel.SourceMatch.Trust.NativeAlphabetReturn14
public import RegexRel.SourceMatch.Trust.NativeAlphabetJournal14

/-! Publication preserves the receiver during accepted pushes, when the
next push is refused, and when a changed epoch is recorded in the census. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistGrowth14

open NativeCoexist14 (Keeps Lower)
open NativeCoexistFrames14 (lower_frame)
open NativeSuffix14 (header data)
open NativeNormalize14 (registered view)
open NativeLoan14 (Place)
open NativeDomainOwners14 (State)

structure Above (limit : Nat) (s : NativeGrow14.State) : Prop where
  header : limit ≤ s.slot.place.header
  payload : limit ≤ s.slot.region.data
  bank : ∀ a ∈ s.plan, limit ≤ a.data

theorem push {limit operands s x out} (above : Above limit s)
    (ran : NativeGrow14.push operands s x = some out) :
    Keeps limit s.bytes out.bytes ∧ Above limit out := by
  have frame : Keeps limit s.bytes out.bytes := by
    intro j before
    exact (NativeGrow14.push_footprint ran (.inl (before.trans_le above.header))
      (.inl (before.trans_le above.payload)) (fun a mem => .inl (before.trans_le (above.bank a mem)))).1
  have head : limit ≤ out.slot.place.header := (NativeGrow14.push_identity ran).1.symm ▸ above.header
  have bank := fun a mem => above.bank a (NativeGrow14.push_plan_subset ran a mem)
  obtain ⟨xs,read⟩ := NativeGrow14.push_loaded ran
  cases NativeGrow14.push_cases read ran with
  | spare => exact ⟨frame,head,above.payload,bank⟩
  | grow a rest _ _ response _ _ _ =>
    exact ⟨frame,head,above.bank a (by simp [response]),bank⟩

theorem fold {limit meter cursor raw domain operands words s}
    (above : Above limit s) :
    let out := NativeAlphabetJournal14.fold meter cursor raw domain operands s words
    Keeps limit s.bytes out.state.bytes ∧ Above limit out.state ∧
    ∀ g, out.journal.output = .ok (some g) → g = out.state := by
  induction words generalizing s with
  | nil =>
    refine ⟨Keeps.rfl _ _,above,?_⟩
    intro g ran
    exact (Option.some.inj (Except.ok.inj ran)).symm
  | cons word words ih =>
    rw [NativeAlphabetJournal14.fold]
    split
    · exact ⟨Keeps.rfl _ _,above,fun _ ran => by cases ran⟩
    · dsimp only
      split
      · exact ⟨Keeps.rfl _ _,above,fun _ ran => by cases ran⟩
      · exact ⟨Keeps.rfl _ _,above,fun _ ran => by cases ran⟩
      · rename_i next pushed
        have runs : NativeGrow14.push operands s word = some next := by
          unfold MirPaidClassPublish14.reserve at pushed
          exact NativeCoexistUnion14.lift_output (NativeCoexistUnion14.charged pushed)
        obtain ⟨first,nextAbove⟩ := push above runs
        obtain ⟨frame,after,success⟩ := ih nextAbove
        exact ⟨first.trans frame,after,success⟩

theorem run {limit meter cursor clip} {p : NativeAlphabetGrowth14.Prepared}
    (above : Above limit p.growth) :
    let out := NativeAlphabetJournal14.run meter cursor clip p
    Keeps limit p.growth.bytes out.state.bytes ∧ Above limit out.state ∧
    ∀ g, out.journal.output = .ok (some g) → g = out.state :=
  fold above

theorem receiver_region {m ptr slot}
    (ran : NativeTransfer14.receiver m ptr = some slot) :
    registered m ptr.place = some slot.region := by
  unfold NativeTransfer14.receiver at ran
  split at ran
  · obtain ⟨r,loaded,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    unfold NativeLoan14.read at loaded
    obtain ⟨a,live,payload⟩ := Option.bind_eq_some_iff.mp loaded
    obtain ⟨found,same,_⟩ := NativeLoan14.locateLoan_sound live
    simp [registered,NativeLoan14.locate,found,same,payload]
  · contradiction

structure AtBank (limit : Nat) (p : NativeAlphabetGrowth14.Prepared) : Prop where
  a : 0 < p.a.region.capacity → limit ≤ p.a.region.data
  b : 0 < p.b.region.capacity → limit ≤ p.b.region.data
  result : limit ≤ p.result.address
  growth : Above limit p.growth
  owners : Lower limit p.memory

theorem prepared {limit clip} {s : State} {frame kept index upper p}
    (lower : Lower limit s.owners) (starts : limit ≤ header index)
    (ran : NativeAlphabetGrowth14.prepare clip s frame kept index
      (NativeGrowSuffix14.plan (data index) upper 0) = some p) :
    Keeps limit s.bytes p.growth.bytes ∧ AtBank limit p := by
  unfold NativeAlphabetGrowth14.prepare at ran
  obtain ⟨⟨items,after⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · obtain ⟨a,left,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b,right,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨xs,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨ys,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨result,bytes,memory⟩,allocated,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    have high : limit ≤ data index := starts.trans (by unfold data; omega)
    obtain ⟨frame,post⟩ := NativeCoexistFrames14.checked_publish lower starts (fun _ => high) allocated
    obtain ⟨_,allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec allocated
    unfold NativeHeapGuard14.allocatePublish at allocated
    obtain ⟨⟨r,next⟩,res,allocated⟩ := Option.bind_eq_some_iff.mp allocated
    obtain ⟨out,_,same⟩ := Option.bind_eq_some_iff.mp allocated
    have loc := congrArg Place.address (NativeLoan14.allocate_spec res).2.1
    have bound : limit ≤ r.address := loc.symm ▸ starts
    cases same
    exact ⟨frame,⟨(lower _ _ (receiver_region left)).2,(lower _ _ (receiver_region right)).2,
      bound,⟨bound,high,fun a mem => high.trans (NativeGrowSuffix14.plan_floor mem)⟩,post⟩⟩
  · contradiction

theorem published {limit} {p : NativeAlphabetGrowth14.Prepared} {g : NativeGrow14.State} {m}
    (lower : Lower limit p.memory) (head : limit ≤ p.result.address)
    (payload : limit ≤ g.slot.region.data)
    (ran : NativeAlphabetReturn14.publish p g = some m) :
    Lower limit m := by
  unfold NativeAlphabetReturn14.publish at ran
  obtain ⟨a,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · cases ran
    apply lower_frame lower (fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away)
    intro q r eq reg
    simp [registered,NativeLoan14.locate,eq] at reg
    split at reg
    · cases reg
      exact ⟨eq.symm ▸ head,fun _ => payload⟩
    · contradiction
  · contradiction

end RegexRel.SourceMatch.Trust.NativeCoexistGrowth14
