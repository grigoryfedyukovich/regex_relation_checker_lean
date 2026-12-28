module

public import RegexRel.SourceMatch.Trust.NativeCensus14
public import RegexRel.SourceMatch.Trust.NativeClassGuard14
public import RegexRel.SourceMatch.Trust.NativeLiveUnion14

/-! A completed class union removes both of its input owners and keeps
exactly the registered owner returned through the captured destination. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassCensusUpdate14

open NativeCensusRegistry14 (Exact)
open NativeClassUpdate14 (Kind finishCall reservations)
open NativeLoan14 (Place)
open NativeNormalize14 (Memory)
open NativeFrame14 (Stack setCell)
open NativeSetCall14 (Value)

structure Updated (f : NativeFrame14.Region) (kept : List Place)
    (out : NativeClassUpdate14.Result) : Prop where
  exact : Exact out.memory (out.owner :: kept)
  slot : out.stack (f.base+9) = .initialized (.owned out.owner)

theorem drop_head {m t : Memory} {p : Place} {kept}
    (exactly : Exact m (p :: kept))
    (ran : NativeLoan14.free m p.address p = some t) : Exact t kept := by
  obtain ⟨_, empty, _, frame⟩ := NativeLoan14.free_spec ran
  have result := exactly.remove empty frame
  rwa [exactly.without_head] at result

private theorem destination_ne (k : Kind) : k.site.dst ≠ 9 := by cases k <;> decide

theorem finished {k cap f returned old item sr rr l r merged live result dst kept}
    (exactly : Exact live (dst :: item :: old :: kept))
    (slot : returned (f.base+k.site.dst) = .initialized (.owned dst))
    (ran : finishCall k cap f returned old item sr rr l r merged live = some result) :
    Updated f kept result := by
  unfold finishCall at ran
  obtain ⟨_, releasedLeft, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, released, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, retiredLeft, ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  obtain ⟨⟨value, _⟩, fetched, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases value with
  | shared => contradiction
  | owned owner =>
    obtain ⟨_, installed, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, retiredRight, same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    obtain ⟨_, read, _⟩ := NativeFrame14.fetch_move_storage fetched
    have address : f.base + k.site.dst ≠ f.base + 9 := by
      have different := destination_ne k
      omega
    simp only [setCell, address, ite_false, slot] at read
    cases read
    have afterRelease := NativeCensusRegistry14.release_exact
      (NativeCensusRegistry14.release_exact exactly releasedLeft) released
    have reordered := (List.Perm.swap old item kept).cons dst |>.trans
      (List.Perm.swap old dst (item :: kept))
    have left := drop_head (afterRelease.perm reordered) retiredLeft
    refine ⟨drop_head (left.perm (List.Perm.swap item dst kept)) retiredRight, ?_⟩
    obtain ⟨_, _, slot⟩ := NativeFrame14.init_storage installed
    have different : 9 ≠ k.itemOwner := by cases k <;> decide
    simp [slot, setCell, different]

private theorem returned_slot {k cap f stack bytes m out next final dst}
    (ran : NativeSetCall14.call k.site cap f stack (reservations k f dst) bytes m =
      some (out, final, next)) :
    final (f.base+k.site.dst) = .initialized (.owned dst) := by
  obtain ⟨_, _, _, _, _, p, _, _, location, _, installed, _⟩ := NativeSetCall14.storage ran
  have same : p = dst := by simpa [reservations, eq_comm] using location
  simp [installed, same, setCell]

theorem merged {k cap f s old item ptr a b candidate bytes m out kept}
    (exactly : Exact m (item :: old :: kept))
    (ran : NativeLiveUnion14.merge k cap f s old item ptr a b candidate bytes m = some out) :
    Updated f kept out := by
  unfold NativeLiveUnion14.merge at ran
  obtain ⟨⟨_, _⟩, borrowed, ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  obtain ⟨⟨_, _⟩, allocated, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _, _⟩, called, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, finishedRun⟩ := Option.bind_eq_some_iff.mp ran
  have afterBorrow := (NativeCensusRegistry14.borrowed exactly borrowed).1
  have afterAlloc := (NativeCensusRegistry14.allocated afterBorrow allocated).1
  exact finished afterAlloc (returned_slot called) finishedRun

theorem executed {k cap f s old item a b candidate bytes m out kept}
    (exactly : Exact m (item :: old :: kept))
    (ran : NativeClassUpdate14.execute k cap f s old item a b candidate bytes m = some out) :
    Updated f kept out := by
  cases loan : NativeLoan14.borrow m old.address old .shared with
  | none => simp [NativeClassUpdate14.execute, loan] at ran
  | some data =>
    obtain ⟨ptr, live⟩ := data
    rw [← NativeLiveUnion14.merge_eq loan] at ran
    exact merged (NativeCensusRegistry14.borrowed exactly loan).1 ran

theorem updated {k cap f s pool bytes m out old item kept}
    (exactly : Exact m (item :: old :: kept))
    (left : (s (f.base+9)).value = some (.owned old))
    (right : (s (f.base+k.itemOwner)).value = some (.owned item))
    (ran : NativeClassUpdate14.run k cap f s pool bytes m = some out) :
    Updated f kept out := by
  unfold NativeClassUpdate14.run at ran
  split at ran
  · simp only [left, right, Option.bind_some, Bind.bind] at ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      exact executed exactly ran
    · contradiction
  · contradiction

theorem invoked {k cap f s pool bytes m out old item kept}
    (exactly : Exact m (item :: old :: kept))
    (left : (s (f.base+9)).value = some (.owned old))
    (right : (s (f.base+k.itemOwner)).value = some (.owned item))
    (ran : NativeLiveUnion14.invoke k cap f s kept pool bytes m = some out) :
    Updated f kept out := by
  unfold NativeLiveUnion14.invoke at ran
  simp only [left, right, Option.bind_some, Bind.bind] at ran
  obtain ⟨value, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases value with
  | owned => contradiction
  | shared ptr =>
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      exact merged exactly ran
    · contradiction

end RegexRel.SourceMatch.Trust.NativeClassCensusUpdate14
