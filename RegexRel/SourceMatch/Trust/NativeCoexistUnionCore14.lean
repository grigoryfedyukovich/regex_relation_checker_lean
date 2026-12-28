module

public import RegexRel.SourceMatch.Trust.NativeCoexistFrameCore14
public import RegexRel.SourceMatch.Trust.NativeLiveUnion14
public import RegexRel.SourceMatch.Trust.NativeClassPool14

/-! A paid member union only changes the checked destination and the two
consumed vectors. This statement follows the selected pool entry and the
actual reservation and frees; it applies to live range loans as well. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistUnion14

open NativeCoexist14 (Keeps Lower)
open NativeCoexistFrames14 (lower_borrowed lower_allocated lower_released lower_freed clear_keeps)
open NativeNormalize14 (registered view)
open NativeClassUpdate14 (Candidate finishCall)
open NativeSuffix14 (header data nextIndex)

def Above (limit : Nat) (c : Candidate) : Prop := limit ≤ c.header ∧ limit ≤ c.data

theorem candidate {limit frontier capacity}
    (enclosed : limit ≤ frontier) :
    Above limit (NativeClassPool14.candidate (nextIndex frontier) capacity) := by
  have head := enclosed.trans (NativeSuffix14.nextIndex_above frontier)
  refine ⟨head,head.trans ?_⟩
  change header (nextIndex frontier) ≤ data (nextIndex frontier)
  unfold data
  omega

private theorem finished {limit k cap f s p q sr rr l r merged live out}
    (lower : Lower limit live)
    (left : registered live p = some sr) (right : registered live q = some rr)
    (ran : finishCall k cap f s p q sr rr l r merged live = some out) :
    Keeps limit merged out.bytes ∧ Lower limit out.memory := by
  unfold finishCall at ran
  obtain ⟨one,releaseLeft,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨two,releaseRight,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨three,freeLeft,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨value,rest⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases value with
  | shared => contradiction
  | owned owner =>
    obtain ⟨installed,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨after,freeRight,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact ⟨(clear_keeps lower left).trans (clear_keeps lower right),
      lower_freed (lower_freed (lower_released (lower_released lower releaseLeft) releaseRight) freeLeft) freeRight⟩

private theorem merged {limit k cap f s p q l sr rr c bytes m out}
    (lower : Lower limit m) (candidate : Above limit c)
    (left : registered m p = some sr) (right : registered m q = some rr)
    (ran : NativeLiveUnion14.merge k cap f s p q l ⟨sr,view p⟩ ⟨rr,view q⟩ c bytes m = some out) :
    Keeps limit bytes out.bytes ∧ Lower limit out.memory := by
  unfold NativeLiveUnion14.merge at ran
  obtain ⟨⟨r,both⟩,borrowed,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  obtain ⟨⟨dst,live⟩,allocated,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,returned,_⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨outBytes,union,finishedRun⟩ := Option.bind_eq_some_iff.mp ran
  have leftBorrowed : registered both p = some sr := by
    rw [(NativeLiveUnion14.loan_view borrowed).2.1]
    exact left
  have rightBorrowed : registered both q = some rr := by
    rw [(NativeLiveUnion14.loan_view borrowed).2.1]
    exact right
  obtain ⟨vacant,_,_,_,frame⟩ := NativeLoan14.allocate_spec allocated
  have leftAway : p.address ≠ c.header := by
    intro eq
    obtain ⟨a,located,_⟩ := NativeHeapGuard14.locate_registered leftBorrowed
    have seen := (NativeLoan14.locate_sound located).1
    simp [eq,vacant] at seen
  have rightAway : q.address ≠ c.header := by
    intro eq
    obtain ⟨a,located,_⟩ := NativeHeapGuard14.locate_registered rightBorrowed
    have seen := (NativeLoan14.locate_sound located).1
    simp [eq,vacant] at seen
  have liveLower := lower_allocated (lower_borrowed lower borrowed) candidate.1
    (fun _ => candidate.2) allocated
  obtain ⟨returnedBytes,returnedLower⟩ := finished liveLower
    ((NativeHeapGuard14.registered_frame (frame p.address leftAway)).trans leftBorrowed)
    ((NativeHeapGuard14.registered_frame (frame q.address rightAway)).trans rightBorrowed) finishedRun
  rw [NativeUnionLoop14.union_eq] at union
  have kept : Keeps limit bytes outBytes := fun j before =>
    NativeMerge14.union_frame union j (.inl (before.trans_le candidate.1)) (.inl (before.trans_le candidate.2))
  exact ⟨kept.trans returnedBytes,returnedLower⟩

theorem executed {limit k cap f s p q sr rr c bytes m out}
    (lower : Lower limit m) (candidate : Above limit c)
    (left : registered m p = some sr) (right : registered m q = some rr)
    (ran : NativeClassUpdate14.execute k cap f s p q ⟨sr,view p⟩ ⟨rr,view q⟩ c bytes m = some out) :
    Keeps limit bytes out.bytes ∧ Lower limit out.memory := by
  cases borrowed : NativeLoan14.borrow m p.address p .shared with
  | none => simp [NativeClassUpdate14.execute,borrowed] at ran
  | some pair =>
    obtain ⟨ptr,after⟩ := pair
    rw [← NativeLiveUnion14.merge_eq borrowed] at ran
    have reg := (NativeLiveUnion14.loan_view borrowed).2.1
    exact merged (lower_borrowed lower borrowed) candidate (reg.symm ▸ left) (reg.symm ▸ right) ran

private theorem selected {pool bytes m a b slots c}
    (ran : NativeClassUpdate14.select pool bytes m a b slots = some c) :
    c ∈ pool := List.mem_of_find?_eq_some ran

theorem checked {limit k cap f s kept pool bytes m out}
    (lower : Lower limit m) (poolAbove : ∀ c ∈ pool, Above limit c)
    (ran : NativeClassGuard14.checkedRun k cap f s kept pool bytes m = some out) :
    Keeps limit bytes out.bytes ∧ Lower limit out.memory := by
  unfold NativeClassGuard14.checkedRun NativeClassUpdate14.run at ran
  split at ran
  · obtain ⟨v,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases v with
    | shared => contradiction
    | owned p =>
      obtain ⟨v,_,ran⟩ := Option.bind_eq_some_iff.mp ran
      cases v with
      | shared => contradiction
      | owned q =>
        obtain ⟨sr,left,ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨rr,right,ran⟩ := Option.bind_eq_some_iff.mp ran
        dsimp only at ran
        split at ran
        · obtain ⟨xs,_,ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨ys,_,ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨c,picked,ran⟩ := Option.bind_eq_some_iff.mp ran
          have member := (List.mem_filter.mp (selected picked)).1
          exact executed lower (poolAbove c member) left right ran
        · contradiction
  · contradiction

theorem invoked {limit k cap f s kept pool bytes m out}
    (lower : Lower limit m) (poolAbove : ∀ c ∈ pool, Above limit c)
    (ran : NativeLiveUnion14.invoke k cap f s kept pool bytes m = some out) :
    Keeps limit bytes out.bytes ∧ Lower limit out.memory := by
  unfold NativeLiveUnion14.invoke at ran
  obtain ⟨v,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases v with
  | shared => contradiction
  | owned p =>
    obtain ⟨v,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases v with
    | shared => contradiction
    | owned q =>
      obtain ⟨v,_,ran⟩ := Option.bind_eq_some_iff.mp ran
      cases v with
      | owned => contradiction
      | shared ptr =>
        obtain ⟨sr,left,ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨rr,right,ran⟩ := Option.bind_eq_some_iff.mp ran
        dsimp only at ran
        split at ran
        · obtain ⟨xs,_,ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨ys,_,ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨c,picked,ran⟩ := Option.bind_eq_some_iff.mp ran
          have member := (List.mem_filter.mp (selected picked)).1
          exact merged lower (poolAbove c member) left right ran
        · contradiction

end RegexRel.SourceMatch.Trust.NativeCoexistUnion14
