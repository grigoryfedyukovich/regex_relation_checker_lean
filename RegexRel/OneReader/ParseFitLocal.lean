import RegexRel.OneReader.MirRun

/-! A frame with bounded writes preserves the entire parent region.
This also covers successful drops, which clear a local after the
destructor service has returned. -/
namespace RegexRel.OneReader.ClosedRegistry.ParseFit
set_option maxHeartbeats 4000000

def SameAbove (k : Nat) (s t : Store) : Prop := ∀ i ≥ k, t i = s i

theorem SameAbove.refl (k : Nat) (s : Store) : SameAbove k s s := fun _ _ => rfl

theorem SameAbove.trans {k s t u} (st : SameAbove k s t) (tu : SameAbove k t u) :
    SameAbove k s u := fun i hi => (tu i hi).trans (st i hi)

theorem SameAbove.set {k s} {j : Nat} (local_ : j < k) (value : Val) :
    SameAbove k s (s.set j value) := by
  intro i hi
  have different : i ≠ j := by omega
  simp [Store.set,different]

def localDest (k : Nat) (d : Loc) : Bool := d.path.isEmpty && decide (d.base < k)

theorem localDest_shape {k d} (yes : localDest k d = true) :
    d.path = [] ∧ d.base < k := by
  simpa [localDest,Bool.and_eq_true] using yes

theorem store_local {k d s v t} (fits : localDest k d = true)
    (h : store s d v = some t) : SameAbove k s t := by
  rcases d with ⟨j,path⟩
  obtain ⟨rfl,range⟩ := localDest_shape fits
  change some (s.set j v) = some t at h
  cases h
  exact SameAbove.set range _

def localAssignments (k : Nat) (b : List (Loc × Rhs)) :=
  b.all fun x => localDest k x.1

theorem assigns_local {k b w s t} (fits : localAssignments k b = true)
    (h : assignAll w s b = some t) : SameAbove k s t := by
  induction b generalizing s with
  | nil =>
    cases h
    exact SameAbove.refl _ _
  | cons a b ih =>
    obtain ⟨d,r⟩ := a
    obtain ⟨slot,tail⟩ := Bool.and_eq_true_iff.mp fits
    simp only [assignAll,List.foldlM_cons,Bind.bind] at h
    obtain ⟨u,step,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,_,write⟩ := Option.bind_eq_some_iff.mp step
    exact (store_local slot write).trans (ih tail rest)

def localEnd (k : Nat) : End → Bool
  | .drop dest _ | .call dest _ _ _ => localDest k dest
  | _ => true

def CallsLocal (k : Nat) (w : World) : Prop :=
  ∀ {name args s out t}, w.call name args s = some (out,t) → SameAbove k s t

theorem next_local {k w last s pc t} (calls : CallsLocal k w)
    (fits : localEnd k last = true) (h : last.next w s = some (pc,t)) :
    SameAbove k s t := by
  cases last with
  | ret | stop => contradiction
  | goto n =>
    cases h
    exact SameAbove.refl _ _
  | switch arg arms other =>
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨word,_,h⟩ := h
    split at h
    · cases h
      exact SameAbove.refl _ _
    · obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact SameAbove.refl _ _
  | check want arg n =>
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨word,_,h⟩ := h
    split at h
    · cases h
      exact SameAbove.refl _ _
    · contradiction
  | call d n vs j =>
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨args,_,⟨out,u⟩,answered,v,written,same⟩ := h
    cases same
    exact (calls answered).trans (store_local fits written)
  | drop d j =>
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at h
    obtain ⟨args,_,⟨out,u⟩,answered,done⟩ := h
    obtain ⟨slot,path⟩ := d
    obtain ⟨rfl,range⟩ := localDest_shape fits
    unfold finishDrop at done
    split at done
    · rename_i after paired
      have same : u = after := congrArg Prod.snd paired
      subst after
      change some (j,u.set slot .released) = some (pc,t) at done
      cases done
      exact (calls answered).trans (SameAbove.set range _)
    · contradiction

def localBody (k : Nat) (code : List Code) : Bool :=
  code.all fun c => localAssignments k c.body && localEnd k c.last

theorem run_local {k w code fuel pc s t} (calls : CallsLocal k w)
    (fits : localBody k code = true) (ran : run w code fuel pc s = some t) :
    SameAbove k s t := by
  induction fuel generalizing pc s with
  | zero => contradiction
  | succ fuel ih =>
    simp only [run,Bind.bind,Option.bind_eq_some_iff] at ran
    obtain ⟨block,found,u,steps,rest⟩ := ran
    have shape := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fits block (List.mem_of_getElem? found))
    have frame := assigns_local shape.1 steps
    split at rest
    · cases rest
      exact frame
    · obtain ⟨⟨dest,v⟩,next,ret⟩ := Option.bind_eq_some_iff.mp rest
      exact frame.trans ((next_local calls shape.2 next).trans (ih ret))

theorem localBody_raise {k m code} (ok : localBody k code = true) (le : k ≤ m) :
    localBody m code = true := by
  have up : ∀ d, localDest k d = true → localDest m d = true := by
    intro d yes
    obtain ⟨nil,lt⟩ := localDest_shape yes
    simp [localDest,nil,Nat.lt_of_lt_of_le lt le]
  apply List.all_eq_true.mpr
  intro b inside
  obtain ⟨written,last⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok b inside)
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun a mem => up a.1 (List.all_eq_true.mp written _ mem)),?_⟩
  cases h : b.last <;> rw [h] at last <;> first | exact up _ last | rfl

end RegexRel.OneReader.ClosedRegistry.ParseFit
