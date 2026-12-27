module

public import RegexRel.SourceMatch.Trust.NativeHistory14
public import RegexRel.SourceMatch.Trust.NativeClassGuard14

/-! Reusable parser locals. The copied right reference is still physically
present when the loop repeats, but it has expired. The inactive branch can
still contain its previous copy. Future allocations cannot revive it. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassLocals14
open NativeClassUpdate14
open NativeFrame14 (Stack Region Cell setCell)
open NativeSetCall14 (Value)
open NativeLoan14 (Place Pointer)
open NativeNormalize14 (Memory)
open NativeHistory14 (Future Gone Expired)

def deadCell (m : Memory) : Cell Value → Prop
  | .vacant | .moved => True
  | .initialized (.owned _) => False
  | .initialized (.shared l) => Expired m l

theorem deadCell.later {m t : Memory} {v} (dead : deadCell m v)
    (next : Future m t) : deadCell t v := by
  cases v with
  | vacant | moved => trivial
  | initialized x =>
    cases x with
    | owned => contradiction
    | shared => exact NativeHistory14.Expired.later dead next

theorem deadCell.reference {m : Memory} {v} (dead : deadCell m v) :
    referenceLocal v = true := by
  cases v with
  | vacant | moved => rfl
  | initialized x => cases x <;> first | rfl | contradiction

structure Idle (cap : Nat) (f : Region) (s : Stack Value) (m : Memory) (p : Place) : Prop where
  fits : f.within cap
  slots : 95 ≤ f.slots
  owner : s (f.base+9) = .initialized (.owned p)
  source : ∀ k : Kind, s (f.base+k.itemOwner) = .vacant
  result : ∀ k : Kind, (s (f.base+k.site.dst)).value = none
  lhs : ∀ k : Kind, deadCell m (s (f.base+k.site.left))
  rhs : ∀ k : Kind, deadCell m (s (f.base+k.site.right))

def start (f : Region) (p : Place) : Stack Value :=
  setCell (fun _ => .vacant) (f.base+9) (.initialized (.owned p))

theorem boot {cap f} (fits : Region.within f cap) (slots : 95 ≤ f.slots)
    (m : Memory) (p : Place) : Idle cap f (start f p) m p := by
  refine ⟨fits,slots,by simp [start,setCell],?_,?_,?_,?_⟩ <;>
    intro k <;> cases k <;>
    simp [start,setCell,Kind.itemOwner,Kind.site,deadCell,Cell.value]

theorem Idle.later {cap f s m t p} (idle : Idle cap f s m p)
    (next : Future m t) : Idle cap f s t p :=
  ⟨idle.fits,idle.slots,idle.owner,idle.source,idle.result,
    fun k => (idle.lhs k).later next,fun k => (idle.rhs k).later next⟩

def install (k : Kind) (f : Region) (s : Stack Value) (q : Place) :=
  setCell s (f.base+k.itemOwner) (.initialized (.owned q))

theorem install_init {cap f s m p} (idle : Idle cap f s m p) (k : Kind) (q : Place) :
    NativeFrame14.init cap f s k.itemOwner (.owned q) = some (install k f s q) := by
  have inside : k.itemOwner < f.slots := by
    have := idle.slots
    cases k <;> simp [Kind.itemOwner] <;> omega
  rw [NativeFrame14.init, NativeFrame14.locate_of_within idle.fits inside]
  simp [idle.source,Cell.value,install]

theorem install_ready {cap f s m p} (idle : Idle cap f s m p) (k : Kind) (q : Place) :
    readyFrame k cap f (install k f s q) ∧
    install k f s q (f.base+9) = .initialized (.owned p) ∧
    install k f s q (f.base+k.itemOwner) = .initialized (.owned q) := by
  have h := idle.slots
  have left := (idle.lhs k).reference
  have right := (idle.rhs k).reference
  have res := idle.result k
  cases k <;> simp [readyFrame,install,setCell,Kind.site,Kind.itemOwner,idle.owner,
    idle.fits] at left right res ⊢ <;> exact ⟨by omega,by omega,by omega,by omega,by omega,left,right,res⟩

variable {im : Input raw manifest} {i : Initial k cap f s bytes m}
  {c : Candidate} {out : Result}

theorem future (effect : Effect im i c out) : Future m out.memory := by
  refine ⟨by rw [effect.nextId]; omega,?_⟩
  intro j a slot past
  by_cases old : j = i.oldHeader
  · subst j
    simp [effect.retired.1] at slot
  by_cases item : j = i.itemHeader
  · subst j
    simp [effect.retired.2] at slot
  by_cases dest : j = c.header
  · subst j
    have reg := effect.registered
    rw [effect.owner] at reg
    obtain ⟨b,h,_⟩ := Option.bind_eq_some_iff.mp reg
    obtain ⟨found,eq⟩ := NativeLoan14.locate_sound h
    cases slot.symm.trans found
    have same : a.id = m.nextId := congrArg Place.id eq
    omega
  · exact ⟨a,(effect.memoryFrame j dest old item).symm.trans slot,
      NativeHistory14.Follows.refl _⟩

theorem retired (valid : NativeRegistry14.Valid m) (effect : Effect im i c out) :
    Gone out.memory i.old ∧ Gone out.memory i.item := by
  have x := NativeRegistry14.id_lt_nextId valid i.oldFound
  have y := NativeRegistry14.id_lt_nextId valid i.itemFound
  constructor
  · refine ⟨?_,?_⟩
    · change i.oldAllocation.id < _
      rw [effect.nextId]
      omega
    · intro a h
      change out.memory.atAddress i.oldHeader = _ at h
      simp [effect.retired.1] at h
  · refine ⟨?_,?_⟩
    · change i.itemAllocation.id < _
      rw [effect.nextId]
      omega
    · intro a h
      change out.memory.atAddress i.itemHeader = _ at h
      simp [effect.retired.2] at h

theorem other_branch {k j : Kind} (ne : j ≠ k) :
    ∀ x, ∀ (_mem : x ∈ [j.itemOwner,j.site.dst,j.site.left,j.site.right]), x ≠ k.itemOwner ∧
      ∀ n ∈ sourceLocals k, x ≠ n := by
  cases k <;> cases j <;> first | contradiction | decide

theorem again {cap f s m p q} (idle : Idle cap f s m p) (k : Kind)
    {i : Initial k cap f (install k f s q) bytes m} (valid : NativeRegistry14.Valid m)
    (effect : Effect im i c out) :
    Idle cap f out.stack out.memory out.owner := by
  have step := future effect
  have frame : ∀ j : Kind, j ≠ k → ∀ x ∈ [j.itemOwner,j.site.dst,j.site.left,j.site.right],
      out.stack (f.base+x) = s (f.base+x) := by
    intro j ne x mem
    obtain ⟨h,away⟩ := other_branch ne x mem
    rw [effect.stackFrame _ (fun n e => fun eq => away n e (Nat.add_left_cancel eq))]
    simp [install,setCell,h]
  refine ⟨idle.fits,idle.slots,effect.accumulator,?_,?_,?_,?_⟩
  · intro j
    by_cases same : j = k
    · subst j
      exact effect.droppedItem
    rw [frame j same j.itemOwner (by simp),idle.source]
  · intro j
    by_cases same : j = k
    · subst j
      rw [effect.movedReturn]
      rfl
    rw [frame j same j.site.dst (by simp),idle.result]
  · intro j
    by_cases same : j = k
    · subst j
      rw [effect.movedLoan]
      trivial
    rw [frame j same j.site.left (by simp)]
    exact (idle.lhs j).later step
  · intro j
    by_cases same : j = k
    · subst j
      rw [effect.staleCopy]
      exact NativeHistory14.Gone.expired (retired valid effect).2
    rw [frame j same j.site.right (by simp)]
    exact (idle.rhs j).later step

end RegexRel.SourceMatch.Trust.NativeClassLocals14
