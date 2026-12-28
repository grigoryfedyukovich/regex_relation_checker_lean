module

public import RegexRel.SourceMatch.Trust.NativeClassPaid14

/-! Recover the entire halt path from the first cut on a paid publication.
A typed operation may stop only in the context of the cut it actually
requested. This makes erasure injective on both publication executions. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassPath14
open MirPaid14 (Exec Meter lift)
open MirNormalization14 (WordInterval Vector)
open MirBorrow14 (Ref)
open MirInterval14 (U32)
open ParserClassTimeline (Cut)
open MirPaidClassPublish14

def Scoped (m : Meter) (x : Exec α) : Prop :=
  ∀ h, x.output = .error h → h.path = Journal.context h.cut :: m.parents

theorem plain (m : Meter) (x : Option α) : Scoped m (lift x) := by
  intro h e
  contradiction

theorem ok (m : Meter) (x : α) : Scoped m (MirPaid14.pure x) := plain _ _

theorem bind {m : Meter} {x : Exec α} {k : α → Exec β}
    (first : Scoped m x) (next : ∀ a, Scoped m (k a)) : Scoped m (MirPaid14.bind x k) := by
  intro h e
  rcases x with ⟨xs,f|v⟩
  · cases e
    exact first _ rfl
  · cases v with
    | none => contradiction
    | some a => exact next a h e

theorem issue {m : Meter} {op : Cut} {k : Unit → Exec α}
    (next : Scoped m (k ())) : Scoped m (Journal.issue m.fails m.parents op k) := by
  unfold Journal.issue
  split
  · intro h e
    cases e
    rfl
  · exact next

theorem reserve_ok {m : Meter} {cursor slots : Nat} {stage : ClassPublicationTimeline.Stage}
    {k : Unit → Exec α} (next : Scoped m (k ())) :
    Scoped m (reserve m cursor stage slots k) := issue next

theorem gates_ok (m : Meter) (xs : List Cut) (x : α) :
    Scoped m (NativeClassGates14.gates m xs x) := by
  induction xs with
  | nil => exact ok _ _
  | cons c cs ih =>
    unfold NativeClassGates14.gates
    rw [Journal.walk]
    apply issue
    exact ih

theorem recover {m : Meter} {x y : Exec α} (l : Scoped m x) (r : Scoped m y)
    (eq : x.erase = y.erase) : x = y := by
  rcases x with ⟨xs,f|a⟩ <;> rcases y with ⟨ys,g|b⟩
  · change ClassLiveReceipt.Receipt.mk xs (.error f.cut : Except Cut (Option _)) =
      ClassLiveReceipt.Receipt.mk ys (.error g.cut) at eq
    have lf := l f rfl
    have rg := r g rfl
    rcases f with ⟨c,p⟩
    rcases g with ⟨d,q⟩
    cases eq
    simp only at lf rg
    rw [lf,rg]
  · cases eq
  · cases eq
  · cases eq
    rfl

variable (m : Meter) (cursor raw dom : Nat)

theorem emit_ok (out : Vector) (lo hi : U32) :
    Scoped m (emit m cursor raw dom out lo hi) := by
  unfold emit
  split
  · split
    · exact plain _ _
    · apply reserve_ok
      exact plain _ _
  · exact plain _ _

theorem intersect_ok (xs ys : List WordInterval) (n i j : Nat) (out : Vector) :
    Scoped m (intersection m cursor raw dom xs ys n i j out) := by
  induction n generalizing i j out with
  | zero => exact plain _ _
  | succ n ih =>
    rw [intersection]
    split
    · apply bind (plain m _)
      intro a
      apply bind (plain m _)
      intro b
      dsimp only
      split
      · apply bind (emit_ok _ _ _ _ _ _ _)
        intro next
        split <;> split <;> first | exact ih _ _ _ | exact plain _ _
      · apply bind (ok _ _)
        intro next
        split <;> split <;> first | exact ih _ _ _ | exact plain _ _
    · exact ok _ _

theorem scan_ok (n : Nat) (it out : Vector) (cur ending : U32) :
    Scoped m (scan m cursor raw dom n it out cur ending) := by
  induction n generalizing it out cur with
  | zero => exact plain _ _
  | succ n ih =>
    rw [scan]
    apply bind (plain m _)
    rintro ⟨tail,_|removed⟩
    · dsimp only [remaining]
      split
      · exact emit_ok _ _ _ _ _ _ _
      · exact ok _ _
    · dsimp only
      split
      · exact ih _ _ _
      · apply bind
        · unfold before
          split
          · split
            · exact emit_ok _ _ _ _ _ _ _
            · exact plain _ _
          · exact ok _ _
        · intro next
          split
          · exact ok _ _
          · exact ih _ _ _

theorem subtract_ok (removed : List WordInterval) (n : Nat) (it out : Vector) :
    Scoped m (subtraction m cursor raw dom removed n it out) := by
  induction n generalizing it out with
  | zero => exact plain _ _
  | succ n ih =>
    rw [subtraction]
    apply bind (plain m _)
    rintro ⟨tail,_|source⟩
    · exact ok _ _
    · dsimp only
      apply bind (scan_ok _ _ _ _ _ _ _ _ _)
      exact fun next => ih _ next

theorem publish_ok (acc domain : Vector) (ar dr : Ref) (out : Vector) :
    Scoped m (publishResult m cursor raw acc domain ar dr out) := by
  unfold publishResult
  apply bind (plain m _)
  intro xs
  apply reserve_ok
  apply bind (plain m _)
  intro dead
  apply reserve_ok
  apply bind (plain m _)
  rintro ⟨temp,words⟩
  apply reserve_ok
  apply bind (plain m _)
  intro deadAcc
  exact ok _ _

theorem run_ok (code : ClassCompilation.Program) (owner : Nat) (mode : Alphabet)
    (invert : Bool) (s : MirPaidClassUnion14.State) :
    Scoped m (MirPaidClassPublish14.run m code cursor owner mode invert s) := by
  unfold MirPaidClassPublish14.run
  apply bind (plain m _)
  rintro ⟨ar,acc⟩
  apply bind
  · rw [domain_exact]
    exact gates_ok _ _ _
  intro domVec
  apply bind (plain m _)
  rintro ⟨dr,owned⟩
  apply bind (plain m _)
  intro rawItems
  apply bind (plain m _)
  intro domItems
  apply bind (plain m _)
  intro action
  cases action <;> dsimp only
  all_goals
    apply bind
    · first | exact intersect_ok _ _ _ _ _ _ _ _ _ _ | exact subtract_ok _ _ _ _ _ _ _ _
    · intro result
      exact publish_ok _ _ _ _ _ _ _ _

end RegexRel.SourceMatch.Trust.NativeClassPath14
