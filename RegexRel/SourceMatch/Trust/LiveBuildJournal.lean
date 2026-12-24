module

/-! The common journal records an admitted cut before taking its continuation.
The reference follows all continuations and appears only in specifications. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LiveBuild

inductive Phase where
  | parse | size | build | search | replay | report
  deriving DecidableEq, Repr

inductive Fault (Cut : Type) where
  | denied (cut : Cut)
  | invalidDomain

def Fault.map (tag : Cut → Next) : Fault Cut → Fault Next
  | .denied cut => .denied (tag cut)
  | .invalidDomain => .invalidDomain

structure Receipt (Cut α : Type) where
  paid : List Cut
  output : Except (Fault Cut) α

def Receipt.prepend (xs : List Cut) (r : Receipt Cut α) : Receipt Cut α :=
  ⟨xs ++ r.paid,r.output⟩

def Receipt.map (finish : α → β) (r : Receipt Cut α) : Receipt Cut β :=
  ⟨r.paid,r.output.map finish⟩

theorem Receipt.map_map (g : β → γ) (f : α → β) (r : Receipt Cut α) :
    (r.map f).map g = r.map (fun a => g (f a)) := by
  rcases r with ⟨paid,err|value⟩ <;> rfl

def Receipt.tag (tag : Cut → Next) (r : Receipt Cut α) : Receipt Next α :=
  ⟨r.paid.map tag,r.output.mapError (Fault.map tag)⟩

inductive Plan (Cut α : Type) where
  | done (out : Option α)
  | issue (cut : Cut) (resume : Unit → Plan Cut α)

def Plan.walk : List Cut → (Unit → Plan Cut α) → Plan Cut α
  | [], resume => resume ()
  | cut :: rest, resume => .issue cut fun _ => walk rest resume

def Plan.mapCuts (tag : Cut → Next) : Plan Cut α → Plan Next α
  | .done out => .done out
  | .issue cut resume => .issue (tag cut) fun u => mapCuts tag (resume u)

def Plan.mapValue (finish : α → β) : Plan Cut α → Plan Cut β
  | .done out => .done (out.map finish)
  | .issue cut resume => .issue cut fun u => mapValue finish (resume u)

def Plan.run (denied : Cut → Bool) : Plan Cut α → Receipt Cut α
  | .done none => ⟨[],.error .invalidDomain⟩
  | .done (some x) => ⟨[],.ok x⟩
  | .issue cut resume =>
    if denied cut then ⟨[],.error (.denied cut)⟩
    else (run denied (resume ())).prepend [cut]

def Plan.reference : Plan Cut α → List Cut
  | .done _ => []
  | .issue cut resume => cut :: (resume ()).reference

theorem Plan.reference_walk (cuts : List Cut) (resume : Unit → Plan Cut α) :
    (walk cuts resume).reference = cuts ++ (resume ()).reference := by
  induction cuts with
  | nil => rfl
  | cons cut rest ih => simp [walk,reference,ih]

theorem Plan.reference_mapCuts (tag : Cut → Next) (plan : Plan Cut α) :
    (plan.mapCuts tag).reference = plan.reference.map tag := by
  induction plan with
  | done out => rfl
  | issue cut resume ih => simp [mapCuts,reference,ih]

theorem Plan.run_mapCuts (tag : Cut → Next) (deny : Next → Bool) (plan : Plan Cut α) :
    (plan.mapCuts tag).run deny = (plan.run (fun c => deny (tag c))).tag tag := by
  induction plan with
  | done out => cases out <;> rfl
  | issue cut resume ih =>
    cases h : deny (tag cut) <;>
      simp [mapCuts,run,h,ih,Receipt.prepend,Receipt.tag,Except.mapError,Fault.map]

theorem Plan.run_mapValue (finish : α → β) (deny : Cut → Bool) (plan : Plan Cut α) :
    (plan.mapValue finish).run deny = (plan.run deny).map finish := by
  induction plan with
  | done out => cases out <;> rfl
  | issue cut resume ih =>
    cases h : deny cut <;> simp [mapValue,run,h,ih,Receipt.prepend,Receipt.map,Except.map]

theorem Plan.run_walk_admitted (deny : Cut → Bool) (cuts : List Cut) (resume : Unit → Plan Cut α)
    (admitted : ∀ c ∈ cuts, deny c = false) :
    (walk cuts resume).run deny = ((resume ()).run deny).prepend cuts := by
  induction cuts with
  | nil => rfl
  | cons c cs ih =>
    have first := admitted c (by simp)
    have tail := ih (fun d hd => admitted d (List.mem_cons_of_mem _ hd))
    simp [walk,run,first,tail,Receipt.prepend]

def FirstDenial (denied : Cut → Bool) (reference paid : List Cut) (cut : Cut) : Prop :=
  (∃ rest, reference = paid ++ cut :: rest) ∧
    (∀ earlier ∈ paid, denied earlier = false) ∧ denied cut = true

theorem Plan.first_denial (denied : Cut → Bool) (plan : Plan Cut α)
    (paid : List Cut) (cut : Cut) :
    plan.run denied = ⟨paid,.error (.denied cut)⟩ ↔
      FirstDenial denied plan.reference paid cut := by
  induction plan generalizing paid with
  | done out => cases out <;> simp [run,FirstDenial,reference]
  | issue first resume ih =>
    cases check : denied first with
    | true =>
      cases paid with
      | nil =>
        simp [run,FirstDenial,reference,check]
        rintro rfl
        exact check
      | cons head rest =>
        constructor
        · simp [run,check]
        · rintro ⟨⟨later,ordered⟩,admitted,_⟩
          have eq : first = head := List.head_eq_of_cons_eq ordered
          exact False.elim (by simpa [← eq,check] using admitted head (by simp))
    | false =>
      cases paid with
      | nil =>
        constructor
        · simp [run,check,Receipt.prepend]
        · rintro ⟨⟨later,ordered⟩,_,bad⟩
          have eq : first = cut := List.head_eq_of_cons_eq ordered
          rw [← eq,check] at bad
          cases bad
      | cons head rest =>
        constructor
        · intro stopped
          cases ran : (resume ()).run denied with
          | mk prior out =>
            simp only [run,check,Bool.false_eq_true,↓reduceIte,ran,Receipt.prepend,
              List.singleton_append,Receipt.mk.injEq,List.cons.injEq] at stopped
            obtain ⟨⟨rfl,rfl⟩,rfl⟩ := stopped
            obtain ⟨⟨later,ordered⟩,admitted,bad⟩ := (ih () prior).mp ran
            refine ⟨⟨later,by simp [reference,ordered]⟩,?_,bad⟩
            intro earlier found
            rcases List.mem_cons.mp found with rfl | found
            · exact check
            · exact admitted earlier found
        · rintro ⟨⟨later,ordered⟩,admitted,bad⟩
          have heads : first = head ∧ (resume ()).reference = rest ++ cut :: later :=
            List.cons.inj (show first :: (resume ()).reference = head :: (rest ++ cut :: later) from ordered)
          have tail := (ih () rest).mpr ⟨⟨later,heads.2⟩,
            fun earlier found => admitted earlier (List.mem_cons_of_mem _ found),bad⟩
          have admittedHead := admitted head (by simp)
          simp [run,tail,Receipt.prepend,heads.1,admittedHead]

theorem Plan.run_success {denied : Cut → Bool} {plan : Plan Cut α} {paid : List Cut} {x : α}
    (finished : plan.run denied = ⟨paid,.ok x⟩) :
    paid = plan.reference ∧ ∀ cut ∈ paid, denied cut = false := by
  induction plan generalizing paid with
  | done out =>
    cases out with
    | none => cases finished
    | some y => cases finished; simp [reference]
  | issue first resume ih =>
    cases check : denied first with
    | true => simp [run,check] at finished
    | false =>
      cases ran : (resume ()).run denied with
      | mk prior out =>
        simp only [run,check,Bool.false_eq_true,↓reduceIte,ran,Receipt.prepend,
          List.singleton_append,Receipt.mk.injEq] at finished
        obtain ⟨rfl,rfl⟩ := finished
        obtain ⟨same,ok⟩ := ih () ran
        refine ⟨congrArg (first :: ·) same,?_⟩
        intro cut found
        rcases List.mem_cons.mp found with rfl | found
        · exact check
        · exact ok _ found

end RegexRel.SourceMatch.Trust.LiveBuild
