import RegexRel.OneReader.MirRun
import RegexRel.SourceMatch.Trust.LiveBuildJournal

/-! Allocation-aware execution. The callback for a call supplies a suspended
plan, so its requests can be refused before it publishes its return value or
any caller-visible writes. The plan is the one used for Match first denial.
No request is inferred from an address or presumed to succeed. -/
namespace RegexRel.OneReader.Journal
open SourceMatch.Trust.LiveBuild (Plan FirstDenial Receipt)
variable {C A B : Type}

def bindPlan (p : Plan C A) (k : A → Plan C B) : Plan C B :=
  match p with
  | .done none => .done none
  | .done (some a) => k a
  | .issue cut rest => .issue cut (fun _ => bindPlan (rest ()) k)

def erase : Plan C A → Option A
  | .done out => out
  | .issue _ rest => erase (rest ())

theorem erase_bind (p : Plan C A) (k : A → Plan C B) :
    erase (bindPlan p k) = (erase p).bind (fun a => erase (k a)) := by
  induction p with
  | done out => cases out <;> rfl
  | issue c rest ih => exact ih ()

theorem reference_bind (p : Plan C A) (k : A → Plan C B) :
    (bindPlan p k).reference = p.reference ++
      match erase p with | none => [] | some a => (k a).reference := by
  induction p with
  | done out => cases out <;> rfl
  | issue c rest ih => simp only [bindPlan,Plan.reference,erase,ih,List.cons_append]

theorem bind_stops (p : Plan C A) (k : A → Plan C B) (deny : C → Bool) (paid : List C) (cut : C)
    (h : p.run deny = ⟨paid,.error (.denied cut)⟩) :
    (bindPlan p k).run deny = ⟨paid,.error (.denied cut)⟩ := by
  rw [Plan.first_denial,reference_bind]
  obtain ⟨⟨tail,eq⟩,earlier,refused⟩ := (Plan.first_denial _ _ _ _).mp h
  refine ⟨⟨tail ++ (match erase p with | none => [] | some a => (k a).reference),?_⟩,earlier,refused⟩
  rw [eq,List.append_assoc,List.cons_append]

theorem run_admitted (p : Plan C A) (deny : C → Bool)
    (funded : ∀ c ∈ p.reference, deny c = false) :
    p.run deny = ⟨p.reference, match erase p with
      | some a => .ok a | none => .error .invalidDomain⟩ := by
  induction p with
  | done out => cases out <;> rfl
  | issue c rest ih =>
    have first := funded c (by simp [Plan.reference])
    have more := ih () fun d h => funded d (by simp [Plan.reference,h])
    simp only [Plan.run,first,Bool.false_eq_true,↓reduceIte,more,Receipt.prepend,
      List.singleton_append,Plan.reference,erase]

/-- The external or recursively linked service generates its own requests. -/
abbrev Service (C : Type) := String → List Val → Store → Plan C (Val × Store)

def next (w : World) (service : Service C) (s : Store) (last : End) : Plan C (Nat × Store) :=
  match last with
  | .drop d n =>
    match dropArgs s d with
    | none => .done none
    | some args => bindPlan (service "@drop" args s) fun result => .done (finishDrop s d n result)
  | .call dest callee args pc =>
    match args.mapM (·.eval w s) with
    | none => .done none
    | some vs => bindPlan (service callee vs s) fun (v,t) =>
      .done ((store t dest v).map (pc,·))
  | other => .done (other.next w s)

def Compatible (w : World) (service : Service C) : Prop :=
  ∀ name args s, erase (service name args s) = w.call name args s

theorem erase_next {w : World} {service : Service C} (same : Compatible w service)
    (s : Store) (last : End) : erase (next w service s last) = last.next w s := by
  cases last with
  | drop d n =>
    simp only [next,End.next,Bind.bind]
    cases dropArgs s d with
    | none => rfl
    | some vs =>
      simp only [Option.bind_some,erase_bind]
      rw [same "@drop" vs s]
      rfl
  | call d name args pc =>
    simp only [next,End.next,Bind.bind]
    cases args.mapM (·.eval w s) with
    | none => rfl
    | some vs =>
      simp only [Option.bind_some,erase_bind]
      rw [same name vs s]
      cases w.call name vs s with
      | none => rfl
      | some x => simp only [Option.bind_some,erase]; cases store x.2 d x.1 <;> rfl
  | _ => rfl

/-- All assignments, operands, branches and ordinary calls use the shared
interpreter. A call proceeds to the next block only after its plan returns. -/
def executePlan (w : World) (service : Service C) (g : List Code) :
    Nat → Nat → Store → Plan C Store
  | 0, _, _ => .done none
  | fuel + 1, pc, s =>
    match g[pc]? with
    | none => .done none
    | some code =>
      match assignAll w s code.body with
      | none => .done none
      | some t =>
        if code.last = .ret then .done (some t)
        else bindPlan (next w service t code.last) fun (dst,u) =>
          executePlan w service g fuel dst u

theorem erase_exact {w : World} {service : Service C} (same : Compatible w service)
    (g : List Code) (fuel pc : Nat) (s : Store) :
    erase (executePlan w service g fuel pc s) = run w g fuel pc s := by
  induction fuel generalizing pc s with
  | zero => rfl
  | succ fuel ih =>
    simp only [executePlan,run,Bind.bind]
    cases g[pc]? with
    | none => rfl
    | some code =>
      simp only [Option.bind_some]
      cases assignAll w s code.body with
      | none => rfl
      | some t =>
        simp only [Option.bind_some]
        split
        · rfl
        · rw [erase_bind,erase_next same]
          cases code.last.next w t with
          | none => rfl
          | some pair => exact ih pair.1 pair.2

theorem paid_execution {w : World} {service : Service C} (same : Compatible w service)
    {g : List Code} {fuel pc : Nat} {s t : Store} (returned : run w g fuel pc s = some t)
    (deny : C → Bool) (funded : ∀ c ∈ (executePlan w service g fuel pc s).reference, deny c = false) :
    (executePlan w service g fuel pc s).run deny =
      ⟨(executePlan w service g fuel pc s).reference,.ok t⟩ := by
  rw [run_admitted _ deny funded,erase_exact same,returned]

/-- Supply a program-specific identification of the unfiltered requests to
obtain the exact same first-refusal predicate as the Match release. -/
theorem first_denied {w : World} {service : Service C} {g : List Code}
    {fuel pc : Nat} {s : Store} {reference : List C}
    (events : (executePlan w service g fuel pc s).reference = reference)
    (deny : C → Bool) (paid : List C) (cut : C) :
    (executePlan w service g fuel pc s).run deny = ⟨paid,.error (.denied cut)⟩ ↔
      FirstDenial deny reference paid cut := by
  rw [Plan.first_denial,events]

end RegexRel.OneReader.Journal
