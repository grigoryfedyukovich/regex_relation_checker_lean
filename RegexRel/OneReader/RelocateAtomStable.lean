import RegexRel.OneReader.Relocate

namespace RegexRel.OneReader.Relocate
open ValueMemory

private def fieldStep : Step → Bool
  | .field _ => true
  | _ => false

def writesAway (held : Nat) (p : Loc) : Bool := p.base != held && p.path.all fieldStep

def writesAwayEnd (held : Nat) : End → Bool
  | .call dest .. | .drop dest _ => writesAway held dest
  | _ => true

def writesAwayCode (held : Nat) (g : List Code) : Bool :=
  g.all fun c => c.body.all (fun (p, _) => writesAway held p) && writesAwayEnd held c.last

private theorem fields_same_root (s : Store) (r : Nat) {path : List Step}
    (h : path.all fieldStep = true) (at_ : List Nat) :
    ∃ after, path.foldlM (walk s) (r,at_) = some (r,after) := by
  induction path generalizing at_ with
  | nil => exact ⟨at_,rfl⟩
  | cons step path ih =>
    cases step <;> simp only [List.all_cons,fieldStep,Bool.and_eq_true,Bool.false_eq_true,false_and,
      true_and] at h <;> try contradiction
    case field i => simpa [List.foldlM_cons,walk,Bind.bind] using ih h (at_ ++ [i])

private theorem writesAway_parts {held : Nat} {p : Loc} (safe : writesAway held p = true) (s : Store) :
    p.base ≠ held ∧ ∃ path, locate s p = some (p.base,path) := by
  simp only [writesAway,Bool.and_eq_true,bne_iff_ne] at safe
  exact ⟨safe.1,fields_same_root s _ safe.2 []⟩

private theorem store_other {held : Nat} {p : Loc} {v : Val} {s t : Store}
    (safe : writesAway held p = true) (wrote : store s p v = some t) : t held = s held := by
  obtain ⟨away,path,found⟩ := writesAway_parts safe s
  simp only [store,found,Option.bind_some,Option.map_eq_some_iff] at wrote
  obtain ⟨z,_,eq⟩ := wrote
  rw [← eq]
  simp [Store.set, Ne.symm away]

private theorem assigns_other {held : Nat} {w : World} {s t : Store} :
    ∀ {body : List (Loc × Rhs)}, (∀ x ∈ body, writesAway held x.1 = true) →
      assignAll w s body = some t → t held = s held := by
  intro body
  induction body generalizing s with
  | nil => intro _ ran; simp [assignAll] at ran; rw [← ran]
  | cons x rest ih =>
    intro safe ran
    simp only [assignAll, List.foldlM_cons, Bind.bind, Option.bind_eq_some_iff] at ran
    obtain ⟨u, ⟨v, _, wrote⟩, cont⟩ := ran
    exact (ih (fun y mem => safe y (List.mem_cons_of_mem x mem)) cont).trans
      (store_other (safe x (by simp)) wrote)

theorem assign_preserves_slot {held : Nat} {w : World} {s t : Store} {body : List (Loc × Rhs)}
    (safe : ∀ x ∈ body, writesAway held x.1 = true)
    (ran : assignAll w s body = some t) : t held = s held :=
  assigns_other safe ran

theorem next_slotInvariant {held : Nat} {w : World} {pc next : Nat} {s t : Store} {e : End} {P : Val → Prop}
    {records : List CallRecord} (safe : writesAwayEnd held e = true)
    (seen : P (s held))
    (ran : recordedNext w pc s e = some ((next,t),records))
    (calls : ∀ r ∈ records, P (r.caller held) → P (r.returned held)) :
    P (t held) ∧ ∀ r ∈ records, P (r.caller held) := by
  cases e with
  | goto n =>
    simp [recordedNext, End.next] at ran
    exact ⟨ran.1.2 ▸ seen, by simp [ran.2]⟩
  | ret | stop => simp [recordedNext, End.next] at ran
  | switch a options fallback =>
    obtain ⟨_, was, rfl, _⟩ := Option.map_eq_some_iff.mp ran
    simp only [End.next, Bind.bind, Option.bind_eq_some_iff] at was
    obtain ⟨_, _, was⟩ := was
    split at was
    · simp at was
      exact ⟨was.2 ▸ seen, by simp⟩
    · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp was
      exact ⟨(Prod.mk.inj eq).2 ▸ seen, by simp⟩
  | check want a n =>
    obtain ⟨_, was, rfl, _⟩ := Option.map_eq_some_iff.mp ran
    simp only [End.next, Bind.bind, Option.bind_eq_some_iff] at was
    obtain ⟨_, _, was⟩ := was
    split at was
    · simp at was
      exact ⟨was.2 ▸ seen, by simp⟩
    · contradiction
  | call d name args n =>
    simp only [recordedNext, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨vs, _, ⟨out,u⟩, _, _, wrote, ⟨rfl,rfl⟩, rfl⟩ := ran
    exact ⟨(store_other safe wrote).symm ▸ calls ⟨pc,name,vs,s,out,u,false⟩ (by simp) seen,
      by simpa using seen⟩
  | drop d n =>
    simp only [recordedNext, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ran
    obtain ⟨vs, _, ⟨out,u⟩, _, _, ended, rfl, rfl⟩ := ran
    have kept := calls ⟨pc,"@drop",vs,s,out,u,true⟩ (by simp) seen
    refine ⟨?_, by simpa using seen⟩
    unfold finishDrop at ended
    split at ended
    · rename_i _ _ shape
      have same := (Prod.mk.inj shape).2
      obtain ⟨away,path,found⟩ := writesAway_parts safe s
      simp only [found,Bind.bind,Option.bind_some,Option.bind_eq_some_iff,pure,
        Option.some.injEq,Prod.mk.injEq] at ended
      obtain ⟨z,_,_,eq⟩ := ended
      rw [← eq, ← same]
      simpa [Store.set, Ne.symm away] using kept
    · contradiction

/-- Track a property of one slot through direct writes to other locals and
through each recorded service answer. -/
theorem runCalls_slotInvariant {held : Nat} {w : World} {g : List Code} (safe : writesAwayCode held g = true)
    {n pc : Nat} {s t : Store} {records : List CallRecord} {P : Val → Prop} (seen : P (s held))
    (ran : runCalls w g n pc s = some (t,records))
    (calls : ∀ r ∈ records, P (r.caller held) → P (r.returned held)) :
    P (t held) ∧ ∀ r ∈ records, P (r.caller held) := by
  simp only [writesAwayCode, List.all_eq_true, Bool.and_eq_true] at safe
  induction n generalizing pc s records with
  | zero => simp [runCalls] at ran
  | succ n ih =>
    simp only [runCalls, Bind.bind, Option.bind_eq_some_iff] at ran
    obtain ⟨code, found, u, assigned, ran⟩ := ran
    obtain ⟨writes, last⟩ := safe code (List.mem_of_getElem? found)
    have kept : P (u held) := (assigns_other writes assigned).symm ▸ seen
    split at ran
    · cases Option.some.inj ran
      exact ⟨kept, by simp⟩
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ran
      obtain ⟨⟨⟨next,z⟩, first⟩, step, ⟨out,rest⟩, done, rfl, rfl⟩ := ran
      obtain ⟨kept_, callers₁⟩ := next_slotInvariant last kept step
        (fun r mem => calls r (List.mem_append_left rest mem))
      obtain ⟨result, callers₂⟩ := ih kept_ done (fun r mem => calls r (List.mem_append_right first mem))
      exact ⟨result, fun r mem => (List.mem_append.mp mem).elim (callers₁ r) (callers₂ r)⟩

/-- Direct writes to other locals preserve a slot whenever the recorded
services also preserve it. -/
theorem runCalls_other {held : Nat} {w : World} {g : List Code} (safe : writesAwayCode held g = true)
    {n pc : Nat} {s t : Store} {records : List CallRecord} {v : Val} (seen : s held = v)
    (ran : runCalls w g n pc s = some (t,records))
    (calls : ∀ r ∈ records, r.caller held = v → r.returned held = v) :
    t held = v ∧ ∀ r ∈ records, r.caller held = v :=
  runCalls_slotInvariant (P := fun x => x = v) safe seen ran calls

theorem recorded_single {w : World} {pc : Nat} {s : Store} {e : End} {out : Nat × Store}
    {records : List CallRecord} (ran : recordedNext w pc s e = some (out,records)) :
    records = [] ∨ ∃ r, records = [r] ∧ r.caller = s := by
  rcases out with ⟨next,t⟩
  cases e with
  | goto n =>
    simp [recordedNext,End.next] at ran
    exact Or.inl ran.2
  | ret | stop => contradiction
  | switch a arms other =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ran
    exact Or.inl (Prod.mk.inj eq).2.symm
  | check want a n =>
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ran
    exact Or.inl (Prod.mk.inj eq).2.symm
  | call d name args n =>
    simp only [recordedNext,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨vs,_,⟨v,u⟩,_,z,_,_,rfl⟩ := ran
    exact Or.inr ⟨⟨pc,name,vs,s,v,u,false⟩,rfl,rfl⟩
  | drop d n =>
    simp only [recordedNext,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨vs,_,⟨v,u⟩,_,z,_,_,rfl⟩ := ran
    exact Or.inr ⟨⟨pc,"@drop",vs,s,v,u,true⟩,rfl,rfl⟩

/-- Track a slot at each reached call. Only a service followed by another
call has to keep the invariant for that later caller. -/
theorem runCalls_callerInvariant {held : Nat} {w : World} {g : List Code} (safe : writesAwayCode held g = true)
    {n pc : Nat} {s t : Store} {records : List CallRecord} {P : Val → Prop} (seen : P (s held))
    (ran : runCalls w g n pc s = some (t,records))
    (calls : ∀ before r after, records = before ++ r :: after → after ≠ [] →
      P (r.caller held) → P (r.returned held)) :
    ∀ r ∈ records, P (r.caller held) := by
  simp only [writesAwayCode, List.all_eq_true, Bool.and_eq_true] at safe
  induction n generalizing pc s records with
  | zero => contradiction
  | succ n ih =>
    simp only [runCalls,Bind.bind,Option.bind_eq_some_iff] at ran
    obtain ⟨code,found,u,assigned,ran⟩ := ran
    obtain ⟨writes,last⟩ := safe code (List.mem_of_getElem? found)
    have kept : P (u held) := (assigns_other writes assigned).symm ▸ seen
    split at ran
    · cases Option.some.inj ran
      simp
    · simp only [Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨⟨⟨next,z⟩,first⟩,step,⟨out,rest⟩,done,rfl,rfl⟩ := ran
      have at_first : ∀ r ∈ first, P (r.caller held) := by
        intro r member
        rcases recorded_single step with empty | ⟨site,one,here⟩
        · simp [empty] at member
        · have eq : r = site := by simpa [one] using member
          simpa [eq,here] using kept
      by_cases empty : rest = []
      · simpa [empty] using at_first
      have step_kept : P (z held) := (next_slotInvariant last kept step (by
        intro r member was
        rcases recorded_single step with none | ⟨site,one,_⟩
        · simp [none] at member
        · have eq : r = site := by simpa [one] using member
          exact calls [] r rest (by simp [one,eq]) empty was)).1
      have at_rest := ih step_kept done (fun before r after eq nonempty =>
        calls (first ++ before) r after (by simpa [List.append_assoc] using congrArg (first ++ ·) eq) nonempty)
      exact fun r member => (List.mem_append.mp member).elim (at_first r) (at_rest r)

end RegexRel.OneReader.Relocate
