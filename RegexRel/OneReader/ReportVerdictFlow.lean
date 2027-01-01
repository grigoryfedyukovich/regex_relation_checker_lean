import RegexRel.OneReader.ReportVerdictLeaf
import RegexRel.OneReader.ReportDropJournal

/-! Audit the actual MatchOutcome write footprints. The protected promoted
verdict is never changed. After the comparison, the report verdict field
is retained through the diagnostic-input drop, replacement and return.
These facts allow the final model result to certify the two enum tags at
the actual comparison site, without accepting malformed intermediate tags. -/
namespace RegexRel.OneReader.ReportVerdictFlow
open ReportVerdictLeaf ReportDropJournal
open MatchRelA4BaseReport (Runtime Value)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def Diag : List Step := [.field 6,.field 2]

def PromoLoc (p : Loc) : Prop :=
  p.base ≠ 62 ∧ (p.path = [] ∨ p.path = Diag)

def VerdictLoc (p : Loc) : Prop :=
  (p.base ≠ 26 ∧ p.path = []) ∨ (p.base = 26 ∧ p.path = Diag)

private def promoCheck (p : Loc) : Bool := (p.base != 62) && (p.path == [] || p.path == Diag)
private def verdictCheck (p : Loc) : Bool := (p.base != 26 && p.path == []) || (p.base == 26 && p.path == Diag)

private theorem promo_ok {p : Loc} (ok : promoCheck p = true) : PromoLoc p := by
  simpa [promoCheck,PromoLoc,Bool.and_eq_true,Bool.or_eq_true] using ok

private theorem verdict_ok {p : Loc} (ok : verdictCheck p = true) : VerdictLoc p := by
  simpa [verdictCheck,VerdictLoc,Bool.and_eq_true,Bool.or_eq_true] using ok

def Observed {α : Type} (P : Loc → Prop) (obs : Store → α) : Prop :=
  ∀ {s t : Store} {p : Loc} {v : Val}, P p → store s p v = some t → obs t = obs s

theorem promo_store : Observed PromoLoc (fun s => s 62) := by
  intro s t p v safe ran
  rcases p with ⟨i,path⟩
  obtain ⟨different,plain|field⟩ := safe
  · change path = [] at plain
    subst path
    change some (s.set i v) = some t at ran
    cases ran
    simp [Store.set,Ne.symm different]
  · change path = Diag at field
    subst path
    change (put v (s i) [6,2]).map (s.set i) = some t at ran
    obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp ran
    subst t
    simp [Store.set,Ne.symm different]

theorem diagnostic_put {root value updated : Val}
    (ran : put value root [6,2] = some updated) : sub updated [4] = sub root [4] := by
  cases root <;> try contradiction
  rename_i tag fields
  change (fields[6]?).bind (fun v => (put value v [2]).bind
    (fun w => some (.node tag (fields.set 6 w)))) = some updated at ran
  obtain ⟨old,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨new,_,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  simp [sub,List.getElem?_set_ne]

theorem verdict_store : Observed VerdictLoc (fun s => sub (s 26) [4]) := by
  intro s t p v safe ran
  rcases p with ⟨i,path⟩
  rcases safe with ⟨different,plain⟩|⟨same,field⟩
  · change path = [] at plain
    subst path
    change some (s.set i v) = some t at ran
    cases ran
    simp [Store.set,Ne.symm different]
  · change i = 26 at same
    change path = Diag at field
    subst i; subst path
    change (put v (s 26) [6,2]).map (s.set 26) = some t at ran
    obtain ⟨x,updated,eq⟩ := Option.map_eq_some_iff.mp ran
    subst t
    simpa [Store.set] using diagnostic_put updated

inductive SafeEnd (P : Loc → Prop) (floor : Nat) : End → Prop
  | ret : SafeEnd P floor .ret
  | stop : SafeEnd P floor .stop
  | go (n) (later : floor ≤ n) : SafeEnd P floor (.goto n)
  | sw (a arms other) (targets : ∀ p ∈ arms, floor ≤ p.2) (fallback : ∀ x ∈ other.toList, floor ≤ x) :
      SafeEnd P floor (.switch a arms other)
  | call (d name args next) (dest : P d) (later : floor ≤ next) :
      SafeEnd P floor (.call d name args next)
  | drop (d next) (dest : P d) (later : floor ≤ next) : SafeEnd P floor (.drop d next)

structure CodeSafe (P : Loc → Prop) (floor : Nat) (c : Code) : Prop where
  assigns : ∀ pair ∈ c.body, P pair.1
  site : SafeEnd P floor c.last

private theorem bodyPromo {xs : List (Loc × Rhs)} (ok : xs.all (fun x => promoCheck x.1) = true) :
    ∀ pair ∈ xs, PromoLoc pair.1 := by
  intro pair mem; exact promo_ok (List.all_eq_true.mp ok pair mem)

private theorem bodyVerdict {xs : List (Loc × Rhs)} (ok : xs.all (fun x => verdictCheck x.1) = true) :
    ∀ pair ∈ xs, VerdictLoc pair.1 := by
  intro pair mem; exact verdict_ok (List.all_eq_true.mp ok pair mem)

private theorem pc_cases (pc : Nat) (hi : pc < 17) :
    pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10 ∨ pc = 11 ∨ pc = 12 ∨ pc = 13 ∨ pc = 14 ∨ pc = 15 ∨ pc = 16 := by omega

theorem promo_codes {pc : Nat} {c : Code} (found : MatchOutcome.body.code[pc]? = some c) : CodeSafe PromoLoc 0 c := by
  obtain ⟨hi,h⟩ := List.getElem?_eq_some_iff.mp found
  change pc < 17 at hi
  rw [← h]
  rcases pc_cases pc hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals constructor
  all_goals first
    | (apply bodyPromo; rfl)
    | exact SafeEnd.ret
    | exact SafeEnd.stop
    | (apply SafeEnd.go; omega)
    | (apply SafeEnd.sw; all_goals intros; omega)
    | (apply SafeEnd.call; exact promo_ok (by rfl); omega)
    | (apply SafeEnd.drop; exact promo_ok (by rfl); omega)

theorem verdict_codes {pc : Nat} {c : Code} (later : 12 ≤ pc) (found : MatchOutcome.body.code[pc]? = some c) :
    CodeSafe VerdictLoc 12 c := by
  obtain ⟨hi,h⟩ := List.getElem?_eq_some_iff.mp found
  change pc < 17 at hi
  rw [← h]
  have pcs : pc = 12 ∨ pc = 13 ∨ pc = 14 ∨ pc = 15 ∨ pc = 16 := by omega
  rcases pcs with rfl|rfl|rfl|rfl|rfl
  all_goals constructor
  all_goals first
    | (apply bodyVerdict; rfl)
    | exact SafeEnd.ret
    | (apply SafeEnd.go; decide)
    | (apply SafeEnd.sw; all_goals simp [Option.toList] <;> omega)
    | (apply SafeEnd.call; exact verdict_ok (by rfl); decide)
    | (apply SafeEnd.drop; exact verdict_ok (by rfl); decide)

theorem assignments_obs {α : Type} {P : Loc → Prop} {obs : Store → α} {w s t xs}
    (safeStore : Observed P obs) (safe : ∀ pair ∈ xs, P pair.1)
    (ran : assignAll w s xs = some t) : obs t = obs s := by
  induction xs generalizing s with
  | nil => cases ran; rfl
  | cons x xs ih =>
    rcases x with ⟨p,r⟩
    change ((r.eval w s).bind (store s p)).bind (fun mid => assignAll w mid xs) = some t at ran
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨v,_,stored⟩ := Option.bind_eq_some_iff.mp first
    exact (ih (fun pair m => safe pair (by simp [m])) rest).trans (safeStore (safe (p,r) (by simp)) stored)

theorem next_obs {α : Type} {P : Loc → Prop} {obs : Store → α} {img r enc s t e pc floor}
    (safeStore : Observed P obs) (safe : SafeEnd P floor e)
    (ran : e.next (ReportBackendMetadata.outcomeWorld img r enc) s = some (pc,t)) :
    obs t = obs s ∧ floor ≤ pc := by
  cases safe with
  | ret => contradiction
  | stop => contradiction
  | go target later => cases ran; exact ⟨rfl,later⟩
  | sw a arms other targets fallback =>
    change ((a.eval (ReportBackendMetadata.outcomeWorld img r enc) s).bind truth).bind (fun n =>
      match arms.find? (·.1 == n) with
      | some x => some (x.2,s)
      | none => other.map (·,s)) = some (pc,t) at ran
    obtain ⟨n,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases h : arms.find? (·.1 == n) with
    | none =>
      simp only [h] at ran
      obtain ⟨x,read,eq⟩ := Option.map_eq_some_iff.mp ran
      cases eq
      exact ⟨rfl,fallback _ (by simp [read])⟩
    | some x =>
      simp only [h] at ran
      cases ran
      exact ⟨rfl,targets _ (List.mem_of_find?_eq_some h)⟩
  | call d name args target dest later =>
    change (args.mapM (Arg.eval (ReportBackendMetadata.outcomeWorld img r enc) s)).bind (fun vs =>
      ((ReportBackendMetadata.outcomeWorld img r enc).call name vs s).bind (fun (v,u) =>
        (store u d v).bind fun out => some (target,out))) = some (pc,t) at ran
    obtain ⟨vs,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨result,called,ran⟩ := Option.bind_eq_some_iff.mp ran
    rcases result with ⟨v,u⟩
    obtain ⟨out,stored,eq⟩ := Option.bind_eq_some_iff.mp ran
    have h := old_unchanged img r enc name vs s v u called
    subst u
    cases eq
    exact ⟨safeStore dest stored,later⟩
  | drop d target dest later =>
    change (dropArgs s d).bind (fun args =>
      ((ReportBackendMetadata.outcomeWorld img r enc).call "@drop" args s).bind (finishDrop s d target)) = some (pc,t) at ran
    obtain ⟨args,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨result,called,ran⟩ := Option.bind_eq_some_iff.mp ran
    rcases result with ⟨v,u⟩
    have h := old_unchanged img r enc "@drop" args s v u called
    subst u
    cases v <;> try contradiction
    rename_i tag fields
    cases fields with
    | cons _ _ => simp [finishDrop] at ran
    | nil =>
      by_cases h : tag = "()"
      · subst tag
        change (locate s d).bind (fun (root,path) =>
          (put .released (s root) path).bind (fun v => some (target,s.set root v))) = some (pc,t) at ran
        obtain ⟨⟨root,path⟩,located,ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨x,updated,eq⟩ := Option.bind_eq_some_iff.mp ran
        cases eq
        exact ⟨safeStore (v := .released) dest (by simp [store,located,updated]),later⟩
      · simp [finishDrop,h] at ran

theorem nextLogged_obs {α : Type} {P : Loc → Prop} {obs : Store → α} {img r enc s t e pc floor events}
    (safeStore : Observed P obs) (safe : SafeEnd P floor e)
    (ran : nextLogged (ReportBackendMetadata.outcomeWorld img r enc) s e = some ((pc,t),events)) :
    obs t = obs s ∧ floor ≤ pc := by
  have h := next_value (ReportBackendMetadata.outcomeWorld img r enc) s e
  rw [ran] at h
  exact next_obs safeStore safe h.symm

private theorem return_verdict {pc : Nat} {c : Code} {s t : Store} {w : World}
    (found : MatchOutcome.body.code[pc]? = some c) (ret : c.last = .ret)
    (ran : assignAll w s c.body = some t) : sub (t 0) [4] = sub (s 26) [4] := by
  obtain ⟨hi,h⟩ := List.getElem?_eq_some_iff.mp found
  change pc < 17 at hi
  rw [← h] at ret ran
  rcases pc_cases pc hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try contradiction
  change some (s.set 0 (s 26)) = some t at ran
  cases ran
  simp [Store.set]

/-- The old successful continuation at or beyond bb12 returns exactly the
verdict which the actual comparison observed before the diagnostic update. -/
theorem late_verdict {img r enc fuel pc s t events} (later : 12 ≤ pc)
    (ran : runLogged (ReportBackendMetadata.outcomeWorld img r enc)
      MatchOutcome.body.code fuel pc s = some (t,events)) :
    sub (t 0) [4] = sub (s 26) [4] := by
  induction fuel generalizing pc s events with
  | zero => contradiction
  | succ fuel ih =>
    let w := ReportBackendMetadata.outcomeWorld img r enc
    change (MatchOutcome.body.code[pc]?).bind (fun c => (assignAll w s c.body).bind fun mid =>
      if c.last = .ret then some (mid,[]) else
        (nextLogged w mid c.last).bind fun x =>
          (runLogged w MatchOutcome.body.code fuel x.1.1 x.1.2).bind fun y =>
            some (y.1,x.2 ++ y.2)) = some (t,events) at ran
    obtain ⟨c,found,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨mid,assigned,ran⟩ := Option.bind_eq_some_iff.mp ran
    by_cases ret : c.last = .ret
    · simp only [ret,ite_true] at ran
      cases ran
      exact return_verdict found ret assigned
    · simp only [ret,ite_false] at ran
      obtain ⟨⟨⟨next,u⟩,entries⟩,moved,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨final,rest⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp ran
      have safe := verdict_codes later found
      have ha := assignments_obs verdict_store safe.assigns assigned
      have hm := nextLogged_obs verdict_store safe.site moved
      cases eq
      exact (ih hm.2 tail).trans (hm.1.trans ha)

end RegexRel.OneReader.ReportVerdictFlow
