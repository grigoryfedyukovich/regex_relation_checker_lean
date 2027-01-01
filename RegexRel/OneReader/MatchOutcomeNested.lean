import RegexRel.OneReader.MatchOutcome
import RegexRel.OneReader.ReportAssumptionsCallers

/-! Replace the report's BaseReport service with the previously checked
nested assumptions route. The caller's original configuration reference is
protected by an audit of every block of the MatchOutcome capture. -/
namespace RegexRel.OneReader.MatchOutcomeNested
open MatchJSON (Settings)
open MatchRelA4BaseReport (Runtime Value)
open ReportAssumptionsAdapter (RuntimeFits)
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def nestedWorld (img : Array String) (r : Runtime) (enc : Value → Val) : World :=
  let old := MatchOutcome.world img r enc
  {old with call := fun name args s =>
    if name = "base_report" then
      (ReportAssumptionsAdapter.baseInvokeArgs img r enc s args).map (·,s)
    else old.call name args s}

def Kept (cfg : Settings) (s : Store) : Prop :=
  s 4 = .ref 61 [] ∧ s 61 = BaseReport.configValue cfg

theorem baseArgs_same {img r enc cfg s} (base : BaseReport.admitted img = true)
    (gate : ReportAssumptions.gate img = true) (fit : ReportAssumptions.WordFit cfg)
    (runtime : RuntimeFits r enc cfg) (held : s 61 = BaseReport.configValue cfg)
    (a b c d e f g h i j k : Val) :
    ReportAssumptionsAdapter.baseInvokeArgs img r enc s [a,b,c,d,e,f,g,h,.ref 61 [],i,j,k] =
      BaseReport.invokeArgs img r enc s [a,b,c,d,e,f,g,h,.ref 61 [],i,j,k] := by
  have read : receiver s (.ref 61 []) = some (none,BaseReport.configValue cfg) := by
    simp [receiver,sub,held]
  have safe : ∀ t, BaseReport.enterArgs s [a,b,c,d,e,f,g,h,.ref 61 [],i,j,k] = some t →
      ReportAssumptionsAdapter.Kept cfg 9 t := by
    intro t entered
    simp [BaseReport.enterArgs,read] at entered
    subst t
    exact ⟨rfl,rfl⟩
  unfold ReportAssumptionsAdapter.baseInvokeArgs BaseReport.invokeArgs
  cases result : BaseReport.enterArgs s [a,b,c,d,e,f,g,h,.ref 61 [],i,j,k] with
  | none => rfl
  | some frame =>
    change (ReportAssumptionsAdapter.baseInvoke img r enc frame).map (· 0) =
      (BaseReport.invoke img r enc frame).map (· 0)
    rw [ReportAssumptionsAdapter.baseInvoke_same base gate fit runtime (safe frame result)]

/-- Only ordinary locals or the explicitly audited diagnostic field may be
written. In particular, no indirect write can change either config place. -/
def SafeLoc (p : Loc) : Prop :=
  p.base ≠ 4 ∧ p.base ≠ 61 ∧ (p.path = [] ∨ p.path = [.field 6,.field 2])

private def safeLocB (p : Loc) : Bool :=
  (p.base != 4) && (p.base != 61) && (p.path == [] || p.path == [.field 6,.field 2])

private theorem safeLoc_check {p : Loc} (ok : safeLocB p = true) : SafeLoc p := by
  simp [safeLocB,SafeLoc,Bool.and_eq_true,Bool.or_eq_true, and_assoc] at ok ⊢
  exact ok

theorem kept_set {cfg s i v} (h : Kept cfg s) (a : i ≠ 4) (b : i ≠ 61) :
    Kept cfg (s.set i v) := by
  obtain ⟨r,owner⟩ := h
  simp [Kept,Store.set,Ne.symm a,Ne.symm b,r,owner]

theorem kept_store {cfg s t p v} (h : Kept cfg s) (safe : SafeLoc p)
    (ran : store s p v = some t) : Kept cfg t := by
  rcases p with ⟨base,path⟩
  obtain ⟨a,b,hp⟩ := safe
  rcases hp with hp|hp <;> change path = _ at hp <;> subst path
  · change some (s.set base v) = some t at ran
    cases ran
    exact kept_set h a b
  · change (put v (s base) [6,2]).map (s.set base) = some t at ran
    obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp ran
    subst t
    exact kept_set h a b

theorem kept_assigns {w cfg s t xs} (h : Kept cfg s)
    (safe : ∀ pair ∈ xs, SafeLoc pair.1) (ran : assignAll w s xs = some t) : Kept cfg t := by
  induction xs generalizing s with
  | nil => cases ran; exact h
  | cons x xs ih =>
    rcases x with ⟨p,r⟩
    change ((r.eval w s).bind (store s p)).bind (fun mid => assignAll w mid xs) = some t at ran
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨v,_,stored⟩ := Option.bind_eq_some_iff.mp first
    exact ih (kept_store h (safe (p,r) (by simp)) stored) (fun pair m => safe pair (by simp [m])) rest

theorem arg_same (img r enc s) (a : Arg) :
    a.eval (nestedWorld img r enc) s = a.eval (MatchOutcome.world img r enc) s := by cases a <;> rfl

theorem rhs_same (img r enc s) (rhs : Rhs) :
    rhs.eval (nestedWorld img r enc) s = rhs.eval (MatchOutcome.world img r enc) s := by cases rhs <;> rfl

theorem assigns_same (img r enc s xs) :
    assignAll (nestedWorld img r enc) s xs = assignAll (MatchOutcome.world img r enc) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,rhs⟩
    simp only [assignAll,List.foldlM_cons,rhs_same]

theorem args_same (img r enc s) (args : List Arg) :
    args.mapM (Arg.eval (nestedWorld img r enc) s) =
      args.mapM (Arg.eval (MatchOutcome.world img r enc) s) := by
  induction args with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons,arg_same,ih]

/-- Every successful service of the old report world is store preserving. -/
theorem unchanged (img r enc name args s v t)
    (ran : (MatchOutcome.world img r enc).call name args s = some (v,t)) : t = s := by
  unfold MatchOutcome.world at ran
  dsimp only at ran
  split at ran
  · split at ran
    · obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp ran
      exact (Prod.mk.inj eq).2.symm
    · contradiction
  · split at ran
    · split at ran
      · obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp ran
        exact (Prod.mk.inj eq).2.symm
      · contradiction
    · split at ran
      · obtain ⟨x,_,run⟩ := Option.bind_eq_some_iff.mp ran
        split at run
        · cases run; rfl
        · contradiction
      · obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp ran
        exact (Prod.mk.inj eq).2.symm
      · obtain ⟨x,_,run⟩ := Option.bind_eq_some_iff.mp ran
        split at run
        · obtain ⟨y,_,run⟩ := Option.bind_eq_some_iff.mp run
          split at run
          · cases run; rfl
          · contradiction
        · contradiction
      · cases ran; rfl
      · cases ran; rfl
      · contradiction

/-- Audit the exact 17-block capture. Its only nested base call passes the
config reference local unchanged at argument position 8. -/
def outerArgs : List Arg := [27,8,9,10,11,28,30,3,4,5,6,7].map (fun k => .at ⟨k,[]⟩)

inductive SafeEnd : End → Prop
  | ret : SafeEnd .ret
  | stop : SafeEnd .stop
  | go (n) : SafeEnd (.goto n)
  | sw (a arms other) : SafeEnd (.switch a arms other)
  | ordinary (d name args next) (dest : SafeLoc d) (other : name ≠ "base_report") :
      SafeEnd (.call d name args next)
  | base (d next) (dest : SafeLoc d) : SafeEnd (.call d "base_report" outerArgs next)
  | drop (d next) (dest : SafeLoc d) : SafeEnd (.drop d next)

structure CodeSafe (c : Code) : Prop where
  assigns : ∀ pair ∈ c.body, SafeLoc pair.1
  site : SafeEnd c.last

private theorem assignments_audit {xs : List (Loc × Rhs)}
    (ok : xs.all (fun p => safeLocB p.1) = true) : ∀ pair ∈ xs, SafeLoc pair.1 := by
  intro pair mem
  exact safeLoc_check (List.all_eq_true.mp ok pair mem)

private theorem audit (i : Nat) (hi : i < 17) : CodeSafe (MatchOutcome.body.code[i]'(by change i < 17; exact hi)) := by
  have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals constructor
  all_goals first
    | (apply assignments_audit; rfl)
    | exact SafeEnd.ret
    | exact SafeEnd.stop
    | exact SafeEnd.go _
    | exact SafeEnd.sw _ _ _
    | (apply SafeEnd.base; exact safeLoc_check (by rfl))
    | (apply SafeEnd.drop; exact safeLoc_check (by rfl))
    | (apply SafeEnd.ordinary; exact safeLoc_check (by rfl); decide)

theorem codes (c : Code) (m : c ∈ MatchOutcome.body.code) : CodeSafe c := by
  obtain ⟨i,h,eq⟩ := List.getElem_of_mem m
  rw [← eq]
  exact audit i (by change i < MatchOutcome.body.code.length; exact h)

theorem next_same {img r enc cfg s e} (base : BaseReport.admitted img = true)
    (gate : ReportAssumptions.gate img = true) (fit : ReportAssumptions.WordFit cfg)
    (runtime : RuntimeFits r enc cfg) (held : Kept cfg s) (safe : SafeEnd e) :
    e.next (nestedWorld img r enc) s = e.next (MatchOutcome.world img r enc) s := by
  cases safe with
  | ret => rfl
  | stop => rfl
  | go => rfl
  | sw => rfl
  | ordinary d name args next dest other =>
    simp only [End.next]
    rw [args_same]
    simp only [nestedWorld,if_neg other]
  | drop d next dest =>
    simp only [End.next,nestedWorld,show "@drop" ≠ "base_report" by decide,if_false]
  | base d next dest =>
    change (((nestedWorld img r enc).call "base_report"
      [s 27,s 8,s 9,s 10,s 11,s 28,s 30,s 3,s 4,s 5,s 6,s 7] s).bind fun (v,t) =>
        (store t d v).bind fun out => some (next,out)) =
      (((MatchOutcome.world img r enc).call "base_report"
      [s 27,s 8,s 9,s 10,s 11,s 28,s 30,s 3,s 4,s 5,s 6,s 7] s).bind fun (v,t) =>
        (store t d v).bind fun out => some (next,out))
    rw [held.1]
    change (((ReportAssumptionsAdapter.baseInvokeArgs img r enc s _).map (·,s)).bind _) =
      (((BaseReport.invokeArgs img r enc s _).map (·,s)).bind _)
    rw [baseArgs_same base gate fit runtime held.2]

private theorem kept_call {img r enc cfg s d name args next pc t}
    (held : Kept cfg s) (dest : SafeLoc d)
    (ran : (End.call d name args next).next (MatchOutcome.world img r enc) s = some (pc,t)) :
    Kept cfg t := by
  change (args.mapM (Arg.eval (MatchOutcome.world img r enc) s)).bind (fun vs =>
    ((MatchOutcome.world img r enc).call name vs s).bind (fun (v,u) =>
      (store u d v).bind fun out => some (next,out))) = some (pc,t) at ran
  obtain ⟨vs,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨v,u⟩,called,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨out,stored,eq⟩ := Option.bind_eq_some_iff.mp ran
  have h := unchanged img r enc name vs s v u called
  subst u
  have same := (Prod.mk.inj (Option.some.inj eq)).2
  subst out
  exact kept_store held dest stored

theorem kept_next {img r enc cfg e s pc t} (held : Kept cfg s)
    (safe : SafeEnd e) (ran : e.next (MatchOutcome.world img r enc) s = some (pc,t)) :
    Kept cfg t := by
  cases safe with
  | ret => contradiction
  | stop => contradiction
  | go => cases ran; exact held
  | sw a arms other =>
    change ((a.eval (MatchOutcome.world img r enc) s).bind truth).bind (fun n =>
      match arms.find? (·.1 == n) with
      | some x => some (x.2,s)
      | none => other.map (·,s)) = some (pc,t) at ran
    obtain ⟨n,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · cases ran; exact held
    · obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp ran
      cases eq; exact held
  | ordinary d name args next dest other => exact kept_call held dest ran
  | base d next dest => exact kept_call held dest ran
  | drop d next dest =>
    change (dropArgs s d).bind (fun args =>
      ((MatchOutcome.world img r enc).call "@drop" args s).bind (finishDrop s d next)) = some (pc,t) at ran
    obtain ⟨args,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨v,u⟩,called,ran⟩ := Option.bind_eq_some_iff.mp ran
    have h := unchanged img r enc "@drop" args s v u called
    subst u
    cases v <;> try contradiction
    rename_i tag fields
    cases fields with
    | cons _ _ => simp [finishDrop] at ran
    | nil =>
      by_cases h : tag = "()"
      · subst tag
        change (locate s d).bind (fun (root,path) =>
          (put .released (s root) path).bind (fun v => some (next,s.set root v))) = some (pc,t) at ran
        obtain ⟨⟨root,path⟩,located,ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨x,updated,eq⟩ := Option.bind_eq_some_iff.mp ran
        cases eq
        exact kept_store (v := .released) held dest (by simp [store,located,updated])
      · simp [finishDrop,h] at ran

theorem run_same {img r enc cfg g s} (base : BaseReport.admitted img = true)
    (gate : ReportAssumptions.gate img = true) (fit : ReportAssumptions.WordFit cfg)
    (runtime : RuntimeFits r enc cfg) (safe : ∀ c ∈ g, CodeSafe c)
    (held : Kept cfg s) (fuel pc : Nat) :
    run (nestedWorld img r enc) g fuel pc s = run (MatchOutcome.world img r enc) g fuel pc s := by
  induction fuel generalizing pc s with
  | zero => rfl
  | succ fuel ih =>
    cases found : g[pc]? with
    | none => simp [run,found]
    | some c =>
      have valid := safe c (List.mem_of_getElem? found)
      simp only [run,found]
      change ((assignAll (nestedWorld img r enc) s c.body).bind fun mid =>
        if c.last = .ret then some mid else
          (c.last.next (nestedWorld img r enc) mid).bind (fun (next,t) => run (nestedWorld img r enc) g fuel next t)) =
        ((assignAll (MatchOutcome.world img r enc) s c.body).bind fun mid =>
        if c.last = .ret then some mid else
          (c.last.next (MatchOutcome.world img r enc) mid).bind (fun (next,t) => run (MatchOutcome.world img r enc) g fuel next t))
      rw [assigns_same]
      cases hb : assignAll (MatchOutcome.world img r enc) s c.body with
      | none => simp [hb]
      | some mid =>
        have hm := kept_assigns held valid.assigns hb
        change (if c.last = .ret then some mid else
          (c.last.next (nestedWorld img r enc) mid).bind (fun (next,t) => run (nestedWorld img r enc) g fuel next t)) =
          (if c.last = .ret then some mid else
          (c.last.next (MatchOutcome.world img r enc) mid).bind (fun (next,t) => run (MatchOutcome.world img r enc) g fuel next t))
        rw [next_same base gate fit runtime hm valid.site]
        by_cases ret : c.last = .ret
        · simp [ret]
        · simp only [ret,if_false]
          cases hs : c.last.next (MatchOutcome.world img r enc) mid with
          | none => rfl
          | some pair =>
            rcases pair with ⟨next,t⟩
            exact ih (kept_next hm valid.site hs) next

theorem entered_kept (q : MatchOutcome.Request) (s : Store) (promoted : Val) :
    Kept q.config (MatchOutcome.entered q s promoted) := ⟨rfl,rfl⟩

end RegexRel.OneReader.MatchOutcomeNested
