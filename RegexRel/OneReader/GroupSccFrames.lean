import RegexRel.OneReader.ParserGroupLowered

/-! Successful local paths and recursive invocations are preserved by
increasing either fuel. This lets the parser SCC compose independently
bounded actual calls without imposing an arbitrary nesting cutoff. -/
namespace RegexRel.OneReader.ParserGroup

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev Invoke := Id → Val → Option (Val × Val)
def Extends (small large : Invoke) : Prop :=
  ∀ id owner value next, small id owner = some (value,next) →
    large id owner = some (value,next)

private theorem transfer_ext {small large : Invoke} (h : Extends small large)
    (id : Id) (args : List Val) (s : Store) (v : Val) (t : Store)
    (ran : transfer small id args s = some (v,t)) :
    transfer large id args s = some (v,t) := by
  unfold transfer at *
  split at ran
  next r root path =>
    cases read : readRef s (.ref root path) with
    | none => simp [read] at ran
    | some owner =>
      cases called : small id owner with
      | none => simp [read,called] at ran
      | some pair =>
        obtain ⟨value,next⟩ := pair
        have extended := h id owner value next called
        simpa [read,called,extended] using ran
  all_goals simp_all

private theorem call_ext (p : Programs) (l : Layout) {small large : Invoke}
    (h : Extends small large) (name : String) (args : List Val) (s : Store)
    (v : Val) (t : Store)
    (ran : (world p l small).call name args s = some (v,t)) :
    (world p l large).call name args s = some (v,t) := by
  cases e : identify name with
  | none => simpa [world,e] using ran
  | some id =>
    simp only [world,e] at ran ⊢
    exact transfer_ext h id args s v t ran

private theorem arg_eq (p : Programs) (l : Layout) (small large : Invoke)
    (s : Store) (a : Arg) :
    a.eval (world p l small) s = a.eval (world p l large) s := by
  cases a <;> rfl

private theorem cast_eq (p : Programs) (l : Layout) (small large : Invoke)
    (s : Store) (c : Cast) (v : Val) :
    c.eval (world p l small) s v = c.eval (world p l large) s v := by
  cases c <;> cases v <;> rfl

private theorem args_eq (p : Programs) (l : Layout) (small large : Invoke)
    (s : Store) (args : List Arg) :
    args.mapM (·.eval (world p l small) s) =
      args.mapM (·.eval (world p l large) s) := by
  have eqf : (fun a : Arg => a.eval (world p l small) s) =
      (fun a : Arg => a.eval (world p l large) s) := by
    funext a
    exact arg_eq _ _ _ _ _ _
  rw [eqf]

private theorem rhs_eq (p : Programs) (l : Layout) (small large : Invoke)
    (s : Store) (r : Rhs) :
    r.eval (world p l small) s = r.eval (world p l large) s := by
  cases r with
  | use => simp only [Rhs.eval,arg_eq p l small large]
  | ref | disc => rfl
  | cast => simp only [Rhs.eval,arg_eq p l small large,cast_eq p l small large]
  | wordOp => simp only [Rhs.eval,arg_eq p l small large]
  | make => simp only [Rhs.eval,args_eq p l small large]
  | op name args =>
    cases args with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp only [Rhs.eval,arg_eq p l small large]
      | cons b tail =>
        cases tail with
        | nil => simp only [Rhs.eval,arg_eq p l small large]
        | cons => rfl

private theorem assigned_eq (p : Programs) (l : Layout) (small large : Invoke)
    (s : Store) (body : List (Loc × Rhs)) :
    assignAll (world p l small) s body = assignAll (world p l large) s body := by
  unfold assignAll
  have eqf : (fun (u : Store) (pr : Loc × Rhs) =>
      (pr.2.eval (world p l small) u).bind (store u pr.1)) =
      (fun u pr => (pr.2.eval (world p l large) u).bind (store u pr.1)) := by
    funext u pr
    rw [rhs_eq p l small large]
  rw [eqf]

private theorem end_ext (p : Programs) (l : Layout) {small large : Invoke}
    (h : Extends small large) (s t : Store) (e : End) (pc : Nat)
    (ran : e.next (world p l small) s = some (pc,t)) :
    e.next (world p l large) s = some (pc,t) := by
  cases e with
  | goto | ret | stop => exact ran
  | switch =>
    simpa only [End.next,arg_eq p l small large] using ran
  | check =>
    simpa only [End.next,arg_eq p l small large] using ran
  | drop d n =>
    cases got : dropArgs s d with
    | none => simp [End.next,got] at ran
    | some args =>
      cases called : (world p l small).call "@drop" args s with
      | none => simp [End.next,got,called] at ran
      | some pair =>
        obtain ⟨v,u⟩ := pair
        have called' := call_ext p l h _ _ _ _ _ called
        simpa [End.next,got,called,called'] using ran
  | call d name xs n =>
    cases got : xs.mapM (·.eval (world p l small) s) with
    | none => simp [End.next,got] at ran
    | some args =>
      cases called : (world p l small).call name args s with
      | none => simp [End.next,got,called] at ran
      | some pair =>
        obtain ⟨v,u⟩ := pair
        have called' := call_ext p l h _ _ _ _ _ called
        have got' := (args_eq p l small large s xs) ▸ got
        simpa [End.next,got,got',called,called'] using ran

theorem run_ext (p : Programs) (l : Layout) {small large : Invoke}
    (h : Extends small large) (g : List Code) (fuel more : Nat)
    (pc : Nat) (s t : Store) (ran : run (world p l small) g fuel pc s = some t) :
    run (world p l large) g (fuel+more) pc s = some t := by
  induction fuel generalizing pc s with
  | zero => simp [run] at ran
  | succ n ih =>
    rw [show n + 1 + more = n + more + 1 by omega]
    cases got : g[pc]? with
    | none => simp [run,got] at ran
    | some c =>
      cases assigned : assignAll (world p l small) s c.body with
      | none => simp [run,got,assigned] at ran
      | some u =>
        have assigned' : assignAll (world p l large) s c.body = some u :=
          (assigned_eq p l small large s c.body) ▸ assigned
        by_cases ret : c.last = .ret
        · simpa [run,got,assigned,assigned',ret] using ran
        · cases moved : c.last.next (world p l small) u with
          | none => simp [run,got,assigned,ret,moved] at ran
          | some pair =>
            obtain ⟨q,v⟩ := pair
            have moved' := end_ext p l h u v c.last q moved
            simp [run,got,assigned,ret,moved] at ran
            simpa [run,got,assigned',ret,moved'] using ih q v ran

/-- A successful execution is stable under increasing both independent fuels. -/
theorem execute_ext (p : Programs) (l : Layout) {b b' d d' : Nat}
    (hb : b ≤ b') (hd : d ≤ d') :
    Extends (execute p l b d) (execute p l b' d') := by
  induction d generalizing d' with
  | zero => intro id owner value next ran; simp [execute] at ran
  | succ n ih =>
    cases d' with
    | zero => omega
    | succ m =>
      have calls := ih (d' := m) (by omega)
      intro id owner value next ran
      simp only [execute] at ran ⊢
      split at ran
      next input chars pos config =>
        cases body : run (world p l (execute p l b n)) (p.main id) b 0 (frame (.node "Parser" [input,.node "slice" chars,.nat pos,config])) with
        | none => simp [body] at ran
        | some out =>
          have body' := run_ext p l calls (p.main id) b (b'-b) 0 (frame (.node "Parser" [input,.node "slice" chars,.nat pos,config])) out body
          rw [Nat.add_sub_of_le hb] at body'
          simpa [body,body'] using ran
      all_goals simp_all

def Owner (input : String) (pos : Nat) (config : Val) : Val :=
  (Cursor.parser input pos config).encoded

/-- The caller and every recursively invoked callee execute their pinned
bodies with separately sufficient depths and local block bounds. -/
def HasRun (id : Id) (owner result next : Val) : Prop :=
  ∃ d b, execute fixed {} b d id owner = some (result,next)

theorem HasRun.at_least {id owner result next} (h : HasRun id owner result next) :
    ∃ d b, ∀ d' b', d ≤ d' → b ≤ b' →
      execute fixed {} b' d' id owner = some (result,next) := by
  obtain ⟨d,b,ran⟩ := h
  exact ⟨d,b,fun _ _ hd hb => execute_ext fixed {} hb hd id owner result next ran⟩

/-- The symbolic return proof of a fresh frame suffices to obtain an actual
recursive interpreter success. Increasing its block budget also preserves
every successful recursive call. -/
theorem from_returns (id : Id) (input : String) (pos : Nat) (config result next : Val)
    (d b : Nat)
    (ret : Returns (world fixed {} (execute fixed {} b d)) (fixed.main id) 0
      (frame (Owner input pos config)) (fun t => t 0 = result ∧ t parserOwner = next)) :
    HasRun id (Owner input pos config) result next := by
  obtain ⟨n,t,⟨out,owner⟩,ran⟩ := ret
  have full := run_ext fixed {} (execute_ext (d:=d) (d':=d) (b:=b) (b':=b+n) _ _ (by omega) (by omega))
    (fixed.main id) n b 0 (frame (Owner input pos config)) t (by simpa using ran 0)
  rw [Nat.add_comm n b] at full
  refine ⟨d+1,b+n,?_⟩
  change (run (world fixed {} (execute fixed {} (b+n) d))
    (fixed.main id) (b+n) 0 (frame (Owner input pos config))).bind
      (fun u => some (u 0,u parserOwner)) = _
  rw [full]
  simp [out,owner]

end RegexRel.OneReader.ParserGroup
