import RegexRel.OneReader.ParserAtomNextGroupWorld

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem groupCallExt (img : Array String) (clip classFuel : Nat) (alt : AltCall)
    (name : String) (args : List Val) (s : Store) (v : Val) (t : Store)
    (ran : (leafWorld img clip classFuel).call name args s = some (v,t)) :
    (groupWorld img clip classFuel alt).call name args s = some (v,t) := by
  simp only [groupWorld,ran]
  rfl

private theorem arg_eq (img : Array String) (clip classFuel : Nat) (alt : AltCall)
    (s : Store) (a : Arg) :
    a.eval (leafWorld img clip classFuel) s = a.eval (groupWorld img clip classFuel alt) s := by
  cases a <;> rfl

private theorem cast_eq (img : Array String) (clip classFuel : Nat) (alt : AltCall)
    (s : Store) (c : Cast) (v : Val) :
    c.eval (leafWorld img clip classFuel) s v = c.eval (groupWorld img clip classFuel alt) s v := by
  cases c <;> cases v <;> rfl

private theorem args_eq (img : Array String) (clip classFuel : Nat) (alt : AltCall)
    (s : Store) (args : List Arg) :
    args.mapM (·.eval (leafWorld img clip classFuel) s) =
      args.mapM (·.eval (groupWorld img clip classFuel alt) s) := by
  have eqf : (fun a : Arg => a.eval (leafWorld img clip classFuel) s) =
      (fun a : Arg => a.eval (groupWorld img clip classFuel alt) s) := by
    funext a
    exact arg_eq _ _ _ _ _ _
  rw [eqf]

private theorem rhs_eq (img : Array String) (clip classFuel : Nat) (alt : AltCall)
    (s : Store) (r : Rhs) :
    r.eval (leafWorld img clip classFuel) s = r.eval (groupWorld img clip classFuel alt) s := by
  cases r with
  | use => simp only [Rhs.eval,arg_eq img clip classFuel alt]
  | ref | disc => rfl
  | cast => simp only [Rhs.eval,arg_eq img clip classFuel alt,cast_eq img clip classFuel alt]
  | wordOp => simp only [Rhs.eval,arg_eq img clip classFuel alt]
  | make => simp only [Rhs.eval,args_eq img clip classFuel alt]
  | op name args =>
    cases args with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp only [Rhs.eval,arg_eq img clip classFuel alt]
      | cons b tail =>
        cases tail with
        | nil => simp only [Rhs.eval,arg_eq img clip classFuel alt]
        | cons => rfl

private theorem assigned_eq (img : Array String) (clip classFuel : Nat) (alt : AltCall)
    (s : Store) (body : List (Loc × Rhs)) :
    assignAll (leafWorld img clip classFuel) s body = assignAll (groupWorld img clip classFuel alt) s body := by
  unfold assignAll
  have eqf : (fun (u : Store) (pr : Loc × Rhs) =>
      (pr.2.eval (leafWorld img clip classFuel) u).bind (store u pr.1)) =
      (fun u pr => (pr.2.eval (groupWorld img clip classFuel alt) u).bind (store u pr.1)) := by
    funext u pr
    rw [rhs_eq img clip classFuel alt]
  rw [eqf]

private theorem end_ext (img : Array String) (clip classFuel : Nat) (alt : AltCall) (s t : Store) (e : End) (pc : Nat)
    (ran : e.next (leafWorld img clip classFuel) s = some (pc,t)) :
    e.next (groupWorld img clip classFuel alt) s = some (pc,t) := by
  cases e with
  | goto | ret | stop => exact ran
  | switch =>
    simpa only [End.next,arg_eq img clip classFuel alt] using ran
  | check =>
    simpa only [End.next,arg_eq img clip classFuel alt] using ran
  | drop d n =>
    cases got : dropArgs s d with
    | none => simp [End.next,got] at ran
    | some args =>
      cases called : (leafWorld img clip classFuel).call "@drop" args s with
      | none => simp [End.next,got,called] at ran
      | some pair =>
        obtain ⟨v,u⟩ := pair
        have called' := groupCallExt img clip classFuel alt _ _ _ _ _ called
        simpa [End.next,got,called,called'] using ran
  | call d name xs n =>
    cases got : xs.mapM (·.eval (leafWorld img clip classFuel) s) with
    | none => simp [End.next,got] at ran
    | some args =>
      cases called : (leafWorld img clip classFuel).call name args s with
      | none => simp [End.next,got,called] at ran
      | some pair =>
        obtain ⟨v,u⟩ := pair
        have called' := groupCallExt img clip classFuel alt _ _ _ _ _ called
        have got' := (args_eq img clip classFuel alt s xs) ▸ got
        simpa [End.next,got,got',called,called'] using ran

theorem runGroupExt (img : Array String) (clip classFuel : Nat) (alt : AltCall) (g : List Code) (fuel more : Nat)
    (pc : Nat) (s t : Store) (ran : run (leafWorld img clip classFuel) g fuel pc s = some t) :
    run (groupWorld img clip classFuel alt) g (fuel+more) pc s = some t := by
  induction fuel generalizing pc s with
  | zero => simp [run] at ran
  | succ n ih =>
    rw [show n + 1 + more = n + more + 1 by omega]
    cases got : g[pc]? with
    | none => simp [run,got] at ran
    | some c =>
      cases assigned : assignAll (leafWorld img clip classFuel) s c.body with
      | none => simp [run,got,assigned] at ran
      | some u =>
        have assigned' : assignAll (groupWorld img clip classFuel alt) s c.body = some u :=
          (assigned_eq img clip classFuel alt s c.body) ▸ assigned
        by_cases ret : c.last = .ret
        · simpa [run,got,assigned,assigned',ret] using ran
        · cases moved : c.last.next (leafWorld img clip classFuel) u with
          | none => simp [run,got,assigned,ret,moved] at ran
          | some pair =>
            obtain ⟨q,v⟩ := pair
            have moved' := end_ext img clip classFuel alt u v c.last q moved
            simp [run,got,assigned,ret,moved] at ran
            simpa [run,got,assigned',ret,moved'] using ih q v ran


theorem groupReturnsExt {img : Array String} {clip classFuel : Nat} (alt : AltCall)
    {g pc s P} (ran : Returns (leafWorld img clip classFuel) g pc s P) :
    Returns (groupWorld img clip classFuel alt) g pc s P := by
  obtain ⟨n,t,h,done⟩ := ran
  exact ⟨n,t,h,fun k => runGroupExt img clip classFuel alt g n k pc s t (by simpa using done 0)⟩

end RegexRel.OneReader.ParserAtomLeaves
