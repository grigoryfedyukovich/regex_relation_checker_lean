import RegexRel.OneReader.ReportAssumptionsCallers
import RegexRel.OneReader.BuildRefusalFacts

namespace RegexRel.OneReader.ReportAssumptionsAdapter
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4MatchReport (modelBase)
open BuildRefusal BuildRefusalCapture
open BaseReport (OpaqueValue)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- The same refusal world, except the real base_report service now invokes
the checked base_report world with its checked assumptions call. All other
services, including both explicit drops and their journal, are delegated
unchanged. -/
def refusalWorld (img : Array String) (r : Runtime) (enc : OpaqueValue) : World where
  tagNumber := (BuildRefusal.world img r enc).tagNumber
  const := (BuildRefusal.world img r enc).const
  call name args s :=
    if name = "base_report" then
      (baseInvokeArgs img r enc s args).map (·,s)
    else (BuildRefusal.world img r enc).call name args s

def refusalInvoke (img : Array String) (r : Runtime) (enc : OpaqueValue) (s : Store) (a : Input) : Option (Val × Val) := do
  guard (BuildRefusal.gate img)
  let g ← refusalRead
  let t ← run (refusalWorld img r enc) g 8 0 (BuildRefusal.frame s a)
  return (t 0,t dropSlot)

theorem refusal_assign_same (img : Array String) (r : Runtime) (enc : OpaqueValue) (s : Store) (xs : List (Loc × Rhs)) :
    assignAll (refusalWorld img r enc) s xs = assignAll (BuildRefusal.world img r enc) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,v⟩
    have hv : v.eval (refusalWorld img r enc) s = v.eval (BuildRefusal.world img r enc) s := by cases v <;> rfl
    change ((v.eval (refusalWorld img r enc) s).bind (store s p)).bind (fun mid => assignAll (refusalWorld img r enc) mid xs) =
      ((v.eval (BuildRefusal.world img r enc) s).bind (store s p)).bind (fun mid => assignAll (BuildRefusal.world img r enc) mid xs)
    rw [hv]
    simp only [ih]

theorem refusal_prefix {img} (msgOk : BuilderErrorMessage.check img = true)
    (r : Runtime) (enc : OpaqueValue) (s : Store) (a : Input) (fuel : Nat) :
    run (refusalWorld img r enc) refusalCode (fuel+3) 0 (BuildRefusal.frame s a) =
      run (refusalWorld img r enc) refusalCode fuel 6 (payloadFrame s a) := by
  let t := (BuildRefusal.frame s a).set 11 (.nat (errorNumber a.kind))
  have h0 : advance (refusalWorld img r enc) refusalCode[0] (BuildRefusal.frame s a) = some (branch a.kind,t) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have h1 : advance (refusalWorld img r enc) (branchCode a.kind) t = some (5,selected s a) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have at1 : refusalCode[branch a.kind]? = some (branchCode a.kind) := by cases a.kind <;> rfl
  have live1 : (branchCode a.kind).last ≠ .ret := by cases a.kind <;> decide
  have h5 : advance (refusalWorld img r enc) refusalCode[5] (selected s a) = some (6,payloadFrame s a) := by
    have hass : assignAll (refusalWorld img r enc) (selected s a) refusalCode[5].body = some (payloadArgs s a) := by
      rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
    unfold advance; rw [hass]
    have err : payloadArgs s a 3 = BuilderErrorMessage.tag a.kind := by
      rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
    change ((refusalWorld img r enc).call "NfaBuildError::message" [payloadArgs s a 3] (payloadArgs s a)).bind
      (fun (v,t) => some (6,t.set 21 v)) = _
    rw [err]
    change ((BuilderErrorMessage.runMessage img (BuilderErrorMessage.tag a.kind)).bind
      (fun v => some (v,payloadArgs s a))).bind (fun (v,t) => some (6,t.set 21 v)) = _
    rw [BuilderErrorMessage.exact msgOk]; rfl
  rw [show fuel+3=(fuel+2)+1 by omega,BuildRefusal.runStep (fuel+2) rfl (by decide) h0,
    show fuel+2=(fuel+1)+1 by omega,BuildRefusal.runStep (fuel+1) at1 live1 h1,
    BuildRefusal.runStep fuel rfl (by decide) h5]

theorem refusal_base_same {img r enc} (base : BaseReport.admitted img = true)
    (cap : ReportAssumptions.gate img = true) (s : Store) (a : Input)
    (fit : ReportAssumptions.WordFit a.config) (runtime : RuntimeFits r enc a.config) :
    advance (refusalWorld img r enc) refusalCode[6] (payloadFrame s a) =
      advance (BuildRefusal.world img r enc) refusalCode[6] (payloadFrame s a) := by
  have hass : assignAll (BuildRefusal.world img r enc) (payloadFrame s a) refusalCode[6].body = some (baseFrame s a) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have args : [baseFrame s a 1,baseFrame s a 19,baseFrame s a 20,baseFrame s a 8,baseFrame s a 21,
      baseFrame s a 22,baseFrame s a 23,baseFrame s a 15,baseFrame s a 5,baseFrame s a 24,
      baseFrame s a 25,baseFrame s a 7] = BaseReport.argumentValues (baseArgs a) configRef := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have cfg : receiver (baseFrame s a) configRef = some (none,BaseReport.configValue a.config) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  unfold advance
  rw [refusal_assign_same,hass]
  change ((refusalWorld img r enc).call "base_report" [baseFrame s a 1,baseFrame s a 19,baseFrame s a 20,
    baseFrame s a 8,baseFrame s a 21,baseFrame s a 22,baseFrame s a 23,baseFrame s a 15,
    baseFrame s a 5,baseFrame s a 24,baseFrame s a 25,baseFrame s a 7] (baseFrame s a)).bind
      (fun (v,t) => some (7,t.set 18 v)) =
    ((BuildRefusal.world img r enc).call "base_report" [baseFrame s a 1,baseFrame s a 19,baseFrame s a 20,
    baseFrame s a 8,baseFrame s a 21,baseFrame s a 22,baseFrame s a 23,baseFrame s a 15,
    baseFrame s a 5,baseFrame s a 24,baseFrame s a 25,baseFrame s a 7] (baseFrame s a)).bind
      (fun (v,t) => some (7,t.set 18 v))
  rw [args]
  have eq := baseInvokeArgs_same base cap (baseArgs a) (baseFrame s a) configRef fit runtime cfg
  change ((baseInvokeArgs img r enc (baseFrame s a) (BaseReport.argumentValues (baseArgs a) configRef)).map (·,baseFrame s a)).bind _ =
      ((BaseReport.invokeArgs img r enc (baseFrame s a) (BaseReport.argumentValues (baseArgs a) configRef)).bind
        (fun v => some (v,baseFrame s a))).bind _
  rw [eq]
  cases BaseReport.invokeArgs img r enc (baseFrame s a) (BaseReport.argumentValues (baseArgs a) configRef) <;> rfl


inductive RefusalTail : End → Prop
  | ret : RefusalTail .ret
  | call (d name args next) (other : name ≠ "base_report") (later : 7 ≤ next) :
      RefusalTail (.call d name args next)
  | drop (d next) (later : 7 ≤ next) : RefusalTail (.drop d next)

theorem refusal_tail_site {pc c} (tail : 7 ≤ pc) (found : refusalCode[pc]? = some c) :
    RefusalTail c.last := by
  have bound : pc < 11 := by
    change pc < refusalCode.length
    exact (List.getElem?_eq_some_iff.mp found).choose
  have all : pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10 := by omega
  rcases all with rfl|rfl|rfl|rfl
  · have same : c = refusalCode[7] := Option.some.inj (found.symm.trans rfl)
    rw [same]; exact .call _ _ _ _ (by decide) (by decide)
  · have same : c = refusalCode[8] := Option.some.inj (found.symm.trans rfl)
    rw [same]; exact .drop _ _ (by decide)
  · have same : c = refusalCode[9] := Option.some.inj (found.symm.trans rfl)
    rw [same]; exact .drop _ _ (by decide)
  · have same : c = refusalCode[10] := Option.some.inj (found.symm.trans rfl)
    rw [same]; exact .ret

theorem refusal_tail_next {img r enc s last} (site : RefusalTail last) :
    last.next (refusalWorld img r enc) s = last.next (BuildRefusal.world img r enc) s := by
  cases site with
  | ret => rfl
  | call d name args next other later =>
    have argEq : args.mapM (Arg.eval (refusalWorld img r enc) s) =
        args.mapM (Arg.eval (BuildRefusal.world img r enc) s) := by
      induction args with
      | nil => rfl
      | cons a xs ih =>
        have eq : a.eval (refusalWorld img r enc) s = a.eval (BuildRefusal.world img r enc) s := by cases a <;> rfl
        simp [List.mapM_cons,eq,ih]
    simp only [End.next]
    rw [argEq]
    simp only [refusalWorld,if_neg other]
  | drop d next later =>
    simp only [End.next,refusalWorld,show "@drop" ≠ "base_report" from by decide,if_false]

theorem refusal_tail_bound {w s last next t} (site : RefusalTail last)
    (ran : last.next w s = some (next,t)) : 7 ≤ next := by
  cases site with
  | ret => contradiction
  | call d name args target other later =>
    change ((args.mapM (Arg.eval w s)).bind fun vs =>
      (w.call name vs s).bind fun (v,u) =>
      (store u d v).bind fun out => some (target,out)) = some (next,t) at ran
    obtain ⟨args,_,call⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨v,u⟩,_,stored⟩ := Option.bind_eq_some_iff.mp call
    obtain ⟨out,_,eq⟩ := Option.bind_eq_some_iff.mp stored
    have same := (Prod.mk.inj (Option.some.inj eq)).1
    omega
  | drop d target later =>
    change ((dropArgs s d).bind fun args =>
      (w.call "@drop" args s).bind (finishDrop s d target)) = some (next,t) at ran
    obtain ⟨args,_,call⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨value,called,finished⟩ := Option.bind_eq_some_iff.mp call
    rcases value with ⟨v,u⟩
    cases v <;> try contradiction
    rename_i tag fields
    cases fields with
    | cons _ _ => simp [finishDrop] at finished
    | nil =>
      by_cases h : tag = "()"
      · subst tag
        change ((locate s d).bind fun (root,path) =>
          (put .released (u root) path).bind fun v => some (target,u.set root v)) = some (next,t) at finished
        obtain ⟨⟨root,path⟩,_,stored⟩ := Option.bind_eq_some_iff.mp finished
        obtain ⟨value,_,eq⟩ := Option.bind_eq_some_iff.mp stored
        have same := (Prod.mk.inj (Option.some.inj eq)).1
        omega
      · simp [finishDrop,h] at finished

/-- After the base report returns, ownership and the two original drops
are delegated unchanged. All suffix transitions, including stuck ones,
are identical. -/
theorem refusal_suffix_same (img : Array String) (r : Runtime) (enc : OpaqueValue) (fuel pc : Nat) (s : Store)
    (tail : 7 ≤ pc) :
    run (refusalWorld img r enc) refusalCode fuel pc s =
      run (BuildRefusal.world img r enc) refusalCode fuel pc s := by
  induction fuel generalizing pc s with
  | zero => rfl
  | succ fuel ih =>
    cases found : refusalCode[pc]? with
    | none => simp [run,found]
    | some c =>
      have site := refusal_tail_site tail found
      simp only [run,found]
      change ((assignAll (refusalWorld img r enc) s c.body).bind fun mid =>
        if c.last = .ret then some mid else
          (c.last.next (refusalWorld img r enc) mid).bind (fun (next,t) => run (refusalWorld img r enc) refusalCode fuel next t)) =
        ((assignAll (BuildRefusal.world img r enc) s c.body).bind fun mid =>
        if c.last = .ret then some mid else
          (c.last.next (BuildRefusal.world img r enc) mid).bind (fun (next,t) => run (BuildRefusal.world img r enc) refusalCode fuel next t))
      rw [refusal_assign_same]
      cases hb : assignAll (BuildRefusal.world img r enc) s c.body with
      | none => rfl
      | some mid =>
        change (if c.last = .ret then some mid else
          (c.last.next (refusalWorld img r enc) mid).bind (fun (next,t) => run (refusalWorld img r enc) refusalCode fuel next t)) =
          (if c.last = .ret then some mid else
          (c.last.next (BuildRefusal.world img r enc) mid).bind (fun (next,t) => run (BuildRefusal.world img r enc) refusalCode fuel next t))
        rw [refusal_tail_next site]
        by_cases ret : c.last = .ret
        · simp [ret]
        · simp only [ret,if_false]
          cases hn : c.last.next (BuildRefusal.world img r enc) mid with
          | none => rfl
          | some out =>
            rcases out with ⟨next,t⟩
            exact ih next t (refusal_tail_bound site hn)

theorem refusalInvoke_same {img r enc s a} (checked : BuildRefusal.gate img = true)
    (cap : ReportAssumptions.gate img = true) (fit : ReportAssumptions.WordFit a.config)
    (runtime : RuntimeFits r enc a.config) (widths : BaseReport.WordInputs (baseArgs a)) :
    refusalInvoke img r enc s a = runRefusal img r enc s a := by
  have valid := checked
  simp only [BuildRefusal.gate,Bool.and_eq_true] at valid
  obtain ⟨⟨bodyOk,msgOk⟩,baseOk⟩ := valid
  unfold refusalInvoke runRefusal
  rw [checked,refusalLowered bodyOk]
  change (run (refusalWorld img r enc) refusalCode 8 0 (BuildRefusal.frame s a)).bind (fun t => some (t 0,t dropSlot)) =
    (run (BuildRefusal.world img r enc) refusalCode 8 0 (BuildRefusal.frame s a)).bind (fun t => some (t 0,t dropSlot))
  rw [refusal_prefix msgOk r enc s a 5,BuildRefusal.prefixRun msgOk r enc s a 5]
  have old := BuildRefusal.baseAdvance baseOk r enc s a widths
  have new := (refusal_base_same baseOk cap s a fit runtime).trans old
  by_cases fits : (modelBase (baseArgs a)).total < 2^128
  · simp only [fits,ite_true] at old new
    rw [BuildRefusal.runStep 4 rfl (by decide) old,BuildRefusal.runStep 4 rfl (by decide) new,
      refusal_suffix_same img r enc 4 7 _ (by decide)]
  · simp only [fits,ite_false] at old new
    rw [BuildRefusal.runStepNone 4 rfl (by decide) old,BuildRefusal.runStepNone 4 rfl (by decide) new]

theorem refusalInvoke_exact {img r enc s a} (checked : BuildRefusal.gate img = true)
    (cap : ReportAssumptions.gate img = true) (fit : ReportAssumptions.WordFit a.config)
    (runtime : RuntimeFits r enc a.config) (widths : BaseReport.WordInputs (baseArgs a)) :
    refusalInvoke img r enc s a =
      if (modelBase (baseArgs a)).total < 2^128 then
        (BuildRefusal.expectedValue r enc a).map (·,expectedLog r enc) else none := by
  rw [refusalInvoke_same checked cap fit runtime widths]
  exact BuildRefusal.exact checked r enc s a widths

end RegexRel.OneReader.ReportAssumptionsAdapter
