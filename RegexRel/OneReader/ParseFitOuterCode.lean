import RegexRel.OneReader.ParserOuterWorld
import RegexRel.OneReader.ParseFitLocal
import RegexRel.OneReader.Link

/-! Replay the parser's outer captured control flow on its ordinary
stack frame. The live configuration reference is forwarded to the
inner parser. All stores at the return are explicit. -/
namespace RegexRel.OneReader.ClosedRegistry.ParseFit
open ParserOuter
set_option maxRecDepth 25000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

def guardName := "check_group_depth"
def innerName := "parse_inner"

def mapGuardName :=
  "Result::<(), FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>"

def mapExprName :=
  "Result::<Expr, FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>"

def branchName := "<Result<(), FrontendError> as Try>::branch"

def residualName :=
  "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual"

def guardReturned (s : Store) (r : Val) := s.set 5 r

def mappedGuard (s : Store) (r mapped : Val) (drop : Option Val) :=
  (afterDefault (guardReturned s r) drop).set 4 mapped

def branchedGuard (s : Store) (r mapped branch : Val) (drop : Option Val) :=
  (mappedGuard s r mapped drop).set 3 branch

def stopped (s : Store) (r mapped : Val) (drop : Option Val) :=
  (branchedGuard s r mapped (.node "Break" [mapped]) drop).set 6 (.nat 1)

def enteredInner (s : Store) :=
  (branchedGuard s GroupDepth.okValue GroupDepth.okValue
    (.node "Continue" [.node "()" []]) none).set 6 (.nat 0)

def guardExit (s : Store) (r mapped : Val) (drop : Option Val) :=
  ((stopped s r mapped drop).set 7 mapped).set 0 mapped

def innerExit (s : Store) (r mapped : Val) (drop : Option Val) :=
  (afterDefault ((enteredInner s).set 8 r) drop).set 0 mapped

structure OuterOps (w : World) : Prop where
  continueTag : w.tagNumber "Continue" = 0
  breaks : w.tagNumber "Break" = 1
  constant : w.const "FrontendError::with_default_hint" = some defaultFn
  branch : ∀ r s, w.call branchName [r] s = (branch r).map (·,s)
  residual : ∀ e s, w.call residualName [.node "Err" [e]] s = some (.node "Err" [e],s)

private theorem step_run {w : World} {g : List Code} {pc next fuel : Nat} {s t : Store} {c : Code}
    (atpc : g[pc]? = some c) (moved : advance w c s = some (next,t)) :
    run w g (fuel+1) pc s = run w g fuel next t := by
  unfold advance at moved
  obtain ⟨a,assigned,branch⟩ := Option.bind_eq_some_iff.mp moved
  have nonreturn : c.last ≠ .ret := by
    intro ret
    rw [ret] at branch
    contradiction
  simp [run,atpc,assigned,nonreturn,branch]

local macro "outerStep" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (simp [advance,assignAll,End.next,Rhs.eval,Arg.eval,OneReader.load,OneReader.store,
    locate,walk,sub,put,truth,Store.set,$h,*] <;> rfl))

theorem run_guard_error {w : World} (ops : OuterOps w) (s : Store) (text : String)
    (r : Val) (err : Val) (drop : Option Val)
    (textArg : s 1 = .str text)
    (guard : w.call guardName [.str text] s = some (r,s))
    (mapError : w.call mapGuardName [r,defaultFn] (guardReturned s r) =
      some (.node "Err" [err],afterDefault (guardReturned s r) drop)) (extra : Nat) :
    run w parseCode (6+extra) 0 s = some (guardExit s r (.node "Err" [err]) drop) := by
  obtain ⟨_,stoppedTag,constant,branch,residual⟩ := ops
  have convert := branch (.node "Err" [err]) (mappedGuard s r (.node "Err" [err]) drop)
  change w.call _ _ _ = some (.node "Break" [.node "Err" [err]],_) at convert
  have returned := residual err ((stopped s r (.node "Err" [err]) drop).set 7 (.node "Err" [err]))
  have h0 : advance w parse0 s = some (1,guardReturned s r) := by
    have called : w.call "check_group_depth" [.str text] s = some (r,s) := guard
    outerStep [parse0,textArg,called,guardReturned]
  have h1 : advance w parse1 (guardReturned s r) =
      some (2,mappedGuard s r (.node "Err" [err]) drop) := by
    simp only [mapGuardName,guardReturned] at mapError
    outerStep [parse1,constant,mapError,guardReturned,mappedGuard]
  have h2 : advance w parse2 (mappedGuard s r (.node "Err" [err]) drop) =
      some (3,branchedGuard s r (.node "Err" [err]) (.node "Break" [.node "Err" [err]]) drop) := by
    simp only [branchName,mappedGuard] at convert
    outerStep [parse2,convert,mappedGuard,branchedGuard]
  have h3 : advance w parse3
      (branchedGuard s r (.node "Err" [err]) (.node "Break" [.node "Err" [err]]) drop) =
      some (6,stopped s r (.node "Err" [err]) drop) := by
    outerStep [parse3,stoppedTag,branchedGuard,stopped]
  have h6 : advance w parse6 (stopped s r (.node "Err" [err]) drop) =
      some (8,guardExit s r (.node "Err" [err]) drop) := by
    simp only [residualName,stopped,branchedGuard] at returned
    outerStep [parse6,returned,guardExit,stopped,branchedGuard]
  apply run_add_fuel _ extra
  rw [step_run (c := parse0) rfl h0,step_run (c := parse1) rfl h1,
    step_run (c := parse2) rfl h2,step_run (c := parse3) rfl h3,
    step_run (c := parse6) rfl h6]
  rfl

theorem run_inner {w : World} (ops : OuterOps w) (s : Store) (text : String)
    (config r mapped : Val) (drop : Option Val)
    (textArg : s 1 = .str text) (configArg : s 2 = config)
    (guard : w.call guardName [.str text] s = some (GroupDepth.okValue,s))
    (mapOk : w.call mapGuardName [GroupDepth.okValue,defaultFn] (guardReturned s GroupDepth.okValue) =
      some (GroupDepth.okValue,guardReturned s GroupDepth.okValue))
    (inner : w.call innerName [.str text,config] (enteredInner s) = some (r,enteredInner s))
    (mapInner : w.call mapExprName [r,defaultFn] ((enteredInner s).set 8 r) =
      some (mapped,afterDefault ((enteredInner s).set 8 r) drop)) (extra : Nat) :
    run w parseCode (7+extra) 0 s = some (innerExit s r mapped drop) := by
  obtain ⟨continueTag,_,constant,branch,_⟩ := ops
  have convert := branch GroupDepth.okValue (mappedGuard s GroupDepth.okValue GroupDepth.okValue none)
  change w.call _ _ _ = some (.node "Continue" [.node "()" []],_) at convert
  let ok := GroupDepth.okValue
  let continuation : Val := .node "Continue" [.node "()" []]
  have h0 : advance w parse0 s = some (1,guardReturned s ok) := by
    have called : w.call "check_group_depth" [.str text] s = some (ok,s) := guard
    outerStep [parse0,textArg,called,guardReturned]
  have h1 : advance w parse1 (guardReturned s ok) = some (2,mappedGuard s ok ok none) := by
    simp only [mapGuardName,guardReturned] at mapOk
    outerStep [parse1,constant,mapOk,guardReturned,mappedGuard,afterDefault,ok]
  have h2 : advance w parse2 (mappedGuard s ok ok none) =
      some (3,branchedGuard s ok ok continuation none) := by
    simp only [branchName,mappedGuard,afterDefault] at convert
    outerStep [parse2,convert,mappedGuard,branchedGuard,afterDefault,ok,continuation]
  have h3 : advance w parse3 (branchedGuard s ok ok continuation none) =
      some (5,enteredInner s) := by
    outerStep [parse3,continueTag,branchedGuard,enteredInner,ok,continuation]
  have h5 : advance w parse5 (enteredInner s) = some (7,(enteredInner s).set 8 r) := by
    simp only [innerName,enteredInner,branchedGuard,mappedGuard,afterDefault,guardReturned] at inner
    outerStep [parse5,textArg,configArg,inner,enteredInner,branchedGuard,mappedGuard,afterDefault,guardReturned]
  have h7 : advance w parse7 ((enteredInner s).set 8 r) =
      some (8,innerExit s r mapped drop) := by
    simp only [mapExprName] at mapInner
    outerStep [parse7,constant,mapInner,innerExit]
  apply run_add_fuel _ extra
  rw [step_run (c := parse0) rfl h0,step_run (c := parse1) rfl h1,
    step_run (c := parse2) rfl h2,step_run (c := parse3) rfl h3,
    step_run (c := parse5) rfl h5,step_run (c := parse7) rfl h7]
  rfl

theorem afterDefault_local {k s drop} (room : defaultLog < k) :
    SameAbove k s (afterDefault s drop) := by
  cases drop with
  | none => exact SameAbove.refl _ _
  | some dropped => exact SameAbove.set room dropped

theorem guardExit_local {k s r mapped drop} (room : 90 < k) :
    SameAbove k s (guardExit s r mapped drop) := by
  have slot : defaultLog < k := room
  unfold guardExit stopped branchedGuard mappedGuard guardReturned
  exact (SameAbove.set (j := 5) (by omega) _).trans
    ((afterDefault_local slot).trans
      ((SameAbove.set (j := 4) (by omega) _).trans
        ((SameAbove.set (j := 3) (by omega) _).trans
          ((SameAbove.set (j := 6) (by omega) _).trans
            ((SameAbove.set (j := 7) (by omega) _).trans
              (SameAbove.set (j := 0) (by omega) _))))))

theorem innerExit_local {k s r mapped drop} (room : 90 < k) :
    SameAbove k s (innerExit s r mapped drop) := by
  have slot : defaultLog < k := room
  unfold innerExit enteredInner branchedGuard mappedGuard guardReturned
  exact (SameAbove.set (j := 5) (by omega) _).trans
    ((SameAbove.set (j := 4) (by omega) _).trans
      ((SameAbove.set (j := 3) (by omega) _).trans
        ((SameAbove.set (j := 6) (by omega) _).trans
          ((SameAbove.set (j := 8) (by omega) _).trans
            ((afterDefault_local slot).trans
              (SameAbove.set (j := 0) (by omega) _))))))

end RegexRel.OneReader.ClosedRegistry.ParseFit
