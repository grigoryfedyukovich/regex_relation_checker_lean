import RegexRel.OneReader.RankEval
import RegexRel.OneReader.ForwardCliDefaultDiagnostic
import RegexRel.OneReader.MatchPathRun

/-! A non-unsupported parser failure in the installed Match core needs
only the actual parser result at one specific caller. The controller
executes its two error children without a supplied call list. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup.Early
open ClosedRegistry ParserOuter
open MatchRelA4Unsupported (FrontendError)
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

def parseStore (s : Store) := s.set 5 (.node "Instant" [])

def Services (w : World) (s : Store) : Prop :=
  w.tagNumber "Err" = 1 ∧
  w.const "analysis::analyze_match_with_backend::promoted[0]" = some (.ref 72 []) ∧
  w.call "Instant::now" [] s = some (.node "Instant" [],s)

def Refused (w : World) (s : Store) (p : String) (e : FrontendError) : Prop :=
  w.call "parse" [.str p,.ref 70 []] (parseStore s) =
    some (.node "Err" [FrontendErrors.encoded e],parseStore s)

def Ended (w : World) (fuel pc : Nat) (s : Store) (e : FrontendError) (old : Store) : Prop :=
  ∃ t, run w MatchRoute.coreCode fuel pc s = some t ∧ t 0 = Diagnostic.inputError e ∧
    t 73 = old 73 ∧ t 74 = old 74 ∧ t 94 = old 94 ∧ t 95 = old 95

private theorem back {w : World} {z : Code} {p q fuel : Nat} {s t : Store}
    {e : FrontendError} {old : Store}
    (at_ : MatchRoute.coreCode[p]? = some z) (step : advance w z s = some (q,t))
    (tail : Ended w fuel q t e old) : Ended w (fuel+1) p s e old := by
  unfold Ended
  rw [MatchSizeBuilderCalls.run_advance at_ step]
  exact tail

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

local macro "nextBlock" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine back rfl (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,OneReader.load,OneReader.store,OneReader.locate,OneReader.walk,OneReader.sub,OneReader.put,End.next,truth,
      dropArgs,finishDrop,MatchRoute.initial, $h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem core (cfg : Setup) (depth extra : Nat) (seed : Store) (pattern : String)
    (subject config owner : Val) (e : FrontendError) (ordinary : e.kind ≠ .unsupported)
    (leaf : ErrorLeaf.gate cfg.img = true) (checked : errorLeafGate cfg.img = true) :
    let w := cfg.machine.eval (depth+1) Portal.membership.core
    let s := MatchRoute.initial seed (.str pattern) subject config owner
    Services w s → Refused w s pattern e → Ended w (extra+8) 0 s e s := by
  intro w s svc parsed
  obtain ⟨tag,promoted,clock⟩ := svc
  unfold Refused parseStore at parsed
  unfold s MatchRoute.initial at parsed clock
  have calls (l : ErrorLeaf) (args : List Val) (t : Store) :
      w.call l.name args t = (installReportErrorLeaves w cfg.img).call l.name args t := by
    have direct : Portal.membership.core.policy.child l.name = true := by cases l <;> rfl
    rw [ErrorLeaf.match_call,ErrorLeaf.realizes leaf]
    exact cfg.error_call .membership l direct depth args t
  have kindCall (t : Store) (fromParse : t 7 = .node "Err" [FrontendErrors.encoded e])
      (promotion : t 72 = .node "Unsupported" []) :
      w.call "<FrontendErrorKind as PartialEq>::eq" [.ref 7 [0,0],.ref 72 []] t =
      some (.bool false,t) := by
    rw [show "<FrontendErrorKind as PartialEq>::eq" = ErrorLeaf.kind.name from rfl,calls]
    simpa only [ErrorLeaf.name,ordinary,decide_false] using
      installedKindEq_exact checked w t e fromParse promotion
  have intoCall (t : Store) :
      w.call "<FrontendError as Into<AnalyzeError>>::into" [FrontendErrors.encoded e] t =
        some (.node "Input" [FrontendErrors.encoded e],t) :=
    (calls .into _ _).trans (installedErrorInto_exact checked w t e)
  unfold s
  nextBlock [clock]
  nextBlock [parsed]
  nextBlock [tag]
  nextBlock [kindCall,promoted]
  nextBlock []
  nextBlock [intoCall]
  nextBlock []
  refine ⟨_,rfl,?_⟩
  simp [MatchRoute.initial,Diagnostic.inputError,Diagnostic.err]

end RegexRel.OneReader.ForwardCli.DefaultStartup.Early
