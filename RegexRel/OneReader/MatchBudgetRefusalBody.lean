import RegexRel.OneReader.MatchSizeRefusalBody

namespace RegexRel.OneReader.MatchSizeRefusal
open ParserOuter MatchParserRefusal
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- Explicit graph destruction on the post-build timeout path. This is
separate from the expression and report-local journals. -/
def graphDrop (base : World) : World :=
  { base with call := fun name args s =>
    if name = "@drop" then
      match args with
      | [.ref 37 [],graph] => some (.node "()" [],s.set 73 (MatchRoute.record (s 73) 37 graph))
      | _ => base.call name args s
    else base.call name args s }

def timeoutWorld (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (sf B R depth bf : Nat) : World :=
  sizeWorld (graphDrop base) img r enc cfg form sf B R depth bf

def timeoutReportValue (r : Runtime) (enc : Value → Val) (cfg : NativeConfig)
    (count parse build : Nat) : Val :=
  BuildRefusal.shaped r enc (input cfg .timeout count parse build)
    (.node "Some" [.str "regex"]) (.node "None" [])

theorem timeoutWorld_report {img : Array String} (gate : BuildRefusal.gate img = true)
    (base : World) (r : Runtime) (enc : Value → Val) (cfg : NativeConfig) (form : ConfigForm)
    (sf B R depth bf count parse build : Nat) (fits : parse+build < 2^128) (s : Store)
    (config : s 70 = form.packet cfg) (owner : s 71 = .node "AutomataBackend" []) :
    (timeoutWorld base img r enc cfg form sf B R depth bf).call "build_refusal_report"
      [.node "Match" [],.str "regex",.node "Timeout" [],counts count,.ref 70 [],times parse build,matchReceiver] s =
      some (timeoutReportValue r enc cfg count parse build,s.set 74 (BuildRefusal.expectedLog r enc)) := by
  have called := installedRefusal_exact gate (baseWithZero (graphDrop base)) r enc cfg form
    .timeout count parse build fits s config owner
  simp [timeoutWorld,sizeWorld,MatchSizeBuilderCalls.install,timeoutReportValue,← show BuilderErrorMessage.tag .timeout = .node "Timeout" [] from rfl,called]

@[simp] theorem timeoutWorld_dropGraph (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (sf B R depth bf : Nat) (s : Store) (graph : Val) :
    (timeoutWorld base img r enc cfg form sf B R depth bf).call "@drop" [.ref 37 [],graph] s =
      some (.node "()" [],s.set 73 (MatchRoute.record (s 73) 37 graph)) := rfl

@[simp] theorem timeoutWorld_dropExpr (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (sf B R depth bf : Nat) (s : Store) (expr : Val) :
    (timeoutWorld base img r enc cfg form sf B R depth bf).call "@drop" [.ref 6 [],expr] s =
      some (.node "()" [],s.set 73 (MatchRoute.record (s 73) 6 expr)) := rfl

def TimeoutExit (r : Runtime) (enc : Value → Val) (cfg : NativeConfig) (count parse build : Nat)
    (expr graph history : Val) (s : Store) : Prop :=
  s 0 = .node "Ok" [timeoutReportValue r enc cfg count parse build] ∧
    s 6 = .released ∧ s 37 = .released ∧
    s 73 = MatchRoute.record (MatchRoute.record history 37 graph) 6 expr ∧
    s 74 = BuildRefusal.expectedLog r enc ∧ s 94 = noWorker

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      dropArgs,finishDrop,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

/-- After the actual remaining-budget discriminator reaches bb23, the
captured timeout branch calls the real refusal report, then destroys
graph followed by expression, retaining actual drop journals. No worker
or validation call is executed. Independent budget/size/build proofs
establish the live fields at bb23 in the enclosing caller. -/
theorem timeoutSuffix {img : Array String} (gate : BuildRefusal.gate img = true)
    (base : World) (r : Runtime) (enc : Value → Val) (cfg : NativeConfig) (form : ConfigForm)
    (sf B R depth bf count parse build : Nat) (fits : parse+build < 2^128)
    (s : Store) (expr graph history : Val) (fields : Fields cfg form parse expr history s)
    (counted : s 28 = .nat count) (built : s 37 = graph) (elapsedBuild : s 39 = .nat build) :
    Returns (timeoutWorld base img r enc cfg form sf B R depth bf) MatchRoute.coreCode 23 s
      (TimeoutExit r enc cfg count parse build expr graph history) := by
  obtain ⟨ref,backend,owned,elapsed,conf,owner,hist,worker⟩ := fields
  have called (t : Store) (cfgReady : t 70 = form.packet cfg) (ownerReady : t 71 = .node "AutomataBackend" []) :=
    timeoutWorld_report gate base r enc cfg form sf B R depth bf count parse build fits t cfgReady ownerReady
  refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      dropArgs,finishDrop,ref,backend,elapsed,counted,elapsedBuild]
    rw [show Val.node "" [.nat count,.node "None" []] = counts count from rfl,
        show Val.node "" [.nat parse,.nat build] = times parse build from rfl,called]
    all_goals first | rfl | simp [conf,owner]) ?_
  go []
  go [built,hist]
  go [owned,hist]
  refine Returns.done rfl rfl rfl ?_
  simp [TimeoutExit,owned,built,hist,worker]

end RegexRel.OneReader.MatchSizeRefusal
