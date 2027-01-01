import RegexRel.OneReader.RelationOutcomeWorld
import RegexRel.OneReader.MatchPathRun

/-! Common checked tails of the two relation report constructors. The
selected arm must already be live in the caller's tuple; the constructor
then reads the actual graph lengths and invokes checked BaseReport. -/
namespace RegexRel.OneReader.RelationOutcome
open RelationOutcomeCapture MatchSizeBuilderCalls
open RustSearchMachine (Query ProductQuery)
open RustNfaArena (Nfa)
open MatchRelA4BaseReport (Runtime Value)
open MatchReport (RawResult Evidence)
open MatchJSON (Settings)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
@[local simp] private theorem ss (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem so (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

def selected (q : Request) : Val :=
  let a := baseInput q
  .node "" [BaseReport.verdictValue a.verdict,.str a.id,.str a.message,
    BaseReport.optionValue ReportHelpers.encodeWitness a.witness]

structure EmptyFrame (g : Nfa) (q : Request) (s : Store) : Prop where
  graphRef : s 1 = .ref 60 []
  outcome : s 2 = BaseReport.outcomeValue q.outcome
  configRef : s 3 = .ref 62 []
  parse : s 4 = .nat q.parseElapsed
  build : s 5 = .nat q.buildElapsed
  backend : s 6 = BaseReport.backendToken
  graph : s 60 = MatchOutcome.graphValue g
  config : s 62 = BaseReport.configValue q.config
  arm : s 11 = selected q


def emptyMid (q : Request) (s : Store) (g : Nfa) : Store :=
  let a := baseInput q
  let t := s.set 7 (BaseReport.verdictValue a.verdict)
  let t := ((t.set 8 (.str a.id)).set 9 (.str a.message)).set 10 (BaseReport.optionValue ReportHelpers.encodeWitness a.witness)
  (((t.set 27 (.node "Empty" [])).set 29 (.ref 60 [0])).set 28 (.nat g.states.length))

theorem empty_begin {img : Array String} (r : Runtime) (enc : Value → Val)
    (g : Nfa) (raw : RawResult) (cfg : Settings) (p b : Nat) (s : Store)
    (f : EmptyFrame g ⟨.single g,raw,cfg,p,b⟩ s) :
    advance (world img r enc) emptyCode[10] s =
      some (11,emptyMid ⟨.single g,raw,cfg,p,b⟩ s g) := by
  obtain ⟨ref,outcome,configRef,parse,build,backend,graph,config,arm⟩ := f
  simp [advance,emptyCode,selected,emptyMid,world,MatchOutcome.graphValue,
    assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,ss,so,ref,graph,arm,receiver]

theorem empty_end {img : Array String} (r : Runtime) (enc : Value → Val)
    (g : Nfa) (raw : RawResult) (cfg : Settings) (p b : Nat) (s : Store)
    (f : EmptyFrame g ⟨.single g,raw,cfg,p,b⟩ s) :
    let q : Request := ⟨.single g,raw,cfg,p,b⟩
    let t := (emptyMid q s g).set 30 (.node "None" [])
    advance (world img r enc) emptyCode[11] (emptyMid q s g) =
      (baseResult img r enc q).map (fun v => (12,t.set 0 v)) := by
  obtain ⟨ref,outcome,configRef,parse,build,backend,graph,config,arm⟩ := f
  let q : Request := ⟨.single g,raw,cfg,p,b⟩
  let t := (emptyMid q s g).set 30 (.node "None" [])
  have cfgHeld : t 62 = BaseReport.configValue q.config := by simp [t,emptyMid,q,config]
  have same := base_call_same img r enc q t cfgHeld
  have same' := same
  simp [t,q,emptyMid,baseArgs,baseInput,BaseReport.argumentValues,queryValue,sizes] at same'
  rw [show BaseReport.optionValue .nat none = .node "None" [] by rfl] at same'
  simp [advance,emptyCode,emptyMid,world,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
    End.next,ss,so,outcome,configRef,parse,build,backend,sizes,baseInput,same',t,q]
  cases h : baseResult img r enc q <;> rfl


private theorem runStep (w : World) (g : List Code) (fuel pc : Nat) (s : Store) (c : Code)
    (found : g[pc]? = some c) (live : c.last ≠ .ret) :
    run w g (fuel+1) pc s = (advance w c s).bind (fun (next,t) => run w g fuel next t) := by
  simp [run,found,live,advance,Option.bind_assoc]

theorem empty_tail {img : Array String} (r : Runtime) (enc : Value → Val)
    (g : Nfa) (raw : RawResult) (cfg : Settings) (p b fuel : Nat) (s : Store)
    (f : EmptyFrame g ⟨.single g,raw,cfg,p,b⟩ s) :
    (run (world img r enc) emptyCode (fuel+3) 10 s).map (· 0) =
      baseResult img r enc ⟨.single g,raw,cfg,p,b⟩ := by
  let q : Request := ⟨.single g,raw,cfg,p,b⟩
  rw [run_advance (by rfl) (empty_begin r enc g raw cfg p b s f)]
  rw [runStep (world img r enc) emptyCode (fuel+1) 11 (emptyMid q s g) emptyCode[11] (by rfl) (by decide)]
  rw [empty_end r enc g raw cfg p b s f]
  let t := (emptyMid q s g).set 30 (.node "None" [])
  change (((baseResult img r enc q).map (fun v => (12,t.set 0 v))).bind
    (fun (next,u) => run (world img r enc) emptyCode (fuel+1) next u)).map (· 0) =
      baseResult img r enc q
  cases h : baseResult img r enc q
  · rfl
  · simp [run,emptyCode,h,assignAll]


structure BinaryFrame (l r : Nfa) (q : Request) (s : Store) : Prop where
  query : s 1 = queryValue q.task
  leftRef : s 2 = .ref 60 []
  rightRef : s 3 = .ref 61 []
  outcome : s 4 = BaseReport.outcomeValue q.outcome
  configRef : s 5 = .ref 62 []
  parse : s 6 = .nat q.parseElapsed
  build : s 7 = .nat q.buildElapsed
  backend : s 8 = BaseReport.backendToken
  left : s 60 = MatchOutcome.graphValue l
  right : s 61 = MatchOutcome.graphValue r
  config : s 62 = BaseReport.configValue q.config
  arm : s 13 = selected q

end RegexRel.OneReader.RelationOutcome
