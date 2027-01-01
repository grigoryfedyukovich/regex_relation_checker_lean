import RegexRel.OneReader.RelationOutcomeTail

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

def binaryMid (q : Request) (s : Store) (g : Nfa) : Store :=
  let a := baseInput q
  let t := s.set 9 (BaseReport.verdictValue a.verdict)
  let t := ((t.set 10 (.str a.id)).set 11 (.str a.message)).set 12 (BaseReport.optionValue ReportHelpers.encodeWitness a.witness)
  (t.set 50 (.ref 60 [0])).set 49 (.nat g.states.length)

def binaryBoth (q : Request) (s : Store) (l r : Nfa) : Store :=
  ((binaryMid q s l).set 53 (.ref 61 [0])).set 52 (.nat r.states.length)

theorem binary_begin {img : Array String} (runtime : Runtime) (enc : Value → Val)
    (k : ProductQuery) (l r : Nfa) (raw : RawResult) (cfg : Settings) (p b : Nat) (s : Store)
    (f : BinaryFrame l r ⟨.product k l r,raw,cfg,p,b⟩ s) :
    advance (world img runtime enc) binaryCode[24] s =
      some (25,binaryMid ⟨.product k l r,raw,cfg,p,b⟩ s l) := by
  obtain ⟨query,leftRef,rightRef,outcome,configRef,parse,build,backend,left,right,config,arm⟩ := f
  simp [advance,binaryCode,selected,binaryMid,world,MatchOutcome.graphValue,
    assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,ss,so,leftRef,left,arm,receiver]

theorem binary_right {img : Array String} (runtime : Runtime) (enc : Value → Val)
    (k : ProductQuery) (l r : Nfa) (raw : RawResult) (cfg : Settings) (p b : Nat) (s : Store)
    (f : BinaryFrame l r ⟨.product k l r,raw,cfg,p,b⟩ s) :
    let q : Request := ⟨.product k l r,raw,cfg,p,b⟩
    advance (world img runtime enc) binaryCode[25] (binaryMid q s l) =
      some (26,binaryBoth q s l r) := by
  obtain ⟨query,leftRef,rightRef,outcome,configRef,parse,build,backend,left,right,config,arm⟩ := f
  simp [advance,binaryCode,binaryMid,binaryBoth,world,MatchOutcome.graphValue,
    assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,ss,so,rightRef,right,receiver]

theorem binary_end {img : Array String} (runtime : Runtime) (enc : Value → Val)
    (k : ProductQuery) (l r : Nfa) (raw : RawResult) (cfg : Settings) (p b : Nat) (s : Store)
    (f : BinaryFrame l r ⟨.product k l r,raw,cfg,p,b⟩ s) :
    let q : Request := ⟨.product k l r,raw,cfg,p,b⟩
    let t := (binaryBoth q s l r).set 51 (.node "Some" [.nat r.states.length])
    advance (world img runtime enc) binaryCode[26] (binaryBoth q s l r) =
      (baseResult img runtime enc q).map (fun v => (27,t.set 0 v)) := by
  obtain ⟨query,leftRef,rightRef,outcome,configRef,parse,build,backend,left,right,config,arm⟩ := f
  let q : Request := ⟨.product k l r,raw,cfg,p,b⟩
  let t := (binaryBoth q s l r).set 51 (.node "Some" [.nat r.states.length])
  have cfgHeld : t 62 = BaseReport.configValue q.config := by simp [t,binaryBoth,binaryMid,q,config]
  have same := base_call_same img runtime enc q t cfgHeld
  have same' := same
  simp [t,q,binaryBoth,binaryMid,baseArgs,baseInput,BaseReport.argumentValues,sizes] at same'
  rw [show BaseReport.optionValue .nat (some r.states.length) = .node "Some" [.nat r.states.length] by rfl] at same'
  simp [advance,binaryCode,binaryBoth,binaryMid,world,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
    End.next,ss,so,query,outcome,configRef,parse,build,backend,sizes,baseInput,same',t,q]
  cases h : baseResult img runtime enc q <;> rfl

private theorem runStep (w : World) (g : List Code) (fuel pc : Nat) (s : Store) (c : Code)
    (found : g[pc]? = some c) (live : c.last ≠ .ret) :
    run w g (fuel+1) pc s = (advance w c s).bind (fun (next,t) => run w g fuel next t) := by
  simp [run,found,live,advance,Option.bind_assoc]

theorem binary_tail {img : Array String} (runtime : Runtime) (enc : Value → Val)
    (k : ProductQuery) (l r : Nfa) (raw : RawResult) (cfg : Settings) (p b fuel : Nat) (s : Store)
    (f : BinaryFrame l r ⟨.product k l r,raw,cfg,p,b⟩ s) :
    (run (world img runtime enc) binaryCode (fuel+4) 24 s).map (· 0) =
      baseResult img runtime enc ⟨.product k l r,raw,cfg,p,b⟩ := by
  let q : Request := ⟨.product k l r,raw,cfg,p,b⟩
  rw [run_advance (by rfl) (binary_begin runtime enc k l r raw cfg p b s f)]
  rw [run_advance (by rfl) (binary_right runtime enc k l r raw cfg p b s f)]
  rw [runStep (world img runtime enc) binaryCode (fuel+1) 26 (binaryBoth q s l r) binaryCode[26] (by rfl) (by decide)]
  rw [binary_end runtime enc k l r raw cfg p b s f]
  let t := (binaryBoth q s l r).set 51 (.node "Some" [.nat r.states.length])
  change (((baseResult img runtime enc q).map (fun v => (27,t.set 0 v))).bind
    (fun (next,u) => run (world img runtime enc) binaryCode (fuel+1) next u)).map (· 0) =
      baseResult img runtime enc q
  cases h : baseResult img runtime enc q
  · rfl
  · simp [run,binaryCode,h,assignAll]

end RegexRel.OneReader.RelationOutcome
