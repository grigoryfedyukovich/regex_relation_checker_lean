import RegexRel.OneReader.MatchGraphWorkerEdge

/-! Independent decoders for the actual return packet at caller slot51,
the raw builder graph at slot37, and the original native configuration.
These do not use a backend-result callback or a supplied graph. -/
namespace RegexRel.OneReader.MatchOutcomePacket
open MatchReport (RawResult)
open RustNfaArena (Nfa NfaWF)
open TimedWorker MatchSizeBuilderCalls
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)

def readCode : Val → Option MatchReport.Code
  | .node "Found" [] => some .found
  | .node "Exhausted" [] => some .exhausted
  | .node "StateLimit" [] => some .limit
  | .node "Timeout" [] => some .timeout
  | .node "Unsupported" [] => some .unsupported
  | _ => none

def readStringOption : Val → Option (Option String)
  | .node "None" [] => some none
  | .node "Some" [.str s] => some (some s)
  | _ => none

def readResult : Val → Option RawResult
  | .node "BackendResult" [status,witness,relation,.nat visited,.nat generated,.nat analysis,.nat extraction] => do
    return ⟨← readCode status, ← readStringOption witness, ← readStringOption relation, visited, generated,
      analysis, extraction⟩
  | _ => none

@[simp] theorem readCode_exact (c : MatchReport.Code) :
    readCode (BaseReport.statusValue c) = some c := by cases c <;> rfl

@[simp] theorem readStringOption_exact (o : Option String) :
    readStringOption (BaseReport.optionValue .str o) = some o := by cases o <;> rfl

@[simp] theorem readResult_exact (r : RawResult) :
    readResult (BaseReport.outcomeValue r) = some r := by simp [BaseReport.outcomeValue,readResult]

theorem readResult_faithful {v : Val} {r : RawResult} (ok : readResult v = some r) :
    v = BaseReport.outcomeValue r := by
  unfold readResult at ok
  split at ok
  · simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨c,hc,w,hw,t,ht,rfl⟩ := ok
    unfold readCode at hc
    unfold readStringOption at hw ht
    split at hc <;> split at hw <;> split at ht <;>
      simp_all only [Option.some.injEq,reduceCtorEq] <;> subst_vars <;> rfl
  · contradiction

def readGraph (raw : Val) : Option Nfa := do
  let graph ← decodeBuilderGraph raw
  checkedBuilderGraph (graphReserve graph) graph.states.length raw

theorem readGraph_exact (g : Nfa) (wf : NfaWF (graphReserve g) g) :
    readGraph (BuilderEntry.encodeNfa g) = some g := by
  simp [readGraph,decodeBuilderGraph_exact,checkedBuilderGraph_exact _ _ _ wf (Nat.le_refl _)]

/-- Both result decoders retain precisely the fields walked in the caller;
neither normalizes away malformed tags or missing fields. -/
theorem readGraph_faithful {raw : Val} {g : Nfa} (ok : readGraph raw = some g) :
    raw = BuilderEntry.encodeNfa g ∧ NfaWF (graphReserve g) g := by
  unfold readGraph at ok
  obtain ⟨decoded,read,valid⟩ := Option.bind_eq_some_iff.mp ok
  have dec := checkedBuilderGraph_sound _ _ _ _ valid
  have same := Option.some.inj (read.symm.trans dec.2.2.2)
  subst decoded
  exact ⟨dec.1,dec.2.1⟩

end RegexRel.OneReader.MatchOutcomePacket
