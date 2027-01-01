import RegexRel.OneReader.RelationOutcomeTail

/-! Arm selection reaches the checked report tail by the actual status and
query switches, including the witness clone, fallback and constructor. -/
namespace RegexRel.OneReader.RelationOutcome
open RelationOutcomeCapture MatchSizeBuilderCalls
open RustSearchMachine (Query ProductQuery)
open RustNfaArena (Nfa)
open MatchRelA4BaseReport (Runtime Value)
open MatchReport (RawResult Evidence)
open MatchJSON (Settings)
open MatchRelA4ReportLeaves (standardWitnessCalls witnessNew)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
@[local simp] private theorem ss (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem so (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

theorem witness_exact {img : Array String} (ok : ReportHelpers.witnessBody.check img = true)
    (value relation : String) :
    ReportHelpers.witnessBody.invoke img (ReportHelpers.witnessWorld standardWitnessCalls)
      (ReportHelpers.witnessInput BaseReport.scratch value relation) =
        some (ReportHelpers.encodeWitness (witnessNew value relation)) := by
  rw [ReportHelpers.witness_exact ok,MatchRelA4ReportLeaves.witness_new_exact]
  rfl

def emptyPath : MatchReport.Code → List Nat
  | .found => [6,7,8,9]
  | .exhausted => [5]
  | .limit => [4]
  | .timeout => [3]
  | .unsupported => [2]

private theorem readOptional_eq (s : Store) (i : Nat) (path : List Nat) (value : Option String)
    (held : sub (s i) path = some (BaseReport.optionValue .str value)) :
    readOptionalString s (.ref i path) = some (BaseReport.optionValue .str value) := by
  simp [readOptionalString,receiver,held]

local macro "followStep" : tactic => `(tactic|
  (rewrite [follow_step]
   case found => rfl
   case moved =>
     simp [advance,emptyCode,binaryCode,world,tagNumber,queryValue,frame,BaseReport.outcomeValue,BaseReport.statusValue,
       MatchOutcome.graphValue,BaseReport.backendToken,readOptionalString,
       assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,ss,so,receiver,witness_exact, *] <;> rfl))

theorem empty_prefix {img : Array String} (wit : ReportHelpers.witnessBody.check img = true)
    (r : Runtime) (enc : Value → Val) (g : Nfa) (raw : RawResult) (cfg : Settings) (p b : Nat) :
    let q : Request := ⟨.single g,raw,cfg,p,b⟩
    ∃ t, follow (world img r enc) emptyCode (0::emptyPath raw.code ++ [10]) (frame q BaseReport.scratch) = some t ∧
      EmptyFrame g q t := by
  dsimp only
  rcases raw with ⟨status,word,rel,visited,generated,analysis,extraction⟩
  cases status
  case found =>
    simp only [emptyPath,List.cons_append,List.nil_append]
    refine ⟨?_,?_,?_⟩
    swap
    · iterate 5 followStep
      rw [follow_last]
      try rfl
    · constructor <;>
        simp [frame,selected,baseInput,verdict,diagnostic,witness,witnessRelation,sizes,BaseReport.argumentValues,
          BaseReport.optionValue,BaseReport.verdictValue,BaseReport.outcomeValue,BaseReport.statusValue,BaseReport.backendToken,MatchOutcome.graphValue,ss,so]
  all_goals
    simp only [emptyPath,List.cons_append,List.nil_append]
    refine ⟨?_,?_,?_⟩
    swap
    · iterate 2 followStep
      rw [follow_last]
      try rfl
    · constructor <;>
        simp [frame,selected,baseInput,verdict,diagnostic,witness,witnessRelation,sizes,BaseReport.argumentValues,
          BaseReport.optionValue,BaseReport.verdictValue,BaseReport.outcomeValue,BaseReport.statusValue,BaseReport.backendToken,MatchOutcome.graphValue,ss,so]

end RegexRel.OneReader.RelationOutcome
