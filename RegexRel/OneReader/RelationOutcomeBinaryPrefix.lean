import RegexRel.OneReader.RelationOutcomeBinaryTail
import RegexRel.OneReader.RelationOutcomePrefix

namespace RegexRel.OneReader.RelationOutcome
open RelationOutcomeCapture MatchSizeBuilderCalls
open RustSearchMachine (Query ProductQuery)
open RustNfaArena (Nfa)
open MatchRelA4BaseReport (Runtime Value)
open MatchReport (RawResult Evidence)
open MatchJSON (Settings)
open MatchRelA4ReportLeaves (standardWitnessCalls witnessNew)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
@[local simp] private theorem ss (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem so (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

def binaryPath : ProductQuery → MatchReport.Code → List Nat
  | .overlap, .found => [6,7,8,9,10,14,15]
  | .inclusion, .found => [6,7,8,9,10,13,16]
  | .equivalence, .found => [6,7,8,9,10,12,17]
  | .overlap, .exhausted => [5,22]
  | .inclusion, .exhausted => [5,21]
  | .equivalence, .exhausted => [5,20]
  | _, .limit => [4]
  | _, .timeout => [3]
  | _, .unsupported => [2]

local macro "followStep" : tactic => `(tactic|
  (rewrite [follow_step]
   case found => rfl
   case moved =>
     simp [advance,binaryCode,world,tagNumber,queryValue,frame,BaseReport.outcomeValue,BaseReport.statusValue,
       MatchOutcome.graphValue,BaseReport.backendToken,readOptionalString,
       assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,ss,so,receiver,witness_exact, *] <;> rfl))

private theorem found_overlap {img : Array String} (wit : ReportHelpers.witnessBody.check img = true)
    (runtime : Runtime) (enc : Value → Val) (l r : Nfa) (word rel : Option String)
    (visited generated analysis extraction : Nat) (cfg : Settings) (p b : Nat) :
    let raw : RawResult := ⟨.found,word,rel,visited,generated,analysis,extraction⟩
    let q : Request := ⟨.product .overlap l r,raw,cfg,p,b⟩
    ∃ t, follow (world img runtime enc) binaryCode (0::binaryPath .overlap raw.code ++ [24]) (frame q BaseReport.scratch) = some t ∧
      BinaryFrame l r q t := by
  dsimp only
  simp only [binaryPath,List.cons_append,List.nil_append]
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 8 followStep
    rw [follow_last]
    try rfl
  · constructor <;>
      simp [frame,selected,baseInput,verdict,diagnostic,witness,witnessRelation,sizes,BaseReport.argumentValues,
        BaseReport.optionValue,BaseReport.verdictValue,BaseReport.outcomeValue,BaseReport.statusValue,
        BaseReport.backendToken,MatchOutcome.graphValue,queryValue,ss,so]

private theorem found_inclusion {img : Array String} (wit : ReportHelpers.witnessBody.check img = true)
    (runtime : Runtime) (enc : Value → Val) (l r : Nfa) (word rel : Option String)
    (visited generated analysis extraction : Nat) (cfg : Settings) (p b : Nat) :
    let raw : RawResult := ⟨.found,word,rel,visited,generated,analysis,extraction⟩
    let q : Request := ⟨.product .inclusion l r,raw,cfg,p,b⟩
    ∃ t, follow (world img runtime enc) binaryCode (0::binaryPath .inclusion raw.code ++ [24]) (frame q BaseReport.scratch) = some t ∧
      BinaryFrame l r q t := by
  dsimp only
  simp only [binaryPath,List.cons_append,List.nil_append]
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 8 followStep
    rw [follow_last]
    try rfl
  · constructor <;>
      simp [frame,selected,baseInput,verdict,diagnostic,witness,witnessRelation,sizes,BaseReport.argumentValues,
        BaseReport.optionValue,BaseReport.verdictValue,BaseReport.outcomeValue,BaseReport.statusValue,
        BaseReport.backendToken,MatchOutcome.graphValue,queryValue,ss,so]

private theorem found_equivalence {img : Array String} (wit : ReportHelpers.witnessBody.check img = true)
    (runtime : Runtime) (enc : Value → Val) (l r : Nfa) (word rel : Option String)
    (visited generated analysis extraction : Nat) (cfg : Settings) (p b : Nat) :
    let raw : RawResult := ⟨.found,word,rel,visited,generated,analysis,extraction⟩
    let q : Request := ⟨.product .equivalence l r,raw,cfg,p,b⟩
    ∃ t, follow (world img runtime enc) binaryCode (0::binaryPath .equivalence raw.code ++ [24]) (frame q BaseReport.scratch) = some t ∧
      BinaryFrame l r q t := by
  dsimp only
  simp only [binaryPath,List.cons_append,List.nil_append]
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 8 followStep
    rw [follow_last]
    try rfl
  · constructor <;>
      simp [frame,selected,baseInput,verdict,diagnostic,witness,witnessRelation,sizes,BaseReport.argumentValues,
        BaseReport.optionValue,BaseReport.verdictValue,BaseReport.outcomeValue,BaseReport.statusValue,
        BaseReport.backendToken,MatchOutcome.graphValue,queryValue,ss,so]

private theorem exhausted_overlap {img : Array String} (wit : ReportHelpers.witnessBody.check img = true)
    (runtime : Runtime) (enc : Value → Val) (l r : Nfa) (word rel : Option String)
    (visited generated analysis extraction : Nat) (cfg : Settings) (p b : Nat) :
    let raw : RawResult := ⟨.exhausted,word,rel,visited,generated,analysis,extraction⟩
    let q : Request := ⟨.product .overlap l r,raw,cfg,p,b⟩
    ∃ t, follow (world img runtime enc) binaryCode (0::binaryPath .overlap raw.code ++ [24]) (frame q BaseReport.scratch) = some t ∧
      BinaryFrame l r q t := by
  dsimp only
  simp only [binaryPath,List.cons_append,List.nil_append]
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 3 followStep
    rw [follow_last]
    try rfl
  · constructor <;>
      simp [frame,selected,baseInput,verdict,diagnostic,witness,witnessRelation,sizes,BaseReport.argumentValues,
        BaseReport.optionValue,BaseReport.verdictValue,BaseReport.outcomeValue,BaseReport.statusValue,
        BaseReport.backendToken,MatchOutcome.graphValue,queryValue,ss,so]

private theorem exhausted_inclusion {img : Array String} (wit : ReportHelpers.witnessBody.check img = true)
    (runtime : Runtime) (enc : Value → Val) (l r : Nfa) (word rel : Option String)
    (visited generated analysis extraction : Nat) (cfg : Settings) (p b : Nat) :
    let raw : RawResult := ⟨.exhausted,word,rel,visited,generated,analysis,extraction⟩
    let q : Request := ⟨.product .inclusion l r,raw,cfg,p,b⟩
    ∃ t, follow (world img runtime enc) binaryCode (0::binaryPath .inclusion raw.code ++ [24]) (frame q BaseReport.scratch) = some t ∧
      BinaryFrame l r q t := by
  dsimp only
  simp only [binaryPath,List.cons_append,List.nil_append]
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 3 followStep
    rw [follow_last]
    try rfl
  · constructor <;>
      simp [frame,selected,baseInput,verdict,diagnostic,witness,witnessRelation,sizes,BaseReport.argumentValues,
        BaseReport.optionValue,BaseReport.verdictValue,BaseReport.outcomeValue,BaseReport.statusValue,
        BaseReport.backendToken,MatchOutcome.graphValue,queryValue,ss,so]

private theorem exhausted_equivalence {img : Array String} (wit : ReportHelpers.witnessBody.check img = true)
    (runtime : Runtime) (enc : Value → Val) (l r : Nfa) (word rel : Option String)
    (visited generated analysis extraction : Nat) (cfg : Settings) (p b : Nat) :
    let raw : RawResult := ⟨.exhausted,word,rel,visited,generated,analysis,extraction⟩
    let q : Request := ⟨.product .equivalence l r,raw,cfg,p,b⟩
    ∃ t, follow (world img runtime enc) binaryCode (0::binaryPath .equivalence raw.code ++ [24]) (frame q BaseReport.scratch) = some t ∧
      BinaryFrame l r q t := by
  dsimp only
  simp only [binaryPath,List.cons_append,List.nil_append]
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 3 followStep
    rw [follow_last]
    try rfl
  · constructor <;>
      simp [frame,selected,baseInput,verdict,diagnostic,witness,witnessRelation,sizes,BaseReport.argumentValues,
        BaseReport.optionValue,BaseReport.verdictValue,BaseReport.outcomeValue,BaseReport.statusValue,
        BaseReport.backendToken,MatchOutcome.graphValue,queryValue,ss,so]

private theorem limit_any {img : Array String} (wit : ReportHelpers.witnessBody.check img = true)
    (runtime : Runtime) (enc : Value → Val) (k : ProductQuery) (l r : Nfa) (word rel : Option String)
    (visited generated analysis extraction : Nat) (cfg : Settings) (p b : Nat) :
    let raw : RawResult := ⟨.limit,word,rel,visited,generated,analysis,extraction⟩
    let q : Request := ⟨.product k l r,raw,cfg,p,b⟩
    ∃ t, follow (world img runtime enc) binaryCode (0::binaryPath k raw.code ++ [24]) (frame q BaseReport.scratch) = some t ∧
      BinaryFrame l r q t := by
  dsimp only
  simp only [binaryPath,List.cons_append,List.nil_append]
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 2 followStep
    rw [follow_last]
    try rfl
  · constructor <;>
      simp [frame,selected,baseInput,verdict,diagnostic,witness,witnessRelation,sizes,BaseReport.argumentValues,
        BaseReport.optionValue,BaseReport.verdictValue,BaseReport.outcomeValue,BaseReport.statusValue,
        BaseReport.backendToken,MatchOutcome.graphValue,queryValue,ss,so]

private theorem timeout_any {img : Array String} (wit : ReportHelpers.witnessBody.check img = true)
    (runtime : Runtime) (enc : Value → Val) (k : ProductQuery) (l r : Nfa) (word rel : Option String)
    (visited generated analysis extraction : Nat) (cfg : Settings) (p b : Nat) :
    let raw : RawResult := ⟨.timeout,word,rel,visited,generated,analysis,extraction⟩
    let q : Request := ⟨.product k l r,raw,cfg,p,b⟩
    ∃ t, follow (world img runtime enc) binaryCode (0::binaryPath k raw.code ++ [24]) (frame q BaseReport.scratch) = some t ∧
      BinaryFrame l r q t := by
  dsimp only
  simp only [binaryPath,List.cons_append,List.nil_append]
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 2 followStep
    rw [follow_last]
    try rfl
  · constructor <;>
      simp [frame,selected,baseInput,verdict,diagnostic,witness,witnessRelation,sizes,BaseReport.argumentValues,
        BaseReport.optionValue,BaseReport.verdictValue,BaseReport.outcomeValue,BaseReport.statusValue,
        BaseReport.backendToken,MatchOutcome.graphValue,queryValue,ss,so]

private theorem unsupported_any {img : Array String} (wit : ReportHelpers.witnessBody.check img = true)
    (runtime : Runtime) (enc : Value → Val) (k : ProductQuery) (l r : Nfa) (word rel : Option String)
    (visited generated analysis extraction : Nat) (cfg : Settings) (p b : Nat) :
    let raw : RawResult := ⟨.unsupported,word,rel,visited,generated,analysis,extraction⟩
    let q : Request := ⟨.product k l r,raw,cfg,p,b⟩
    ∃ t, follow (world img runtime enc) binaryCode (0::binaryPath k raw.code ++ [24]) (frame q BaseReport.scratch) = some t ∧
      BinaryFrame l r q t := by
  dsimp only
  simp only [binaryPath,List.cons_append,List.nil_append]
  refine ⟨?_,?_,?_⟩
  swap
  · iterate 2 followStep
    rw [follow_last]
    try rfl
  · constructor <;>
      simp [frame,selected,baseInput,verdict,diagnostic,witness,witnessRelation,sizes,BaseReport.argumentValues,
        BaseReport.optionValue,BaseReport.verdictValue,BaseReport.outcomeValue,BaseReport.statusValue,
        BaseReport.backendToken,MatchOutcome.graphValue,queryValue,ss,so]

theorem binary_prefix {img : Array String} (wit : ReportHelpers.witnessBody.check img = true)
    (runtime : Runtime) (enc : Value → Val) (k : ProductQuery) (l r : Nfa) (raw : RawResult)
    (cfg : Settings) (p b : Nat) :
    let q : Request := ⟨.product k l r,raw,cfg,p,b⟩
    ∃ t, follow (world img runtime enc) binaryCode (0::binaryPath k raw.code ++ [24]) (frame q BaseReport.scratch) = some t ∧
      BinaryFrame l r q t := by
  dsimp only
  rcases raw with ⟨status,word,rel,visited,generated,analysis,extraction⟩
  cases status
  case found =>
    cases k
    case overlap => exact found_overlap wit runtime enc l r word rel visited generated analysis extraction cfg p b
    case inclusion => exact found_inclusion wit runtime enc l r word rel visited generated analysis extraction cfg p b
    case equivalence => exact found_equivalence wit runtime enc l r word rel visited generated analysis extraction cfg p b
  case exhausted =>
    cases k
    case overlap => exact exhausted_overlap wit runtime enc l r word rel visited generated analysis extraction cfg p b
    case inclusion => exact exhausted_inclusion wit runtime enc l r word rel visited generated analysis extraction cfg p b
    case equivalence => exact exhausted_equivalence wit runtime enc l r word rel visited generated analysis extraction cfg p b
  case limit => exact limit_any wit runtime enc k l r word rel visited generated analysis extraction cfg p b
  case timeout => exact timeout_any wit runtime enc k l r word rel visited generated analysis extraction cfg p b
  case unsupported => exact unsupported_any wit runtime enc k l r word rel visited generated analysis extraction cfg p b

end RegexRel.OneReader.RelationOutcome
