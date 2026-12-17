module

public import RegexRel.RustSearchResources
public import RegexRel.RustNfaCompile

@[expose] public section

namespace RegexRel.RustNfaBackend

open RustAstAdapter RustNfaArena RustSearchMachine RustSearchWitness
open RustSearchFound (RelationTag acceptanceTag witnessLanguage queryEvaluation)
open RustNfaCompile (SourceAdmissible BuildEnvelope fromExpr)
open RustSearchDriver (Report)

structure Compiled where
  nfa : Nfa
  side : Side nfa

def compile (resources : Resources) (source : Expr) : Option Compiled := do
  let nfa ← fromExpr resources source
  if checked : checkNfa resources nfa = true then
    let valid := (checkNfa_iff resources nfa).mp checked
    some ⟨nfa, ⟨resources, resources.stateSlots, valid, valid.stateSlots⟩⟩
  else none

theorem compile_admitted (resources : Resources) (source : Expr)
    (sourceOK : SourceAdmissible resources.wordMax source)
    (space : BuildEnvelope resources [] source) :
    ∃ compiled, compile resources source = some compiled ∧
      ∀ word, word ∈ (eNfa compiled.nfa compiled.side).accepts ↔ word ∈ source.denote := by
  obtain ⟨nfa, built, valid, _, _, described⟩ := RustNfaCompile.from_expr_contract resources source sourceOK space
  have check := (checkNfa_iff resources nfa).mpr valid
  refine ⟨⟨nfa, ⟨resources, resources.stateSlots, valid, valid.stateSlots⟩⟩, by simp [compile, built, check], ?_⟩
  intro word
  exact ((interpret nfa valid).accepts_iff_mathlib word).symm.trans (described word)

def binaryTag (kind : ProductQuery) (a b : Bool) : Option RelationTag :=
  match kind with
  | .overlap => if a && b then some .overlap else none
  | .inclusion => if a && !b then some .leftOnly else none
  | .equivalence => if a != b then some (if a then .leftOnly else .rightOnly) else none

def replayTag : (query : Query) → Profile query → List Scalar → Option RelationTag
  | .single nfa, profile, word => do
    let accepted ← RustNfaStep.«matches» nfa profile.capacity word
    if accepted then some .accepted else none
  | .product kind left right, (a, b), word => do
    let leftAccepts ← RustNfaStep.«matches» left a.capacity word
    let rightAccepts ← RustNfaStep.«matches» right b.capacity word
    binaryTag kind leftAccepts rightAccepts

private theorem actual_membership (nfa : Nfa) (side : Side nfa) (word : List Scalar) :
    RustNfaStep.«matches» nfa side.capacity word =
      some (semanticAccept nfa side ((eNfa nfa side).eval word)) := by
  obtain ⟨answer, observed, correct⟩ := RustNfaStep.matches_correct side.wellFormed side.capacity side.reserved word
  have interpretation := RustSearchFound.single_witness_language nfa side word
  have agrees : answer = semanticAccept nfa side ((eNfa nfa side).eval word) := by
    apply Bool.eq_iff_iff.mpr
    exact correct.trans interpretation.symm
  exact agrees ▸ observed

theorem tag_replay_exact (query : Query) (profile : Profile query) (word : List Scalar) :
    replayTag query profile word = acceptanceTag query profile (queryEvaluation query profile word) := by
  cases query with
  | single nfa =>
    rw [replayTag, actual_membership]
    rfl
  | product kind left right =>
    obtain ⟨a, b⟩ := profile
    rw [replayTag, actual_membership left a, actual_membership right b,
      RustSearchFound.product_evaluation left right a b kind word]
    cases kind <;> rfl

inductive Status where
  | decided | timeout | stateLimit
  deriving DecidableEq, Repr

structure BackendReport where
  status : Status
  verdict : Option Bool
  witness : Option String
  relation : Option RelationTag
  nodes : Nat
  transitions : Nat

def foundVerdict : Query → Bool
  | .single _ => false
  | .product .overlap _ _ => true
  | .product .inclusion _ _ | .product .equivalence _ _ => false

def project {query : Query} (profile : Profile query) (report : Report query) : BackendReport :=
  let nodes := report.after.store.nodes.length
  let transitions := report.after.generated
  match report.reason with
  | .found word =>
    ⟨.decided, some (foundVerdict query), some (encode word), replayTag query profile word, nodes, transitions⟩
  | .exhausted => ⟨.decided, some (!foundVerdict query), none, none, nodes, transitions⟩
  | .timeoutHead _ | .timeoutExpansion .. => ⟨.timeout, none, none, none, nodes, transitions⟩
  | .stateLimit .. => ⟨.stateLimit, none, none, none, nodes, transitions⟩

def validate {query : Query} (profile : Profile query) (report : BackendReport) : Option BackendReport :=
  match report.witness with
  | none => some report
  | some text => do
    let newTag ← replayTag query profile (decode text)
    some {report with relation := some newTag}

theorem missing_witness_validation {query : Query} (profile : Profile query) (report : BackendReport)
    (missing : report.witness = none) : validate profile report = some report := by
  simp [validate, missing]

theorem invalid_present_witness {query : Query} (profile : Profile query) (report : BackendReport) (text : String)
    (stored : report.witness = some text) (invalid : decode text ∉ witnessLanguage query profile) :
    validate profile report = none := by
  simp only [validate, stored]
  rw [tag_replay_exact]
  have flag := RustSearchFound.tag_exact query profile (queryEvaluation query profile (decode text))
  cases tagged : acceptanceTag query profile (queryEvaluation query profile (decode text)) with
  | none => rfl
  | some relation =>
    rw [tagged] at flag
    exact (invalid flag.symm).elim

theorem validate_witness_accepts_generated {query : Query} (profile : Profile query)
    (report : Report query) (word : List Scalar) (found : report.reason = .found word)
    (valid : word ∈ witnessLanguage query profile) :
    (project profile report).witness = some (encode word) ∧ validate profile (project profile report) = some (project profile report) := by
  have roundtrip := (encode_decode_witness word).1
  have produces : (replayTag query profile word).isSome = true := by
    rw [tag_replay_exact, RustSearchFound.tag_exact]
    exact valid
  have evidence : ∃ tag, replayTag query profile word = some tag := Option.isSome_iff_exists.mp produces
  obtain ⟨tag, replayed⟩ := evidence
  simp [project, found, validate, roundtrip, replayed]

def analyzeExpr (resources : Resources) (source : Expr) (cap deadline : Nat)
    (clock : RustSearchExpand.ObservationSupply) : Option BackendReport := do
  let compiled ← compile resources source
  let result ← RustSearchDriver.run (query := .single compiled.nfa) compiled.side cap deadline clock
  pure (project compiled.side result)

def analyzePair (kind : ProductQuery) (resources : Resources) (left right : Expr) (cap deadline : Nat)
    (clock : RustSearchExpand.ObservationSupply) : Option BackendReport := do
  let first ← compile resources left
  let second ← compile resources right
  let result ← RustSearchDriver.run (query := .product kind first.nfa second.nfa) (first.side, second.side) cap deadline clock
  pure (project (first.side, second.side) result)


def SoundReport (language : Set (List Scalar)) (onWitness : Bool) (receipt : BackendReport) : Prop :=
  match receipt.status with
  | .decided =>
      (∃ text, receipt.verdict = some onWitness ∧ receipt.witness = some text ∧
        decode text ∈ language ∧ (∀ other ∈ language, RustSearchOrder.Shortlex (decode text) other) ∧
        receipt.relation.isSome = true) ∨
      (receipt.verdict = some (!onWitness) ∧ receipt.witness = none ∧ language = ∅)
  | .timeout | .stateLimit => receipt.verdict = none ∧ receipt.witness = none

theorem backend_report_sound {query : Query} (profile : Profile query) (cap deadline wordLimit : Nat)
    (clock : RustSearchExpand.ObservationSupply) (positive : 0 < cap)
    (fits : cap * RustSearchResources.fanout query ≤ wordLimit)
    (result : Report query) (ran : RustSearchDriver.run profile cap deadline clock = some result)
    (language : Set (List Scalar)) (described : witnessLanguage query profile = language) :
    SoundReport language (foundVerdict query) (project profile result) := by
  have bounds := RustSearchResources.outgoing_bound query
  cases reason : result.reason with
  | found word =>
    obtain ⟨valid, minimum, tag, roundtrip, _⟩ :=
      RustSearchFound.run_found_minimum profile cap deadline (RustSearchResources.fanout query) wordLimit
        clock positive fits bounds result word ran reason
    have replay : (replayTag query profile word).isSome = true := by
      rw [tag_replay_exact]
      exact tag
    rw [← described]
    unfold project
    rw [reason]
    exact Or.inl ⟨encode word, rfl, rfl, roundtrip.symm ▸ valid,
      fun other accepted => roundtrip.symm ▸ minimum other accepted, replay⟩
  | exhausted =>
    have absent := RustSearchExhausted.run_exhausted_no_witness profile cap deadline
      (RustSearchResources.fanout query) wordLimit clock positive fits bounds result ran reason
    rw [← described]
    unfold project
    rw [reason]
    exact Or.inr ⟨rfl, rfl, absent⟩
  | timeoutHead _ => simp [project, reason, SoundReport]
  | timeoutExpansion _ _ => simp [project, reason, SoundReport]
  | stateLimit _ _ => simp [project, reason, SoundReport]

theorem found_report_minimum {query : Query} (profile : Profile query) (cap deadline wordLimit : Nat)
    (clock : RustSearchExpand.ObservationSupply) (positive : 0 < cap)
    (fits : cap * RustSearchResources.fanout query ≤ wordLimit)
    (result : Report query) (word : List Scalar)
    (ran : RustSearchDriver.run profile cap deadline clock = some result)
    (found : result.reason = .found word) :
    (project profile result).witness = some (encode word) ∧
      validate profile (project profile result) = some (project profile result) ∧
      ∀ other ∈ witnessLanguage query profile, RustSearchOrder.Shortlex word other := by
  obtain ⟨valid, minimum, _, _, _⟩ :=
    RustSearchFound.run_found_minimum profile cap deadline (RustSearchResources.fanout query) wordLimit
      clock positive fits (RustSearchResources.outgoing_bound query) result word ran found
  obtain ⟨present, accepted⟩ := validate_witness_accepts_generated profile result word found valid
  exact ⟨present, accepted, minimum⟩

theorem analyzeExpr_admitted (resources : Resources) (source : Expr) (cap deadline : Nat)
    (clock : RustSearchExpand.ObservationSupply) (positive : 0 < cap)
    (sourceOK : SourceAdmissible resources.wordMax source) (space : BuildEnvelope resources [] source) :
    ∃ report, analyzeExpr resources source cap deadline clock = some report ∧ SoundReport source.denote false report := by
  obtain ⟨built, compiled, equivalent⟩ := compile_admitted resources source sourceOK space
  let query := Query.single built.nfa
  let fan := RustSearchResources.fanout query
  obtain ⟨result, ran, _⟩ := RustSearchDriver.run_admitted (query := query) built.side cap deadline fan (cap * fan)
    clock positive (Nat.le_refl _) (RustSearchResources.outgoing_bound query)
  have meaning : witnessLanguage query built.side = source.denote := by
    ext word
    exact (RustSearchFound.single_witness_language built.nfa built.side word).trans (equivalent word)
  refine ⟨project built.side result, ?_, ?_⟩
  · unfold analyzeExpr
    rw [compiled]
    change (RustSearchDriver.run (query := .single built.nfa) built.side cap deadline clock).bind
      (fun report => some (project built.side report)) = some (project built.side result)
    change RustSearchDriver.run (query := .single built.nfa) built.side cap deadline clock = some result at ran
    simp only [ran, Option.bind_some]
  · exact backend_report_sound (query := .single built.nfa) built.side cap deadline (cap * fan)
      clock positive (Nat.le_refl _) result ran _ meaning

def relationLanguage (kind : ProductQuery) (left right : Set (List Scalar)) : Set (List Scalar) :=
  match kind with
  | .overlap => left ∩ right
  | .inclusion => left \ right
  | .equivalence => (left \ right) ∪ (right \ left)

theorem analyzePair_admitted (kind : ProductQuery) (resources : Resources) (left right : Expr)
    (cap deadline : Nat) (clock : RustSearchExpand.ObservationSupply) (positive : 0 < cap)
    (leftOK : SourceAdmissible resources.wordMax left) (leftFits : BuildEnvelope resources [] left)
    (rightOK : SourceAdmissible resources.wordMax right) (rightFits : BuildEnvelope resources [] right) :
    ∃ report, analyzePair kind resources left right cap deadline clock = some report ∧
      SoundReport (relationLanguage kind left.denote right.denote)
        (match kind with | .overlap => true | _ => false) report := by
  obtain ⟨a, leftBuilt, leftExact⟩ := compile_admitted resources left leftOK leftFits
  obtain ⟨b, rightBuilt, rightExact⟩ := compile_admitted resources right rightOK rightFits
  let query := Query.product kind a.nfa b.nfa
  let profile : Profile query := (a.side, b.side)
  let fan := RustSearchResources.fanout query
  obtain ⟨result, ran, _⟩ := RustSearchDriver.run_admitted (query := query) profile cap deadline fan (cap * fan)
    clock positive (Nat.le_refl _) (RustSearchResources.outgoing_bound query)
  have meaning : witnessLanguage query profile = relationLanguage kind left.denote right.denote := by
    ext word
    have contract := RustSearchFound.product_witness_language a.nfa b.nfa a.side b.side kind word
    cases kind with
    | overlap =>
      change _ ↔ word ∈ left.denote ∧ word ∈ right.denote
      simpa [query, profile, leftExact, rightExact] using contract
    | inclusion =>
      change _ ↔ word ∈ left.denote ∧ word ∉ right.denote
      simpa [query, profile, leftExact, rightExact] using contract
    | equivalence =>
      change _ ↔ (word ∈ left.denote ∧ word ∉ right.denote) ∨ (word ∈ right.denote ∧ word ∉ left.denote)
      simpa [query, profile, leftExact, rightExact, and_comm] using contract
  have receipt := backend_report_sound profile cap deadline (cap * fan) clock positive (Nat.le_refl _) result ran _ meaning
  refine ⟨project profile result, ?_, ?_⟩
  · simp [analyzePair, leftBuilt, rightBuilt, query, profile, ran]
  · cases kind <;> exact receipt

namespace Controls

def span := RustNfaCompile.Controls.span
def scalar := RustSearchWitness.Controls.supplementary
def one : Expr := .literal scalar span
def empty : Expr := .alt [] span
def resources : Resources := ⟨16, 24, 100⟩

theorem overlap_has_positive_tagged_witness :
    (analyzePair .overlap resources one one 8 5 (fun _ => 0)).map
      (fun receipt => (receipt.verdict, receipt.witness.map decode, receipt.relation)) =
    some (some true, some [scalar], some .overlap) := by decide +kernel

theorem inclusion_counterexample_is_negative :
    (analyzePair .inclusion resources one empty 8 5 (fun _ => 0)).map
      (fun receipt => (receipt.verdict, receipt.relation)) =
    some (some false, some .leftOnly) := by decide +kernel

theorem right_only_is_recomputed :
    (do
      let a ← compile resources empty
      let b ← compile resources one
      let receipt : BackendReport := ⟨.decided, some false, some (encode [scalar]), some .leftOnly, 0, 0⟩
      let refreshed ← validate (query := .product .equivalence a.nfa b.nfa) (a.side, b.side) receipt
      pure refreshed.relation) = some (some .rightOnly) := by decide +kernel

theorem single_empty_exhaustion_is_positive :
    (analyzeExpr resources empty 8 5 (fun _ => 0)).map
      (fun receipt => (receipt.verdict, receipt.witness)) = some (some true, none) := by decide +kernel

theorem timeout_has_no_verdict :
    (analyzeExpr resources one 8 5 (fun _ => 5)).map
      (fun receipt => (receipt.status, receipt.verdict)) = some (.timeout, none) := by decide +kernel

end Controls

end RegexRel.RustNfaBackend
