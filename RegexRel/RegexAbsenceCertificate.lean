module

public import RegexRel.RustNfaMatch
public import RegexRel.RustCostedExecution

@[expose] public section

namespace RegexRel.RegexAbsenceCertificate

open RustSearchMachine (Query Key Profile Valid start step queryBad)
open RustSearchFound (witnessLanguage queryEvaluation)
open RustCostedResources (CheckerBudget certificateBytes checkerScratch)
open RustCostedExecution (budgeted_cover_complete checkCoverWithControlBudget coverControlLimit
  coverCost coverCost_bound)
open RustNfaArena (Resources)
open RegexScalarCodec (Input QueryInput)

def safeKey (query : Query) (key : Key query) : Bool := queryBad query key == some false

/-- The operation allowance covers the metered cover traversal. The size
guards, preflight calculation and final safety scan are outside that meter. -/
def checkRegion {query : Query} (profile : Profile query) (wordBytes : Nat)
    (keys : List (Key query)) (budget : CheckerBudget) : Bool :=
  decide (0 < wordBytes ∧ certificateBytes wordBytes keys ≤ budget.inputBytes ∧
    checkerScratch query ≤ budget.scratch) &&
    (checkCoverWithControlBudget profile keys budget.operations == some true) &&
    keys.all (safeKey query)

theorem check_region_iff {query : Query} (profile : Profile query) (wordBytes : Nat)
    (keys : List (Key query)) (budget : CheckerBudget) :
    checkRegion profile wordBytes keys budget = true ↔
      0 < wordBytes ∧
      certificateBytes wordBytes keys ≤ budget.inputBytes ∧
      coverControlLimit keys ≤ budget.operations ∧
      checkerScratch query ≤ budget.scratch ∧
      RustSearchRegion.CoverSpec profile keys ∧
      keys.all (safeKey query) = true := by
  rw [checkRegion, budgeted_cover_complete]
  by_cases room : coverControlLimit keys ≤ budget.operations
  · simp [room, RustSearchRegion.checkCover_iff, and_assoc]
  · simp [room]

theorem region_has_no_word {query : Query} (profile : Profile query) (keys : List (Key query))
    (closed : RustSearchRegion.CoverSpec profile keys) (safe : keys.all (safeKey query) = true) :
    witnessLanguage query profile = ∅ := by
  obtain ⟨root, rootInside, started⟩ := closed.initial
  have follows (word : List Scalar) (first last : Key query) (inside : first ∈ keys)
      (ran : RustSearchWitness.advance profile first word = some last) : last ∈ keys := by
    induction word generalizing first with
    | nil =>
      have same := Option.some.inj ran
      exact same ▸ inside
    | cons scalar tail ih =>
      obtain ⟨next, moved, more⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨member, listed, reached⟩ := closed.closed inside scalar
      have same := Option.some.inj (reached.symm.trans moved)
      exact ih next (same ▸ listed) more
  ext word
  constructor
  · intro witness
    obtain ⟨key, ran, valid, interpreted⟩ := RustSearchFound.execute_semantic query profile word
    have taken : RustSearchWitness.advance profile root word = some key := by
      simpa [RustSearchWitness.execute, started] using ran
    have keyInside := follows word root key rootInside taken
    have rejected : queryBad query key = some false := by
      simpa [safeKey] using (List.all_eq_true.mp safe) key keyInside
    have result := RustSearchMachine.queryBad_correct query profile key valid
    rw [rejected, interpreted] at result
    change RustSearchMachine.semanticBad query profile (queryEvaluation query profile word) = true at witness
    rw [witness] at result
    contradiction
  · intro impossible
    exact False.elim impossible

theorem check_region_sound {query : Query} (profile : Profile query) (wordBytes : Nat)
    (keys : List (Key query)) (budget : CheckerBudget) (passed : checkRegion profile wordBytes keys budget = true) :
    witnessLanguage query profile = ∅ ∧
      certificateBytes wordBytes keys ≤ budget.inputBytes ∧
      (coverCost profile keys).work ≤ budget.operations ∧
      checkerScratch query ≤ budget.scratch := by
  obtain ⟨_, bytes, room, storage, closed, safe⟩ :=
    (check_region_iff profile wordBytes keys budget).mp passed
  exact ⟨region_has_no_word profile keys closed safe, bytes,
    (coverCost_bound profile keys).trans room, storage⟩

def compileOperand (resources : Resources) (expr : RustAstAdapter.Expr) : Option RustNfaBackend.Compiled :=
  if RustPublicInput.checkDirectAst resources expr = true ∧ RustNfaCompile.BuildEnvelope resources [] expr then
    RustNfaBackend.compile resources expr
  else none

theorem compile_operand_exact (resources : Resources) (expr : RustAstAdapter.Expr)
    (compiled : RustNfaBackend.Compiled) (ran : compileOperand resources expr = some compiled) :
    (RustSearchMachine.eNfa compiled.nfa compiled.side).accepts = expr.denote := by
  unfold compileOperand at ran
  split at ran
  next prepared =>
    obtain ⟨built, actual, exactMeaning⟩ := RustNfaBackend.compile_admitted resources expr
      ((RustPublicInput.check_direct_ast_exact resources expr).mp prepared.1) prepared.2
    obtain rfl := Option.some.inj (actual.symm.trans ran)
    ext word
    exact exactMeaning word
  · contradiction

structure Prepared where
  query : Query
  profile : Profile query

def prepare (resources : Resources) : QueryInput → Option Prepared
  | .single operand => do
    let built ← compileOperand resources operand.ast
    pure ⟨.single built.nfa, built.side⟩
  | .paired kind first second => do
    let left ← compileOperand resources first.ast
    let right ← compileOperand resources second.ast
    pure ⟨.product kind left.nfa right.nfa, (left.side, right.side)⟩

def counterexampleLanguage : QueryInput → Set (List Scalar)
  | .single operand => operand.ast.denote
  | .paired kind left right => RustNfaBackend.relationLanguage kind left.ast.denote right.ast.denote

def absenceVerdict : QueryInput → Bool
  | .single _ => true
  | .paired .overlap _ _ => false
  | .paired .inclusion _ _ | .paired .equivalence _ _ => true

theorem prepare_exact (resources : Resources) (request : QueryInput) (compiled : Prepared)
    (ran : prepare resources request = some compiled) :
    witnessLanguage compiled.query compiled.profile = counterexampleLanguage request ∧
      (!RustNfaBackend.foundVerdict compiled.query) = absenceVerdict request := by
  cases request with
  | single operand =>
    unfold prepare at ran
    obtain ⟨built, actual, exact⟩ := Option.bind_eq_some_iff.mp ran
    obtain rfl := Option.some.inj exact.symm
    refine ⟨?_, rfl⟩
    have agrees := compile_operand_exact resources operand.ast built actual
    ext word
    exact (RustSearchFound.single_witness_language built.nfa built.side word).trans (by rw [agrees]; rfl)
  | paired kind first second =>
    unfold prepare at ran
    obtain ⟨left, actualLeft, remaining⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨right, actualRight, exact⟩ := Option.bind_eq_some_iff.mp remaining
    obtain rfl := Option.some.inj exact.symm
    have agreesLeft := compile_operand_exact resources first.ast left actualLeft
    have agreesRight := compile_operand_exact resources second.ast right actualRight
    refine ⟨?_, by cases kind <;> rfl⟩
    ext word
    have correspond := RustSearchFound.product_witness_language left.nfa right.nfa left.side right.side kind word
    rw [agreesLeft, agreesRight] at correspond
    cases kind with
    | overlap =>
      change _ ↔ word ∈ first.ast.denote ∧ word ∈ second.ast.denote
      exact correspond
    | inclusion =>
      change _ ↔ word ∈ first.ast.denote ∧ word ∉ second.ast.denote
      exact correspond
    | equivalence =>
      change _ ↔ (word ∈ first.ast.denote ∧ word ∉ second.ast.denote) ∨
        (word ∈ second.ast.denote ∧ word ∉ first.ast.denote)
      simpa [and_comm] using correspond

inductive EncodedKey where
  | single (ids : List Nat)
  | paired (left right : List Nat)
  deriving DecidableEq

def decodeKey : (query : Query) → EncodedKey → Option (Key query)
  | .single _, .single ids => some ids
  | .product .., .paired left right => some (left, right)
  | _, _ => none

structure Certificate where
  input : List UInt8
  verdict : Bool
  region : List EncodedKey

structure Budget where
  packetBytes : Nat
  coverKeys : Nat
  wordBytes : Nat
  checker : CheckerBudget

def verify (resources : Resources) (expected : List UInt8) (budget : Budget) (certificate : Certificate) :
    Option Input := do
  if certificate.input == expected && decide (expected.length ≤ budget.packetBytes ∧
    certificate.region.length ≤ budget.coverKeys) then
    let input ← RegexScalarCodec.decodeInput expected
    if resources.wordMax = input.wordMax then
      let backend ← prepare resources input.query
      let region ← certificate.region.mapM (decodeKey backend.query)
      if certificate.verdict == absenceVerdict input.query && checkRegion backend.profile budget.wordBytes region
          budget.checker then some input else none
    else none
  else none

def check (resources : Resources) (expected : List UInt8) (budget : Budget) (certificate : Certificate) : Bool :=
  (verify resources expected budget certificate).isSome

theorem verify_sound (resources : Resources) (expected : List UInt8) (budget : Budget) (certificate : Certificate)
    (input : Input) (accepted : verify resources expected budget certificate = some input) :
    certificate.input = expected ∧ RegexScalarCodec.decodeInput expected = some input ∧
      counterexampleLanguage input.query = ∅ ∧ certificate.verdict = absenceVerdict input.query := by
  unfold verify at accepted
  split at accepted
  next bindings =>
    have byteIdentity : certificate.input = expected := by
      have both : certificate.input = expected ∧ (expected.length ≤ budget.packetBytes ∧
        certificate.region.length ≤ budget.coverKeys) := by simpa using bindings
      exact both.1
    obtain ⟨read, decoded, checked⟩ := Option.bind_eq_some_iff.mp accepted
    split at checked
    · obtain ⟨backend, prepared, checked⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨region, decodedKeys, checked⟩ := Option.bind_eq_some_iff.mp checked
      split at checked
      next tested =>
        obtain rfl := (Option.some.inj checked).symm
        have both : certificate.verdict = absenceVerdict input.query ∧
            checkRegion backend.profile budget.wordBytes region budget.checker = true := by simpa using tested
        have agrees := (prepare_exact resources input.query backend prepared).1
        have empty := (check_region_sound backend.profile budget.wordBytes region budget.checker both.2).1
        exact ⟨byteIdentity, decoded, agrees.symm.trans empty, both.1⟩
      · contradiction
    · contradiction
  · contradiction

theorem check_sound (resources : Resources) (expected : List UInt8) (budget : Budget) (certificate : Certificate)
    (accepted : check resources expected budget certificate = true) :
    ∃ input, RegexScalarCodec.decodeInput expected = some input ∧ certificate.input = expected ∧
      counterexampleLanguage input.query = ∅ ∧ certificate.verdict = absenceVerdict input.query := by
  obtain ⟨input, checked⟩ := Option.isSome_iff_exists.mp accepted
  obtain ⟨identity, decoded, empty, exact⟩ := verify_sound resources expected budget certificate input checked
  exact ⟨input, decoded, identity, empty, exact⟩

theorem altered_input_rejected (resources : Resources) (expected : List UInt8) (budget : Budget)
    (certificate : Certificate) (altered : certificate.input ≠ expected) :
    check resources expected budget certificate = false := by
  apply Bool.eq_false_iff.mpr
  intro passed
  obtain ⟨_, _, identity, _, _⟩ := check_sound resources expected budget certificate passed
  exact altered identity

theorem swapped_inclusion_rejected (resources : Resources) (budget : Budget)
    (certificate : Certificate) (template : Input) (left right : RegexScalarCodec.Operand)
    (distinct : left ≠ right)
    (original : RegexScalarCodec.InputFits {template with query := .paired .inclusion left right})
    (swapped : RegexScalarCodec.InputFits {template with query := .paired .inclusion right left})
    (stored : certificate.input = RegexScalarCodec.encodeInput {template with query := .paired .inclusion left right}) :
    check resources (RegexScalarCodec.encodeInput {template with query := .paired .inclusion right left})
      budget certificate = false := by
  apply altered_input_rejected
  intro same
  rw [stored] at same
  have originalRead := RegexScalarCodec.decode_encode_input _ original
  have swappedRead := RegexScalarCodec.decode_encode_input _ swapped
  rw [same, swappedRead] at originalRead
  have equalQueries := congrArg RegexScalarCodec.Input.query (Option.some.inj originalRead)
  exact distinct (RegexScalarCodec.QueryInput.paired.inj equalQueries).2.1.symm

namespace Controls

open RustSearchExhausted.Controls (emptyCycle cycleSide)

def room : CheckerBudget := ⟨1000, 1000000, 10000⟩

theorem independent_region_controls :
    checkRegion (query := .single emptyCycle) cycleSide 1 [[], [0]] room = true ∧
    checkRegion (query := .single emptyCycle) cycleSide 1 [[]] room = false ∧
    checkRegion (query := .single emptyCycle) cycleSide 1 [[], [0], [1]] room = false ∧
    checkRegion (query := .single emptyCycle) cycleSide 1 [[], [0]] ⟨0, 0, 0⟩ = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Controls

end RegexRel.RegexAbsenceCertificate
