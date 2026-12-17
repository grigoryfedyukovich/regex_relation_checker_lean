module

public import RegexRel.RegexAbsenceCertificate

@[expose] public section

namespace RegexRel.RegexWitnessCertificate

open RegexScalarCodec (Wire Input QueryInput)
open RegexAbsenceCertificate (compileOperand prepare)
open RustSearchFound (RelationTag)
open RustNfaBackend (Status)
open RustNfaArena (Resources)

def encodeWord (word : List Scalar) : List UInt8 :=
  (RegexScalarCodec.encodeList RegexScalarCodec.encodeScalar word).encode

def readWord (bytes : List UInt8) : Option (List Scalar) := do
  let wire ← RegexScalarCodec.readWire bytes
  let word ← RegexScalarCodec.readList RegexScalarCodec.readScalar wire
  if encodeWord word == bytes then some word else none

theorem read_word_roundtrip (word : List Scalar) : readWord (encodeWord word) = some word := by
  unfold readWord
  have wire := (RegexScalarCodec.read_wire_exact _ _).mpr (rfl : encodeWord word = encodeWord word)
  have decoded := RegexScalarCodec.read_list_roundtrip RegexScalarCodec.encodeScalar RegexScalarCodec.readScalar
    word (fun letter _ => RegexScalarCodec.read_scalar_roundtrip letter)
  simp [wire, decoded]

theorem read_word_exact (bytes : List UInt8) (word : List Scalar) (accepted : readWord bytes = some word) :
    encodeWord word = bytes := by
  unfold readWord at accepted
  obtain ⟨wire, _, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨actual, _, matched⟩ := Option.bind_eq_some_iff.mp remaining
  split at matched
  next same =>
    obtain rfl := (Option.some.inj matched).symm
    exact beq_iff_eq.mp same
  · contradiction

structure Certificate where
  input : List UInt8
  status : Status
  verdict : Option Bool
  witness : Option (List UInt8)
  relation : Option RelationTag

structure Budget where
  inputBytes : Nat
  witnessBytes : Nat
  scalars : Nat

structure CheckedSearch where
  input : Input
  word : List Scalar
  relation : RelationTag

/-- A definitive found report must bind a word, the original request, and
the exact direction returned by the independent membership replay. -/
def verifySearch (resources : Resources) (expected : List UInt8)
    (budget : Budget) (report : Certificate) : Option CheckedSearch := do
  if report.input = expected ∧ report.status = .decided ∧ expected.length ≤ budget.inputBytes then
    let input ← RegexScalarCodec.decodeInput expected
    if resources.wordMax = input.wordMax then
      let backend ← prepare resources input.query
      let bytes ← report.witness
      if bytes.length ≤ budget.witnessBytes then
        let word ← readWord bytes
        if word.length ≤ budget.scalars then
          let relation ← RustNfaBackend.replayTag backend.query backend.profile word
          if report.verdict = some (RustNfaBackend.foundVerdict backend.query) ∧ report.relation = some relation then
            some ⟨input, word, relation⟩
          else none
        else none
      else none
    else none
  else none

theorem replayed_tag_is_witness {query : RustSearchMachine.Query} (profile : RustSearchMachine.Profile query)
    (word : List Scalar) (tag : RelationTag)
    (replayed : RustNfaBackend.replayTag query profile word = some tag) :
    word ∈ RustSearchFound.witnessLanguage query profile := by
  rw [RustNfaBackend.tag_replay_exact] at replayed
  have observed := RustSearchFound.tag_exact query profile (RustSearchFound.queryEvaluation query profile word)
  rw [replayed] at observed
  exact observed.symm

def TagMeaning (request : QueryInput) (word : List Scalar) (tag : RelationTag) : Prop :=
  match request, tag with
  | .single operand, .accepted => word ∈ operand.ast.denote
  | .paired .overlap first second, .overlap => word ∈ first.ast.denote ∧ word ∈ second.ast.denote
  | .paired .inclusion first second, .leftOnly |
    .paired .equivalence first second, .leftOnly => word ∈ first.ast.denote ∧ word ∉ second.ast.denote
  | .paired .equivalence first second, .rightOnly => word ∉ first.ast.denote ∧ word ∈ second.ast.denote
  | _, _ => False

theorem prepared_tag_meaning (resources : Resources) (request : QueryInput) (backend : RegexAbsenceCertificate.Prepared)
    (bound : prepare resources request = some backend) (word : List Scalar) (tag : RelationTag)
    (checked : RustNfaBackend.replayTag backend.query backend.profile word = some tag) :
    TagMeaning request word tag := by
  cases request with
  | single operand =>
    unfold prepare at bound
    obtain ⟨built, backed, exact⟩ := Option.bind_eq_some_iff.mp bound
    obtain rfl := Option.some.inj exact.symm
    have member := replayed_tag_is_witness (query := .single built.nfa) built.side word tag checked
    have exactLanguage := RegexAbsenceCertificate.compile_operand_exact resources operand.ast built backed
    have represented := (RustSearchFound.single_witness_language built.nfa built.side word).mp member
    rw [exactLanguage] at represented
    rw [RustNfaBackend.tag_replay_exact] at checked
    simp only [RustSearchFound.acceptanceTag] at checked
    split at checked
    · obtain rfl := Option.some.inj checked
      exact represented
    · contradiction
  | paired kind left right =>
    unfold prepare at bound
    obtain ⟨first, builtLeft, remaining⟩ := Option.bind_eq_some_iff.mp bound
    obtain ⟨second, builtRight, exact⟩ := Option.bind_eq_some_iff.mp remaining
    obtain rfl := Option.some.inj exact.symm
    let a := RustSearchMachine.semanticAccept first.nfa first.side ((RustSearchMachine.eNfa first.nfa first.side).eval word)
    let b := RustSearchMachine.semanticAccept second.nfa second.side ((RustSearchMachine.eNfa second.nfa second.side).eval word)
    have leftWord : a = true ↔ word ∈ left.ast.denote := by
      rw [← RegexAbsenceCertificate.compile_operand_exact resources left.ast first builtLeft]
      exact RustSearchFound.single_witness_language first.nfa first.side word
    have rightWord : b = true ↔ word ∈ right.ast.denote := by
      rw [← RegexAbsenceCertificate.compile_operand_exact resources right.ast second builtRight]
      exact RustSearchFound.single_witness_language second.nfa second.side word
    rw [RustNfaBackend.tag_replay_exact, RustSearchFound.product_evaluation] at checked
    simp only [RustSearchFound.acceptanceTag] at checked
    rw [show RustSearchMachine.semanticAccept first.nfa first.side
      ((RustSearchMachine.eNfa first.nfa first.side).eval word) = a from rfl,
      show RustSearchMachine.semanticAccept second.nfa second.side
        ((RustSearchMachine.eNfa second.nfa second.side).eval word) = b from rfl] at checked
    cases ha : a <;> cases hb : b <;> cases kind <;> simp [ha, hb] at checked
    all_goals subst tag; simp_all [TagMeaning]

theorem verify_search_sound (resources : Resources) (expected : List UInt8) (budget : Budget)
    (report : Certificate) (checked : CheckedSearch)
    (accepted : verifySearch resources expected budget report = some checked) :
    RegexScalarCodec.decodeInput expected = some checked.input ∧ report.input = expected ∧
    report.status = .decided ∧ report.verdict = some (!RegexAbsenceCertificate.absenceVerdict checked.input.query) ∧
    report.witness = some (encodeWord checked.word) ∧ report.relation = some checked.relation ∧
    TagMeaning checked.input.query checked.word checked.relation ∧
    checked.word ∈ RegexAbsenceCertificate.counterexampleLanguage checked.input.query := by
  unfold verifySearch at accepted
  split at accepted
  next inputMatch =>
    obtain ⟨input, decoded, remaining⟩ := Option.bind_eq_some_iff.mp accepted
    split at remaining
    · obtain ⟨backend, compiled, remaining⟩ := Option.bind_eq_some_iff.mp remaining
      obtain ⟨bytes, supplied, remaining⟩ := Option.bind_eq_some_iff.mp remaining
      split at remaining
      · obtain ⟨word, unboxed, remaining⟩ := Option.bind_eq_some_iff.mp remaining
        split at remaining
        · obtain ⟨tag, reproduced, remaining⟩ := Option.bind_eq_some_iff.mp remaining
          split at remaining
          next fields =>
            obtain rfl := (Option.some.inj remaining).symm
            obtain ⟨meaning, polarity⟩ := RegexAbsenceCertificate.prepare_exact resources input.query backend compiled
            have verdict : RustNfaBackend.foundVerdict backend.query =
                !RegexAbsenceCertificate.absenceVerdict input.query := by
              rw [← polarity, Bool.not_not]
            exact ⟨decoded, inputMatch.1, inputMatch.2.1, verdict ▸ fields.1,
              (read_word_exact bytes word unboxed ▸ supplied), fields.2,
              prepared_tag_meaning resources input.query backend compiled word tag reproduced,
              meaning ▸ replayed_tag_is_witness backend.profile word tag reproduced⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem check_report_sound (resources : Resources) (expected : List UInt8) (budget : Budget)
    (report : Certificate) (accepted : (verifySearch resources expected budget report).isSome = true) :
    ∃ input word tag, RegexScalarCodec.decodeInput expected = some input ∧ report.input = expected ∧
      report.status = .decided ∧ report.verdict = some (!RegexAbsenceCertificate.absenceVerdict input.query) ∧
      report.witness = some (encodeWord word) ∧ report.relation = some tag ∧
      TagMeaning input.query word tag ∧ word ∈ RegexAbsenceCertificate.counterexampleLanguage input.query := by
  obtain ⟨checked, exactly⟩ := Option.isSome_iff_exists.mp accepted
  exact ⟨checked.input, checked.word, checked.relation, verify_search_sound resources expected budget report checked exactly⟩

structure MatchCertificate where
  reported : Certificate
  suppliedWord : List UInt8

structure CheckedMatch where
  input : Input
  operand : RegexScalarCodec.Operand
  word : List Scalar
  accepted : Bool

def matchWitness (answer : Bool) (word : List UInt8) : Option (List UInt8) :=
  if answer then some word else none

def matchTag (answer : Bool) : Option RelationTag :=
  if answer then some .accepted else none

def verifyMatch (resources : Resources) (expected supplied : List UInt8)
    (budget : Budget) (certificate : MatchCertificate) : Option CheckedMatch := do
  let report := certificate.reported
  if report.input = expected ∧ certificate.suppliedWord = supplied ∧ report.status = .decided ∧
      expected.length ≤ budget.inputBytes ∧ supplied.length ≤ budget.witnessBytes then
    let input ← RegexScalarCodec.decodeInput expected
    if resources.wordMax = input.wordMax then
      match input.query with
      | .paired .. => none
      | .single operand => do
        let compiled ← compileOperand resources operand.ast
        let word ← readWord supplied
        if word.length ≤ budget.scalars then
          let answer ← RustNfaStep.«matches» compiled.nfa compiled.side.capacity word
          if report.verdict = some answer ∧ report.witness = matchWitness answer supplied ∧
            report.relation = matchTag answer then
            some ⟨input, operand, word, answer⟩
          else none
        else none
    else none
  else none

theorem verify_exact_match_sound (resources : Resources) (expected supplied : List UInt8)
    (budget : Budget) (certificate : MatchCertificate) (checked : CheckedMatch)
    (verified : verifyMatch resources expected supplied budget certificate = some checked) :
    RegexScalarCodec.decodeInput expected = some checked.input ∧ checked.input.query = .single checked.operand ∧
    certificate.reported.input = expected ∧ certificate.suppliedWord = supplied ∧ encodeWord checked.word = supplied ∧
    certificate.reported.status = .decided ∧ certificate.reported.verdict = some checked.accepted ∧
    certificate.reported.witness = matchWitness checked.accepted supplied ∧
    certificate.reported.relation = matchTag checked.accepted ∧
    (checked.accepted = true ↔ checked.word ∈ checked.operand.ast.denote) := by
  unfold verifyMatch at verified
  dsimp only at verified
  split at verified
  next identity =>
    obtain ⟨input, decoded, later⟩ := Option.bind_eq_some_iff.mp verified
    split at later
    · split at later
      · contradiction
      next operand sameQuery =>
        obtain ⟨built, compiled, remainder⟩ := Option.bind_eq_some_iff.mp later
        obtain ⟨word, suppliedRead, remainder⟩ := Option.bind_eq_some_iff.mp remainder
        split at remainder
        · obtain ⟨answer, checkedWord, remainder⟩ := Option.bind_eq_some_iff.mp remainder
          split at remainder
          next fields =>
            obtain rfl := (Option.some.inj remainder).symm
            obtain ⟨actual, checkedAgain, accepted⟩ := RustNfaStep.matches_correct built.side.wellFormed
              built.side.capacity built.side.reserved word
            have sameAnswer := Option.some.inj (checkedWord.symm.trans checkedAgain)
            have meaning := RegexAbsenceCertificate.compile_operand_exact resources operand.ast built compiled
            rw [← sameAnswer] at accepted
            change (answer = true ↔ word ∈ (RustSearchMachine.eNfa built.nfa built.side).accepts) at accepted
            rw [meaning] at accepted
            exact ⟨decoded, sameQuery, identity.1, identity.2.1, read_word_exact supplied word suppliedRead,
              identity.2.2.1, fields.1, fields.2.1, fields.2.2, accepted⟩
          · contradiction
        · contradiction
    · contradiction
  · contradiction

theorem negative_match_rejects_supplied_word (resources : Resources) (expected supplied : List UInt8)
    (budget : Budget) (certificate : MatchCertificate) (checked : CheckedMatch)
    (verified : verifyMatch resources expected supplied budget certificate = some checked)
    (rejected : checked.accepted = false) :
    encodeWord checked.word = supplied ∧ checked.word ∉ checked.operand.ast.denote ∧
      certificate.reported.witness = none ∧ certificate.reported.relation = none := by
  obtain ⟨_, _, _, _, source, _, _, wordField, relationField, actual⟩ :=
    verify_exact_match_sound resources expected supplied budget certificate checked verified
  simp [rejected, matchWitness, matchTag] at wordField relationField
  exact ⟨source, fun belongs => by simpa [rejected] using actual.mpr belongs, wordField, relationField⟩

theorem missing_search_witness_rejected (resources : Resources) (expected : List UInt8)
    (budget : Budget) (certificate : Certificate) (missing : certificate.witness = none) :
    verifySearch resources expected budget certificate = none := by
  cases read : verifySearch resources expected budget certificate with
  | none => rfl
  | some checked =>
    have fields := verify_search_sound resources expected budget certificate checked read
    rw [missing] at fields
    exact False.elim (by simp at fields)

theorem inconclusive_search_rejected (resources : Resources) (expected : List UInt8)
    (budget : Budget) (certificate : Certificate) (inconclusive : certificate.status ≠ .decided) :
    verifySearch resources expected budget certificate = none := by
  cases read : verifySearch resources expected budget certificate with
  | none => rfl
  | some checked =>
    have decided := (verify_search_sound resources expected budget certificate checked read).2.2.1
    exact False.elim (inconclusive decided)

namespace Controls

open RustSearchExhausted.Controls (emptyCycle cycleSide)

def one : RustNfaArena.Nfa := ⟨[⟨[], [⟨RustNfaStep.Controls.label, 0⟩]⟩], 0, 0⟩

def limits : Resources := ⟨2, 2, 255⟩

def oneSide : RustSearchMachine.Side one :=
  ⟨limits, 2, (RustNfaArena.checkNfa_iff limits one).mp (by decide +kernel), by decide +kernel⟩

theorem empty_and_unicode_witness :
    readWord (encodeWord []) = some [] ∧
    readWord (encodeWord [RustDebugChar.ofChar '🙂']) = some [RustDebugChar.ofChar '🙂'] ∧
    RustNfaBackend.replayTag (.single one) oneSide [] = some .accepted :=
  ⟨read_word_roundtrip _, read_word_roundtrip _, by decide +kernel⟩

theorem binary_witness_controls :
    RustNfaBackend.replayTag (.product .equivalence one emptyCycle) (oneSide, cycleSide) [] = some .leftOnly ∧
    RustNfaBackend.replayTag (.product .equivalence emptyCycle one) (cycleSide, oneSide) [] = some .rightOnly ∧
    RustNfaBackend.replayTag (.product .inclusion emptyCycle one) (cycleSide, oneSide) [] = none ∧
    RustNfaBackend.replayTag (.product .overlap one one) (oneSide, oneSide) [] = some .overlap := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Controls

end RegexRel.RegexWitnessCertificate
