module

public import RegexRel.RegexTextContract

@[expose] public section

namespace RegexRel.RegexReportProtocol

open RegexScalarCodec (Wire WitnessOrder readValue)
open RustSearchFound (RelationTag)
open RegexConfig (Orientation)

inductive Query where
  | empty | includes | equivalent | overlap | matches
  deriving DecidableEq

inductive Status where
  | definitive | timeout | stateLimit | unsupported | syntax | invalidConfig | internal
  deriving DecidableEq

inductive Verdict where
  | yes | no | unknown | unsupported
  deriving DecidableEq

def verdictName : Verdict → String
  | .yes => "YES"
  | .no => "NO"
  | .unknown => "UNKNOWN"
  | .unsupported => "UNSUPPORTED"

inductive FailOn where
  | never | no | unknown | nonYes
  deriving DecidableEq

def policyFails : FailOn → Verdict → Bool
  | .never, _ => false
  | .no, verdict => verdict == .no
  | .unknown, verdict => verdict == .unknown || verdict == .unsupported
  | .nonYes, verdict => verdict != .yes

def queryIndex : Query → Nat
  | .empty => 0
  | .includes => 1
  | .equivalent => 2
  | .overlap => 3
  | .matches => 4

def queryTable : List Query := [.empty, .includes, .equivalent, .overlap, .matches]

def statusIndex : Status → Nat
  | .definitive => 0
  | .timeout => 1
  | .stateLimit => 2
  | .unsupported => 3
  | .syntax => 4
  | .invalidConfig => 5
  | .internal => 6

def statusTable : List Status := [.definitive, .timeout, .stateLimit, .unsupported, .syntax, .invalidConfig, .internal]

def orientationIndex : Orientation → Nat
  | .forward => 0
  | .reversed => 1
  | .auto => 2

def orientationTable : List Orientation := [.forward, .reversed, .auto]

def tagIndex : RelationTag → Nat
  | .accepted => 0
  | .overlap => 1
  | .leftOnly => 2
  | .rightOnly => 3

def tagTable : List RelationTag := [.accepted, .overlap, .leftOnly, .rightOnly]

def tagName : RelationTag → String
  | .accepted => "in_language"
  | .overlap => "in_both"
  | .leftOnly => "left_only"
  | .rightOnly => "right_only"

@[simp] theorem decode_query (value : Query) : queryTable[queryIndex value]? = some value := by cases value <;> rfl
@[simp] theorem decode_status (value : Status) : statusTable[statusIndex value]? = some value := by cases value <;> rfl
@[simp] theorem decode_orientation (value : Orientation) :
    orientationTable[orientationIndex value]? = some value := by cases value <;> rfl
@[simp] theorem decode_tag (value : RelationTag) : tagTable[tagIndex value]? = some value := by cases value <;> rfl

structure Witness where
  word : List Scalar
  relation : RelationTag
  codepoints : Nat
  deriving DecidableEq

structure Timings where
  parsingMs : Nat
  buildMs : Nat
  backendMs : Nat
  extractionMs : Nat
  validationMs : Nat
  renderingMs : Nat
  totalMs : Nat
  deriving DecidableEq

def Timings.sum (t : Timings) : Nat :=
  t.parsingMs + t.buildMs + t.backendMs + t.extractionMs + t.validationMs + t.renderingMs

def Timings.refresh (t : Timings) : Timings := {t with totalMs := t.sum}

theorem total_tracks_phases (t : Timings) : t.refresh.totalMs = t.refresh.sum := rfl

structure Report where
  query : Query
  orientation : Orientation
  status : Status
  predicate : Option Bool
  witness : Option Witness
  order : WitnessOrder
  visited : Nat
  transitions : Nat
  timings : Timings
  deriving DecidableEq

def Report.verdict (report : Report) : Option Verdict :=
  match report.status with
  | .definitive => report.predicate.map fun answer => if answer then .yes else .no
  | .timeout | .stateLimit => some .unknown
  | .unsupported => some .unsupported
  | .syntax | .invalidConfig | .internal => none

def exitCode (cfg : RegexConfig.Config) (policy : FailOn) (report : Report) : Nat :=
  match report.status with
  | .syntax | .invalidConfig => 2
  | .internal => 3
  | _ =>
    match report.verdict with
    | none => 3
    | some verdict => if policyFails policy verdict then cfg.ciExitCode.toNat else 0

def needsWitness : Query → Bool → Bool
  | .empty, answer | .includes, answer | .equivalent, answer => !answer
  | .overlap, answer | .matches, answer => answer

def tagFits : Query → RelationTag → Bool
  | .empty, .accepted | .matches, .accepted | .overlap, .overlap => true
  | .includes, .leftOnly | .equivalent, .leftOnly | .equivalent, .rightOnly => true
  | _, _ => false

abbrev Capability := Query → Orientation → Bool

def orderFits (support : Capability) (report : Report) : Bool :=
  match report.order with
  | .anyValid => true
  | .scalarShortlex => report.witness.isSome && support report.query report.orientation

def verdictFits (report : Report) : Bool :=
  match report.status, report.predicate, report.witness with
  | .definitive, some answer, none => !needsWitness report.query answer
  | .definitive, some answer, some witness =>
    needsWitness report.query answer && tagFits report.query witness.relation &&
      decide (witness.codepoints = witness.word.length)
  | .definitive, none, _ => false
  | _, none, none => true
  | _, _, _ => false

def shapeAccepted (maximum : Nat) (support : Capability) (report : Report) : Bool :=
  verdictFits report && orderFits support report &&
    decide (report.visited ≤ maximum ∧ report.transitions ≤ maximum ∧
      report.timings.totalMs = report.timings.sum ∧ report.timings.totalMs ≤ 2 ^ 128 - 1)

def encodeWitness : Option Witness → Wire
  | none => .nil
  | some witness => .pair (.value (tagIndex witness.relation))
    (.pair (.value witness.codepoints) (RegexScalarCodec.encodeList RegexScalarCodec.encodeScalar witness.word))

def readWitness : Wire → Option (Option Witness)
  | .nil => some none
  | .pair (.value tag) (.pair (.value count) payload) => do
    let relation ← tagTable[tag]?
    let word ← RegexScalarCodec.readList RegexScalarCodec.readScalar payload
    pure (some ⟨word, relation, count⟩)
  | _ => none

theorem read_witness_roundtrip (witness : Option Witness) : readWitness (encodeWitness witness) = some witness := by
  cases witness with
  | none => rfl
  | some witness =>
    have word := RegexScalarCodec.read_list_roundtrip RegexScalarCodec.encodeScalar RegexScalarCodec.readScalar
      witness.word (fun scalar _ => RegexScalarCodec.read_scalar_roundtrip scalar)
    simp [readWitness, encodeWitness, word]

def encodePredicate (answer : Option Bool) : Wire := RegexScalarCodec.encodeOptNat (answer.map Bool.toNat)

def readPredicate (wire : Wire) : Option (Option Bool) := do
  match ← RegexScalarCodec.readOptNat wire with
  | none => some none
  | some number => (RegexScalarCodec.readFlag number).map some

@[simp] theorem read_predicate_roundtrip (answer : Option Bool) :
    readPredicate (encodePredicate answer) = some answer := by
  cases answer with
  | none => rfl
  | some bit => cases bit <;> rfl

def encodeTimings (t : Timings) : Wire := RegexScalarCodec.encodeList Wire.value [
  t.parsingMs, t.buildMs, t.backendMs, t.extractionMs, t.validationMs, t.renderingMs, t.totalMs]

def readTimings (wire : Wire) : Option Timings := do
  match ← RegexScalarCodec.readList readValue wire with
  | [parsed, built, backend, extracted, checked, rendered, total] => some ⟨parsed, built, backend, extracted, checked, rendered, total⟩
  | _ => none

@[simp] theorem read_timings_roundtrip (t : Timings) : readTimings (encodeTimings t) = some t := by
  unfold readTimings encodeTimings
  rw [RegexScalarCodec.read_list_roundtrip Wire.value readValue _ (fun _ _ => rfl)]
  rfl

def encodeReportWire (report : Report) : Wire := .pair (.value 1) (RegexScalarCodec.encodeList id [
  .value (queryIndex report.query), .value (orientationIndex report.orientation), .value (statusIndex report.status),
  encodePredicate report.predicate, encodeWitness report.witness, RegexScalarCodec.encodeOrder report.order,
  .value report.visited, .value report.transitions, encodeTimings report.timings])

def readReportWire : Wire → Option Report
  | .pair (.value 1) fields => do
    match ← RegexScalarCodec.readList some fields with
    | [.value q, .value o, .value s, answer, witness, order, .value visited, .value transitions, timings] => do
      pure ⟨← queryTable[q]?, ← orientationTable[o]?, ← statusTable[s]?, ← readPredicate answer,
        ← readWitness witness, ← RegexScalarCodec.readOrder order, visited, transitions, ← readTimings timings⟩
    | _ => none
  | _ => none

theorem read_report_wire_roundtrip (report : Report) : readReportWire (encodeReportWire report) = some report := by
  unfold encodeReportWire
  simp only [readReportWire]
  rw [RegexScalarCodec.read_list_roundtrip id some _ (fun _ _ => rfl)]
  simp [read_witness_roundtrip]

def encodeReport (report : Report) : List UInt8 := (encodeReportWire report).encode

def decodeReport (maximum : Nat) (support : Capability) (bytes : List UInt8) : Option Report := do
  let wire ← RegexScalarCodec.readWire bytes
  let report ← readReportWire wire
  if encodeReportWire report == wire && shapeAccepted maximum support report then some report else none

theorem decode_report_exact (maximum : Nat) (support : Capability) (bytes : List UInt8) (report : Report) :
    decodeReport maximum support bytes = some report ↔ encodeReport report = bytes ∧ shapeAccepted maximum support report = true := by
  constructor
  · intro read
    obtain ⟨wire, framed, remaining⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨actual, _, tested⟩ := Option.bind_eq_some_iff.mp remaining
    split at tested
    next correct =>
      obtain rfl := (Option.some.inj tested).symm
      have both : encodeReportWire report = wire ∧ shapeAccepted maximum support report = true := by simpa using correct
      exact ⟨congrArg Wire.encode both.1 |>.trans ((RegexScalarCodec.read_wire_exact wire bytes).mp framed), both.2⟩
    · contradiction
  · rintro ⟨rfl, admitted⟩
    simp [decodeReport, encodeReport, (RegexScalarCodec.read_wire_exact _ _).mpr rfl, read_report_wire_roundtrip, admitted]

/-- A report's shape and canonical byte identity are checked before its
query-specific semantic evidence is consulted. -/
def verifyReport (maximum : Nat) (support : Capability) (checkEvidence : Report → Bool)
    (bytes : List UInt8) : Option Report := do
  let report ← decodeReport maximum support bytes
  if checkEvidence report then some report else none

theorem encode_preserves_meaning (maximum : Nat) (support : Capability) (checkEvidence : Report → Bool)
    (meaning : Report → Prop) (evidenceSound : ∀ report, checkEvidence report = true → meaning report) :
    (∀ report, shapeAccepted maximum support report = true → checkEvidence report = true →
      verifyReport maximum support checkEvidence (encodeReport report) = some report ∧ meaning report) ∧
    (∀ bytes report, verifyReport maximum support checkEvidence bytes = some report →
      encodeReport report = bytes ∧ shapeAccepted maximum support report = true ∧ meaning report) := by
  constructor
  · intro report shaped proved
    have decoded := (decode_report_exact maximum support (encodeReport report) report).mpr ⟨rfl, shaped⟩
    exact ⟨by simp [verifyReport, decoded, proved], evidenceSound report proved⟩
  · intro bytes report checked
    obtain ⟨read, decoded, verified⟩ := Option.bind_eq_some_iff.mp checked
    split at verified
    next proves =>
      obtain rfl := (Option.some.inj verified).symm
      obtain ⟨identity, shaped⟩ := (decode_report_exact maximum support bytes report).mp decoded
      exact ⟨identity, shaped, evidenceSound report proves⟩
    · contradiction

theorem rejected_report_fields (report : Report) (shape : verdictFits report = true)
    (refused : report.status ≠ .definitive) : report.predicate = none ∧ report.witness = none := by
  cases status : report.status <;> cases claim : report.predicate <;> cases found : report.witness <;>
    simp [status, claim, found, verdictFits] at *

theorem verified_least_order (maximum : Nat) (support : Capability) (bytes : List UInt8) (report : Report)
    (decoded : decodeReport maximum support bytes = some report) (order : report.order = .scalarShortlex) :
    report.witness.isSome = true ∧ support report.query report.orientation = true := by
  have shape := ((decode_report_exact maximum support bytes report).mp decoded).2
  simp [shapeAccepted, orderFits, order] at shape
  exact shape.1.2

theorem malformed_outcomes_stay_inconclusive (maximum : Nat) (support : Capability) (bytes : List UInt8)
    (semanticCheck : Report → Bool) (report : Report)
    (accepted : verifyReport maximum support semanticCheck bytes = some report)
    (noDecision : report.status ≠ .definitive) :
    report.predicate = none ∧ report.witness = none := by
  obtain ⟨actual, decoded, checked⟩ := Option.bind_eq_some_iff.mp accepted
  split at checked
  · obtain rfl := (Option.some.inj checked).symm
    have shape := ((decode_report_exact maximum support bytes report).mp decoded).2
    exact rejected_report_fields report ((by simpa [shapeAccepted] using shape :
      (verdictFits report = true ∧ _) ∧ _).1.1) noDecision
  · contradiction

def searchQuery : RegexScalarCodec.QueryInput → Query
  | .single _ => .empty
  | .paired .inclusion _ _ => .includes
  | .paired .equivalence _ _ => .equivalent
  | .paired .overlap _ _ => .overlap

def searchHolds (request : RegexScalarCodec.QueryInput) : Prop :=
  if searchQuery request = .overlap then RegexAbsenceCertificate.counterexampleLanguage request ≠ ∅
  else RegexAbsenceCertificate.counterexampleLanguage request = ∅

theorem empty_polarity (request : RegexScalarCodec.QueryInput)
    (reason : RegexAbsenceCertificate.counterexampleLanguage request = ∅) :
    RegexAbsenceCertificate.absenceVerdict request = true ↔ searchHolds request := by
  cases request with
  | single operand => simp [searchHolds, searchQuery, RegexAbsenceCertificate.absenceVerdict, reason]
  | paired query left right =>
    cases query <;> simp [searchHolds, searchQuery, RegexAbsenceCertificate.absenceVerdict, reason]

theorem witness_polarity (request : RegexScalarCodec.QueryInput) (word : List Scalar)
    (reason : word ∈ RegexAbsenceCertificate.counterexampleLanguage request) :
    (!RegexAbsenceCertificate.absenceVerdict request) = true ↔ searchHolds request := by
  have nonempty : RegexAbsenceCertificate.counterexampleLanguage request ≠ ∅ := by
    intro none
    rw [none] at reason
    exact reason
  cases request with
  | single operand => simp [searchHolds, searchQuery, RegexAbsenceCertificate.absenceVerdict, nonempty]
  | paired query left right =>
    cases query <;> simp [searchHolds, searchQuery, RegexAbsenceCertificate.absenceVerdict, nonempty]

theorem checked_absence_polarity (resources : RustNfaArena.Resources) (expected : List UInt8)
    (budget : RegexAbsenceCertificate.Budget) (certificate : RegexAbsenceCertificate.Certificate)
    (input : RegexScalarCodec.Input) (accepted : RegexAbsenceCertificate.verify resources expected budget certificate = some input) :
    certificate.verdict = true ↔ searchHolds input.query := by
  obtain ⟨_, _, empty, answer⟩ := RegexAbsenceCertificate.verify_sound resources expected budget certificate input accepted
  rw [answer]
  exact empty_polarity input.query empty

theorem checked_witness_polarity (resources : RustNfaArena.Resources) (expected : List UInt8)
    (budget : RegexWitnessCertificate.Budget) (certificate : RegexWitnessCertificate.Certificate)
    (checked : RegexWitnessCertificate.CheckedSearch)
    (accepted : RegexWitnessCertificate.verifySearch resources expected budget certificate = some checked) :
    certificate.verdict = some true ↔ searchHolds checked.input.query := by
  obtain ⟨_, _, _, answer, _, _, _, found⟩ :=
    RegexWitnessCertificate.verify_search_sound resources expected budget certificate checked accepted
  rw [answer, Option.some.injEq]
  exact witness_polarity checked.input.query checked.word found

theorem checked_exact_match_polarity (resources : RustNfaArena.Resources) (expected supplied : List UInt8)
    (budget : RegexWitnessCertificate.Budget) (certificate : RegexWitnessCertificate.MatchCertificate)
    (checked : RegexWitnessCertificate.CheckedMatch)
    (accepted : RegexWitnessCertificate.verifyMatch resources expected supplied budget certificate = some checked) :
    certificate.reported.verdict = some true ↔ checked.word ∈ checked.operand.ast.denote := by
  obtain ⟨_, _, _, _, _, _, answer, _, _, found⟩ :=
    RegexWitnessCertificate.verify_exact_match_sound resources expected supplied budget certificate checked accepted
  rw [answer, Option.some.injEq]
  exact found

namespace Controls

def noTimers : Timings := ⟨0, 0, 0, 0, 0, 0, 0⟩

def report (status : Status) (claim : Option Bool) : Report :=
  ⟨.empty, .forward, status, claim, none, .anyValid, 0, 0, noTimers⟩

theorem malformed_report_controls :
    shapeAccepted 255 (fun _ _ => true) (report .timeout (some true)) = false ∧
    shapeAccepted 255 (fun _ _ => true) (report .definitive (some false)) = false ∧
    shapeAccepted 255 (fun _ _ => true) (report .definitive (some true)) = true := by
  decide +kernel

theorem process_exit_controls :
    exitCode RegexConfig.defaults .never (report .syntax none) = 2 ∧
    exitCode RegexConfig.defaults .nonYes (report .invalidConfig none) = 2 ∧
    exitCode RegexConfig.defaults .never (report .internal none) = 3 ∧
    exitCode RegexConfig.defaults .unknown (report .stateLimit none) = 10 ∧
    exitCode RegexConfig.defaults .unknown (report .unsupported none) = 10 ∧
    exitCode RegexConfig.defaults .never (report .timeout none) = 0 := by
  decide +kernel

end Controls

end RegexRel.RegexReportProtocol
