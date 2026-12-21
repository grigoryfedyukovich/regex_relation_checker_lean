module

public import RegexRel.SourceRelation.Checked.ReconstructionRoute
public import RegexRel.SourceMatch.Trust.ScalarRoute

/-! The pinned witness collector consumes the iterator produced by the
checked reverse and predecessor walk. Compute its UTF-8 bytes explicitly,
check the byte budget before each whole scalar, and give the verified byte
buffer to the existing validation path. The external Rust allocator,
native vector movement, and construction of an owning String retain their
normal-return contracts. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.WitnessBytes

open RustSearchWitness (encode)
open RustSearchMachine (Query Profile)
open RustSearchStorage (Store)
open RustSearchDriver (Report DriverTrace)
open RustSearchExpand (ObservationSupply)
open RustNfaBackend (BackendReport)
open RegexAbsenceCertificate (Prepared)

def follow (value : Nat) : UInt8 :=
  UInt8.ofNat (128 + value % 64)

/-- Materialize exactly the significant UTF-8 bytes of a Rust scalar. The
scalar subtype already excludes the surrogate range and values above Unicode. -/
def emit (scalar : Scalar) : ByteArray :=
  let value := scalar.val
  if value < 128 then
    [UInt8.ofNat value].toByteArray
  else if value < 2048 then
    [UInt8.ofNat (192 + value / 64), follow value].toByteArray
  else if value < 65536 then
    [UInt8.ofNat (224 + value / 4096), follow (value / 64), follow value].toByteArray
  else
    [UInt8.ofNat (240 + value / 262144), follow (value / 4096),
      follow (value / 64), follow value].toByteArray

theorem emit_exact (scalar : Scalar) :
    emit scalar = (String.utf8EncodeChar (RustDebugChar.toChar scalar)).toByteArray := by
  rcases scalar with ⟨n, valid⟩
  have code : (RustDebugChar.toChar ⟨n, valid⟩).val.toNat = n := rfl
  have top : n < 1114112 := by unfold IsScalar at valid; omega
  unfold emit
  change (if n < 128 then _ else _) = _
  rw [String.utf8EncodeChar, code]
  by_cases small : n < 128
  · simp [small, show n ≤ 127 by omega]
  by_cases medium : n < 2048
  · have leading : n / 64 % 32 = n / 64 := Nat.mod_eq_of_lt (by omega)
    simp [small, medium, show ¬ n ≤ 127 by omega, show n ≤ 2047 by omega,
      leading, follow, Nat.add_comm]
  by_cases basic : n < 65536
  · have leading : n / 4096 % 16 = n / 4096 := Nat.mod_eq_of_lt (by omega)
    simp [small, medium, basic, show ¬ n ≤ 127 by omega, show ¬ n ≤ 2047 by omega,
      show n ≤ 65535 by omega, leading, follow, Nat.add_comm]
  · have leading : n / 262144 % 8 = n / 262144 := Nat.mod_eq_of_lt (by omega)
    simp [small, medium, basic, show ¬ n ≤ 127 by omega, show ¬ n ≤ 2047 by omega,
      show ¬ n ≤ 65535 by omega, leading, follow, Nat.add_comm]

/-- The limit includes the initial buffer. A refusing scalar commits no
part of its encoding. The result option is separate from a present empty
witness at the Found arm. -/
def append (limit : Nat) : ByteArray → List Scalar → Option ByteArray
  | acc, [] => if acc.size ≤ limit then some acc else none
  | acc, scalar :: rest =>
    let octets := emit scalar
    if acc.size ≤ limit ∧ octets.size ≤ limit - acc.size then
      append limit (acc ++ octets) rest
    else none

private theorem encoded_cons (x : Scalar) (rest : List Scalar) :
    (encode (x :: rest)).toUTF8 = emit x ++ (encode rest).toUTF8 := by
  change (String.ofList (RustDebugChar.toChar x :: rest.map RustDebugChar.toChar)).toByteArray =
    emit x ++ (String.ofList (rest.map RustDebugChar.toChar)).toByteArray
  rw [String.toByteArray_ofList, String.toByteArray_ofList, List.utf8Encode_cons,
    List.utf8Encode_singleton, emit_exact]

theorem append_exact (limit : Nat) (acc : ByteArray) (word : List Scalar) :
    append limit acc word =
      if acc.size + (encode word).toUTF8.size ≤ limit then
        some (acc ++ (encode word).toUTF8)
      else none := by
  induction word generalizing acc with
  | nil => simp [append, RustSearchWitness.encode]
  | cons x rest ih =>
    rw [append, encoded_cons, ByteArray.size_append]
    dsimp only
    split
    · rw [ih, ByteArray.size_append, ByteArray.append_assoc, Nat.add_assoc]
    · rename_i failed
      rw [ite_eq_right (by omega)]

def collect (limit : Nat) (word : List Scalar) : Option ByteArray :=
  append limit ByteArray.empty word

theorem collect_exact (limit : Nat) (word : List Scalar) :
    collect limit word =
      if (encode word).utf8ByteSize ≤ limit then some (encode word).toUTF8 else none := by
  simp [collect, append_exact]

private theorem from_to_utf8 (text : String) :
    String.fromUTF8? text.toByteArray = some text := by
  have valid : text.toByteArray.IsValidUTF8 := text.isValidUTF8
  rw [String.fromUTF8?, dite_eq_left valid]
  exact congrArg some (String.toByteArray_inj.mp rfl)


def materialize (limit : Nat) (word : List Scalar) : Option String := do
  let bytes ← collect limit word
  String.fromUTF8? bytes

theorem materialize_exact (limit : Nat) (word : List Scalar) :
    materialize limit word = WitnessReplay.materialize limit word := by
  rw [materialize, collect_exact]
  simp only [WitnessReplay.materialize, WitnessReplay.append_checked_exact,
    String.utf8ByteSize_empty, Nat.zero_add, String.empty_append]
  split <;> simp [from_to_utf8]

open ReconstructionRoute (FoundArm Program gather foundHead)
open _root_.RegexRel.SourceMatch.Trust

/-- Consume the letter order supplied by the actual decoded predecessor
walk. Read the output option from the selected Found arm after collection. -/
def emitFound (arm : FoundArm) (walk : Reconstruct.Program) (owner headReg limit : Nat)
    {q : Query} (store : Store q) (head : Nat) : Option (Option ByteArray) := do
  guard (arm.borrowFrom == owner && arm.derefFrom == arm.borrow &&
    arm.sliceArg == arm.slice && arm.headArg == headReg)
  let word ← gather walk store store.nodes.length head []
  let bytes ← collect limit word
  match arm.wrap with
  | .someAt target source =>
    guard (source == arm.text && target == arm.witnessArg)
    return some bytes
  | .noneAt target =>
    guard (target == arm.witnessArg)
    return none

def extract (p : Program) {q : Query} (store : Store q) (limit : Nat) : Option (Option ByteArray) :=
  match q with
  | .single _ => emitFound p.one p.reconstruct 8 23 limit store (foundHead store)
  | .product .. => emitFound p.pair p.reconstruct 11 26 limit store (foundHead store)

theorem extract_exact {mir : String} {p : Program} (ok : ReconstructionRoute.decode mir = some p)
    {q : Query} {store : Store q} {word : List Scalar} {limit : Nat}
    (gathered : gather Reconstruct.canonical store store.nodes.length (foundHead store) [] = some word) :
    extract p store limit = (collect limit word).map some := by
  rw [(ReconstructionRoute.decode_iff.mp ok).2]
  cases q <;> simp [extract, emitFound, ReconstructionRoute.canonical, guard, gathered, Option.map_eq_bind]

/-- For every driver Found trace, arbitrary limits either yield the exact
UTF-8 buffer of the predecessor word or refuse the entire witness. -/
theorem found_bytes_iff {mir : String} {p : Program} (ok : ReconstructionRoute.decode mir = some p)
    {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : RustSearchInit.State q} {worker : Report q}
    (trace : DriverTrace profile cap deadline clock before next worker)
    {word : List Scalar} (found : worker.reason = .found word) (limit : Nat) :
    extract p worker.after.store limit =
      if (encode word).utf8ByteSize ≤ limit then some (some (encode word).toUTF8) else none := by
  rw [extract_exact ok (ReconstructionRoute.found_at trace found).2.2.2, collect_exact]
  split <;> rfl

theorem found_bytes {mir : String} {p : Program} (ok : ReconstructionRoute.decode mir = some p)
    {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : RustSearchInit.State q} {worker : Report q}
    (trace : DriverTrace profile cap deadline clock before next worker)
    {word : List Scalar} (found : worker.reason = .found word) :
    extract p worker.after.store (WitnessReplay.allowance cap) = some (some (encode word).toUTF8) := by
  rw [found_bytes_iff ok trace found,
    ite_eq_left (WitnessReplay.found_materializes trace word found).2.1]

def witnessText : Option ByteArray → Option (Option String)
  | none => some none
  | some bytes => (String.fromUTF8? bytes).map some

/-- The Found tag is used only to select the extraction branch. In
particular the abstract worker's word is never read as the emitted text. -/
def draft (p : Program) {q : Query} (limit : Nat) (worker : Report q) : Option BackendReport :=
  match worker.reason with
  | .found _ => do
    let bytes ← extract p worker.after.store limit
    let word ← witnessText bytes
    return ⟨.decided,some (RustNfaBackend.foundVerdict q),word,none,
      worker.after.store.nodes.length,worker.after.generated⟩
  | _ => WitnessReplay.draft limit worker

theorem draft_ignores_found_payload (p : Program) {q : Query} (limit : Nat)
    (worker : Report q) (first second : List Scalar) :
    draft p limit {worker with reason := .found first} =
      draft p limit {worker with reason := .found second} := rfl

theorem draft_exact {mir : String} {p : Program} (ok : ReconstructionRoute.decode mir = some p)
    {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : RustSearchInit.State q} {worker : Report q}
    (trace : DriverTrace profile cap deadline clock before next worker) (limit : Nat) :
    draft p limit worker = WitnessReplay.draft limit worker := by
  unfold draft
  cases reason : worker.reason with
  | found word =>
    rw [found_bytes_iff ok trace reason limit]
    simp only [WitnessReplay.draft, reason, WitnessReplay.materialize,
      WitnessReplay.append_checked_exact, String.utf8ByteSize_empty, Nat.zero_add, String.empty_append]
    split <;> simp [witnessText, from_to_utf8]
  | exhausted | timeoutHead | timeoutExpansion | stateLimit => rfl

def validateTrace {mir : String} (image : OriginalValidation.Image mir) (p : Program)
    (built : Prepared) (cap : Nat) (worker : Report built.query) : Option WitnessReplay.Trace := do
  let report ← draft p (WitnessReplay.allowance cap) worker
  ScalarRoute.validateTrace image built report

def validate {mir : String} (image : OriginalValidation.Image mir) (p : Program)
    (built : Prepared) (cap : Nat) (worker : Report built.query) :
    Option (Except String BackendReport) :=
  (validateTrace image p built cap worker).map WitnessReplay.Trace.result

theorem validate_exact {mir : String} {p : Program} (ok : ReconstructionRoute.decode mir = some p)
    (image : OriginalValidation.Image mir) (built : Prepared)
    {cap deadline next : Nat} {clock : ObservationSupply}
    {before : RustSearchInit.State built.query} {worker : Report built.query}
    (trace : DriverTrace built.profile cap deadline clock before next worker) :
    validate image p built cap worker =
      WitnessReplay.validatePrepared image.sites built (beforeValidation worker) := by
  simp only [validate, validateTrace, draft_exact ok trace, WitnessReplay.draft_exact trace,
    Bind.bind, Option.bind_some, ScalarRoute.validate_trace_exact, OriginalValidation.execute_exact,
    WitnessReplay.validatePrepared]

/-- A returning validation of any reconstructed original word has the
same relation tag and error continuation as classification on that word. -/
theorem found_classified {mir : String} {p : Program} (ok : ReconstructionRoute.decode mir = some p)
    (image : OriginalValidation.Image mir) {resources : RustNfaArena.Resources}
    {input : RegexScalarCodec.QueryInput} {built : Prepared}
    {cap deadline next : Nat} {clock : ObservationSupply}
    {before : RustSearchInit.State built.query} {worker : Report built.query}
    (trace : DriverTrace built.profile cap deadline clock before next worker)
    {word : List Scalar} (found : worker.reason = .found word)
    {result : WitnessReplay.Trace}
    (prepared : RegexAbsenceCertificate.prepare resources input = some built)
    (ran : validateTrace image p built cap worker = some result) :
    extract p worker.after.store (WitnessReplay.allowance cap) = some (some (encode word).toUTF8) ∧
      OriginalValidation.Classification input (encode word) result := by
  refine ⟨found_bytes ok trace found, ?_⟩
  have present : (beforeValidation worker).witness = some (encode word) := by
    simp [beforeValidation, found]
  have actual : ScalarRoute.validateTrace image built (beforeValidation worker) = some result := by
    simpa only [validateTrace, draft_exact ok trace, WitnessReplay.draft_exact trace,
      Bind.bind, Option.bind_some] using ran
  exact ScalarRoute.classified image prepared present actual

/-- Replay the word obtained from the actual qualified worker and relate
the resulting whole report to both original caller routes. -/
theorem qualified_report {p : Program} {ctx : Canonical.Context}
    {pg : CommandTrace.Program ctx.pin} {calls : CallRoute.Program}
    {x : RelationModel.Request} {q : RegexScalarCodec.QueryInput} {built : Prepared}
    {out : BackendReport} {meaning : Prop}
    (ok : ReconstructionRoute.decode ctx.pin.mir = some p)
    (image : OriginalValidation.Image ctx.pin.mir)
    (qualified : CallRoute.Qualified ctx pg calls x q built out meaning) :
    ∃ worker, Pipeline.workers pg.pipeline built.query built.profile
        ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock = some worker ∧
      validate image p built ctx.cfg.cap.toNat worker = some (.ok out) := by
  obtain ⟨worker, _, ran, trace, _, _, replayed⟩ := qualified.owned
  refine ⟨worker, ran, ?_⟩
  rw [validate_exact ok image built trace,
    OriginalValidation.validator_substitution image.sites pg.pipeline.validator]
  exact replayed

end RegexRel.SourceRelation.Checked.WitnessBytes
