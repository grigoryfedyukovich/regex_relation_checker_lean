module

public import RegexRel.SourceRelation.Checked.OriginalValidation

/-! A checked byte service for the pinned `Chars::next` call. The iterator
uses the immutable UTF-8 slice and a byte offset. The implementation below
reads at most four octets per poll and constructs the scalar from their
payloads. The Rust library and its compiled primitive operations remain
outside the pinned first-party MIR. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ScalarRoute

open RustNfaArena (Nfa)
open RustParserStream (currentOffset)
open RustPublicParsedMatch (sourceWord)
open RustDebugRestore (scalar?)
open IterationRoute (Poll Path)
open MatchRelA4Matches (Methods Result)

/-- Bounds-checked byte access. The wider type holds every shifted payload
without a wrapping intermediate. -/
def octet (bytes : ByteArray) (index : Nat) : Option Nat :=
  bytes[index]?.map UInt8.toNat

def continuation (bytes : ByteArray) (index : Nat) : Option Nat := do
  let byte ← octet bytes index
  guard (decide (128 ≤ byte ∧ byte < 192))
  return byte - 128

def scalarPayload (value minValue width : Nat) : Option (Scalar × Nat) := do
  guard (decide (minValue ≤ value))
  let scalar ← scalar? value
  return (scalar, width)

def decodeAt (bytes : ByteArray) (offset : Nat) : Option (Scalar × Nat) := do
  let lead ← octet bytes offset
  if lead < 128 then
    scalarPayload lead 0 1
  else if 192 ≤ lead ∧ lead < 224 then
    let tail ← continuation bytes (offset + 1)
    scalarPayload (64 * (lead - 192) + tail) 128 2
  else if 224 ≤ lead ∧ lead < 240 then
    let middle ← continuation bytes (offset + 1)
    let tail ← continuation bytes (offset + 2)
    scalarPayload (4096 * (lead - 224) + 64 * middle + tail) 2048 3
  else if 240 ≤ lead ∧ lead < 248 then
    let first ← continuation bytes (offset + 1)
    let second ← continuation bytes (offset + 2)
    let tail ← continuation bytes (offset + 3)
    scalarPayload (262144 * (lead - 240) + 4096 * first + 64 * second + tail) 65536 4
  else
    none

/-- The outer option distinguishes an invalid cursor or encoding from EOF.
The width from the lead byte determines the next cursor. -/
def read (bytes : ByteArray) (offset : Nat) : Option (Option (Scalar × Nat)) :=
  if offset = bytes.size then some none
  else (decodeAt bytes offset).map fun (scalar, width) => some (scalar, offset + width)

private theorem octet_append (before after : ByteArray) (encodedBytes : List UInt8)
    (index : Nat) (inPrefix : index < encodedBytes.length) :
    octet (before ++ (encodedBytes.toByteArray ++ after)) (before.size + index) =
      some encodedBytes[index].toNat := by
  have inBytes : before.size + index < (before ++ (encodedBytes.toByteArray ++ after)).size := by
    simp [ByteArray.size_append]
    omega
  rw [octet, getElem?_pos (before ++ (encodedBytes.toByteArray ++ after)) (before.size + index) inBytes, Option.map_some,
    Option.some.injEq]
  have shifted := ByteArray.getElem_append_right (h := inBytes) (Nat.le_add_right before.size index)
  have unshifted : (before ++ (encodedBytes.toByteArray ++ after))[before.size + index] =
      (encodedBytes.toByteArray ++ after)[index]'(by simp [ByteArray.size_append]; omega) := by
    simpa only [Nat.add_sub_cancel_left] using shifted
  rw [unshifted, ByteArray.getElem_append_left (by simpa using inPrefix), List.getElem_toByteArray]

private theorem payload_valid (c : Char) {lower width : Nat} (minimum : lower ≤ c.toNat) :
    scalarPayload c.toNat lower width = some (RustDebugChar.ofChar c, width) := by
  simp [scalarPayload, guard, minimum]

/-- The four width cases are inverse to the four UTF-8 encoder cases. The
proof permits any preceding and following bytes around the encoded scalar. -/
theorem decodeAt_encoded (before after : ByteArray) (c : Char) :
    decodeAt (before ++ ((String.utf8EncodeChar c).toByteArray ++ after)) before.size =
      some (RustDebugChar.ofChar c, c.utf8Size) := by
  let v := c.toNat
  have code : c.val.toNat = v := rfl
  have valid : v.isValidChar := c.valid
  have top : v < 1114112 := by unfold Nat.isValidChar at valid; omega
  have encoded := @octet_append before after
  by_cases small : v ≤ 127
  · rw [String.utf8EncodeChar, code, ite_eq_left small]
    have size : c.utf8Size = 1 := by
      apply Char.utf8Size_eq_one_iff.mpr
      simpa [UInt32.le_iff_toNat_le, code] using small
    change decodeAt (before ++ ([(UInt8.ofNat v)].toByteArray ++ after)) before.size = _
    rw [size, decodeAt]
    have lead := encoded [UInt8.ofNat v] 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, UInt8.toNat_ofNat', Nat.reducePow,
      Nat.mod_eq_of_lt (show v < 256 by omega)] at lead
    simp [lead, show v < 128 by omega]
    exact payload_valid c (Nat.zero_le v)
  by_cases medium : v ≤ 2047
  · rw [String.utf8EncodeChar, code, ite_eq_right small, ite_eq_left medium]
    have size : c.utf8Size = 2 := by
      apply Char.utf8Size_eq_two_iff.mpr
      simpa [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, code] using
        And.intro (Nat.lt_of_not_ge small) medium
    let a := v / 64 % 32 + 192
    let b := v % 64 + 128
    change decodeAt (before ++ ([UInt8.ofNat a, UInt8.ofNat b].toByteArray ++ after)) before.size = _
    rw [size, decodeAt]
    have lead := encoded [UInt8.ofNat a, UInt8.ofNat b] 0 (by simp)
    have last := encoded [UInt8.ofNat a, UInt8.ofNat b] 1 (by simp)
    have ha : a < 224 := by dsimp [a]; omega
    have hb : 128 ≤ b ∧ b < 192 := by dsimp [b]; omega
    have hval : 64 * (a - 192) + (b - 128) = v := by dsimp [a, b]; omega
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ,
      UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_eq_of_lt (show a < 256 by omega),
      Nat.mod_eq_of_lt (show b < 256 by omega)] at lead last
    simp [lead, last, show ¬ a < 128 by dsimp [a]; omega,
      show 192 ≤ a by dsimp [a]; omega, ha, continuation, guard, hb.1, hb.2,
      hval]
    exact payload_valid c (show 128 ≤ v by omega)
  by_cases basic : v ≤ 65535
  · rw [String.utf8EncodeChar, code, ite_eq_right small, ite_eq_right medium, ite_eq_left basic]
    have size : c.utf8Size = 3 := by
      apply Char.utf8Size_eq_three_iff.mpr
      simpa [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, code] using
        And.intro (Nat.lt_of_not_ge medium) basic
    let a := v / 4096 % 16 + 224
    let b := v / 64 % 64 + 128
    let d := v % 64 + 128
    change decodeAt (before ++ ([UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat d].toByteArray ++ after)) before.size = _
    rw [size, decodeAt]
    have lead := encoded [UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat d] 0 (by simp)
    have middle := encoded [UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat d] 1 (by simp)
    have last := encoded [UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat d] 2 (by simp)
    have ha : 224 ≤ a ∧ a < 240 := by dsimp [a]; omega
    have hb : 128 ≤ b ∧ b < 192 := by dsimp [b]; omega
    have hd : 128 ≤ d ∧ d < 192 := by dsimp [d]; omega
    have hval : 4096 * (a - 224) + 64 * (b - 128) + (d - 128) = v := by
      dsimp [a, b, d]
      omega
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ,
      UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_eq_of_lt (show a < 256 by omega),
      Nat.mod_eq_of_lt (show b < 256 by omega), Nat.mod_eq_of_lt (show d < 256 by omega)]
        at lead middle last
    simp [lead, middle, last, show ¬ a < 128 by omega, show ¬ a < 224 by omega,
      ha.1, ha.2, continuation, guard, hb.1, hb.2, hd.1, hd.2,
      hval]
    exact payload_valid c (show 2048 ≤ v by omega)
  · rw [String.utf8EncodeChar, code, ite_eq_right small, ite_eq_right medium, ite_eq_right basic]
    have size : c.utf8Size = 4 := by
      apply Char.utf8Size_eq_four_iff.mpr
      simpa [UInt32.lt_iff_toNat_lt, code] using Nat.lt_of_not_ge basic
    let a := v / 262144 % 8 + 240
    let b := v / 4096 % 64 + 128
    let d := v / 64 % 64 + 128
    let e := v % 64 + 128
    change decodeAt (before ++ ([UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat d,
      UInt8.ofNat e].toByteArray ++ after)) before.size = _
    rw [size, decodeAt]
    have lead := encoded [UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat d, UInt8.ofNat e] 0 (by simp)
    have first := encoded [UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat d, UInt8.ofNat e] 1 (by simp)
    have second := encoded [UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat d, UInt8.ofNat e] 2 (by simp)
    have last := encoded [UInt8.ofNat a, UInt8.ofNat b, UInt8.ofNat d, UInt8.ofNat e] 3 (by simp)
    have ha : 240 ≤ a ∧ a < 248 := by dsimp [a]; omega
    have hb : 128 ≤ b ∧ b < 192 := by dsimp [b]; omega
    have hd : 128 ≤ d ∧ d < 192 := by dsimp [d]; omega
    have he : 128 ≤ e ∧ e < 192 := by dsimp [e]; omega
    have hval : 262144 * (a - 240) + 4096 * (b - 128) + 64 * (d - 128) + (e - 128) = v := by
      dsimp [a, b, d, e]
      omega
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ,
      UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_eq_of_lt (show a < 256 by omega),
      Nat.mod_eq_of_lt (show b < 256 by omega), Nat.mod_eq_of_lt (show d < 256 by omega),
      Nat.mod_eq_of_lt (show e < 256 by omega)] at lead first second last
    simp [lead, first, second, last, show ¬ a < 128 by omega, show ¬ a < 224 by omega,
      show ¬ a < 240 by omega, ha.1, ha.2, continuation, guard,
      hb.1, hb.2, hd.1, hd.2, he.1, he.2, hval]
    exact payload_valid c (show 65536 ≤ v by omega)

/-- Every scalar boundary of the input has the exact width, scalar and
next offset calculated by the byte decoder. Repeated EOF keeps its offset. -/
theorem read_exact (s : String) (i : Nat) :
    read s.toUTF8 (currentOffset s i) = Subject.read s.toUTF8 (currentOffset s i) := by
  change read s.toByteArray (currentOffset s i) = Subject.read s.toByteArray (currentOffset s i)
  have atI : (RustSearchWitness.decode s)[i]? = ((sourceWord s).drop i).head? := by
    rw [List.head?_drop]
    rfl
  have step := MatchRelA3Counters.chars_next s i
  rw [atI] at step
  cases remaining : (sourceWord s).drop i with
  | nil =>
    rw [Subject.read_nil remaining]
    simp only [remaining, List.head?_nil] at step
    have atEnd : currentOffset s i = s.toByteArray.size := by simpa using step.2
    change read s.toByteArray _ = _
    simp [read, atEnd]
  | cons ch rest =>
    rw [Subject.read_cons remaining]
    simp only [remaining, List.head?_cons] at step
    have nextChar : s.toList[i]? = some (RustDebugChar.toChar ch) := by
      rw [remaining] at atI
      change (s.toList.map RustDebugChar.ofChar)[i]? = some ch at atI
      rw [List.getElem?_map] at atI
      obtain ⟨c, found, rfl⟩ := Option.map_eq_some_iff.mp atI
      simpa using found
    let first := (s.toList.take i).utf8Encode
    let last := (s.toList.drop (i + 1)).utf8Encode
    have tail : s.toList.drop i =
        RustDebugChar.toChar ch :: s.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem?_toList_append, nextChar]
      rfl
    have bytes : s.toByteArray =
        first ++ ((String.utf8EncodeChar (RustDebugChar.toChar ch)).toByteArray ++ last) := by
      dsimp only [first, last]
      rw [← List.utf8Encode_singleton, ← List.utf8Encode_cons, ← tail,
        ← List.utf8Encode_append, List.take_append_drop, String.utf8Encode_toList]
    have off : currentOffset s i = first.size := by
      rw [RustParserStream.current_offset_exact, RustParserStream.byte_width_exact]
      dsimp only [first]
      rw [← String.toByteArray_ofList, String.size_toByteArray]
    change read s.toByteArray _ = _
    rw [read, bytes, off]
    have inside : first.size < (first ++
        ((String.utf8EncodeChar (RustDebugChar.toChar ch)).toByteArray ++ last)).size := by
      simp [ByteArray.size_append, String.length_utf8EncodeChar,
        (RustDebugChar.toChar ch).utf8Size_pos]
    simp only [inside.ne, ite_false, decodeAt_encoded, Option.map_some, RustDebugChar.ofChar_toChar]
    rw [← off, step.2.1]

/-- The iterator movement fits in a machine word on an addressable Rust
slice. The counter and the cursor are separate, since a poll can use
multiple bytes. -/
theorem cursor_bounds (s : String) {i : Nat} (reached : i ≤ s.length)
    (room : s.utf8ByteSize < 2^63) :
    (⟨currentOffset s i⟩ : String.Pos.Raw).IsValid s ∧
    i ≤ currentOffset s i ∧ currentOffset s i ≤ s.utf8ByteSize ∧
    (UInt64.ofNat i).toNat = i ∧
    (UInt64.ofNat (currentOffset s i)).toNat = currentOffset s i :=
  Subject.cursor_bounds s reached room

def next (bytes : ByteArray) (offset : Nat) : Option Poll :=
  (read bytes offset).map fun
    | none => ⟨offset, none, offset⟩
    | some (c, stop) => ⟨offset, some c, stop⟩

theorem next_exact (s : String) (i : Nat) :
    next s.toUTF8 (currentOffset s i) = IterationRoute.next s.toUTF8 (currentOffset s i) := by
  simp only [next, IterationRoute.next, read_exact]; rfl

open IterationRoute (Program acceptExit earlyExit advanceEvents)

def loop (p : Program) (m : Methods) (g : Nfa) (slots : Nat) (bytes : ByteArray) :
    Nat → Nat → Nat → List Nat → Path
  | 0, _, _, _ => ⟨[], .error .fuel⟩
  | fuel + 1, offset, visits, ids =>
    match next bytes offset with
    | none => ⟨[.block 4], .error (.cursor offset)⟩
    | some poll =>
      let events : List IterationRoute.Event := [.block 4, .poll poll, .block 5]
      let visits := visits + if poll.scalar.isSome then 1 else 0
      let target := if poll.scalar.isSome then p.iterator.present else p.iterator.absent
      (match target with
      | 8 => acceptExit m g visits ids
      | 7 =>
        match poll.scalar with
        | none => Path.mk [.block 7] (.error .payload)
        | some ch =>
          (match m.advance g slots ids ch with
          | none => Path.mk [] (.error .advance)
          | some new =>
            (match p.empty.select new.isEmpty with
            | 4 => loop p m g slots bytes fuel poll.after visits new
            | 13 => earlyExit p visits new
            | other => Path.mk [.block other] (.error (.dispatch other))).prepend
              (advanceEvents ids new)).prepend [.block 7, .block 9]
      | other => Path.mk [.block other] (.error (.dispatch other))).prepend events

theorem loop_exact (p : Program) (m : Methods) (g : Nfa) (slots : Nat) (s : String)
    (fuel i visits : Nat) (ids : List Nat) :
    loop p m g slots s.toUTF8 fuel (currentOffset s i) visits ids =
      p.loop m g slots s.toUTF8 fuel (currentOffset s i) visits ids := by
  induction fuel generalizing i visits ids with
  | zero => rfl
  | succ fuel ih =>
    have same := next_exact s i
    cases remaining : (sourceWord s).drop i with
    | nil =>
      have poll : IterationRoute.next s.toUTF8 (currentOffset s i) =
          some ⟨currentOffset s i, none, currentOffset s i⟩ := by
        simp [IterationRoute.next, Subject.read_nil remaining]
      simp only [loop, Program.loop, same, poll]; rfl
    | cons c cs =>
      have poll : IterationRoute.next s.toUTF8 (currentOffset s i) =
          some ⟨currentOffset s i, some c, currentOffset s (i + 1)⟩ := by
        simp [IterationRoute.next, Subject.read_cons remaining]
      simp only [loop, Program.loop, same, poll, ih]; rfl

def executeBytes (p : Program) (m : Methods) (g : Nfa) (slots : Nat) (bytes : ByteArray) : Path :=
  match m.start g slots with
  | none => ⟨[.block 0], .error .start⟩
  | some ids =>
    (loop p m g slots bytes (bytes.size + 1) 0 0 ids).prepend
      [.block 0, .block 1, .block 2, .block 3]

theorem execute_bytes_exact (p : Program) (m : Methods) (g : Nfa) (slots : Nat) (s : String) :
    executeBytes p m g slots s.toUTF8 = IterationRoute.execute p m g slots s := by
  unfold executeBytes IterationRoute.execute
  cases m.start g slots with
  | none => rfl
  | some ids =>
    simp only [show s.toUTF8.size = s.utf8ByteSize from String.size_toByteArray]
    have same := loop_exact p m g slots s (s.utf8ByteSize + 1) 0 0 ids
    rw [(MatchRelA3ValidatorCalls.chars_start s).1] at same
    change (loop p m g slots s.toUTF8 (s.utf8ByteSize + 1) 0 0 ids).prepend _ =
      (p.loop m g slots s.toUTF8 (s.utf8ByteSize + 1) 0 0 ids).prepend _
    rw [same]

def checked {mir : String} (c : IterationRoute.Certificate mir) (g : Nfa) (slots : Nat) (s : String) :
    Path :=
  executeBytes c.program (EdgeRoute.methods c.edges) g slots s.toUTF8

theorem checked_exact {mir : String} (c : IterationRoute.Certificate mir) (g : Nfa) (slots : Nat)
    (s : String) : checked c g slots s = IterationRoute.checked c g slots s :=
  execute_bytes_exact c.program (EdgeRoute.methods c.edges) g slots s

def replay {mir : String} (c : IterationRoute.Certificate mir) (slots : Nat) :
    MatchRelA4ValidateDecode.Matches :=
  fun g subject => ((checked c g slots subject).result.bind Result.observe).map (·.exit.bit)

theorem replay_exact {mir : String} (c : IterationRoute.Certificate mir) (slots : Nat) :
    replay c slots = IterationRoute.replay c slots := by
  funext g subject
  simp only [replay, IterationRoute.replay, checked_exact]

/-- The worker supplies the live draft, and the checked report callback
runs membership with the byte service. -/
def analyzePrepared {files : PublicPin.Files} (cert : MatchExecution.Certificate files)
    (c : IterationRoute.Certificate cert.base.report.text) (rs : RustNfaArena.Resources)
    (time : Public.Time) (cfg : MatchRelG3RawNfa.NativeConfig) (g : Nfa) (subject : String) :
    Option MatchPipeline.Analyzed := do
  let x := Public.invocation rs time.worker cfg g subject
  let actual ← (MatchExecution.execute cert.program (Seen.calls Public.collisions)
    (EdgeRoute.methods c.edges) x).toOption
  let validation : Option (MatchReport.Record × Except MatchRelA4ValidateDecode.Error Unit) := do
    let draft ← Report.draft cfg time.measured g subject actual.live.report
    let report := cert.base.report
    (decodedValidation report.report (replay c x.slots)
      (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
      (MatchRelA4ValidateRefine.ofRecord draft) g subject).map
        (fun updated => (MatchRelA4ValidateRefine.toRecord updated.1, updated.2))
  validation.map Except.ok

theorem analyze_prepared_exact {files : PublicPin.Files} (cert : MatchExecution.Certificate files)
    (c : IterationRoute.Certificate cert.base.report.text) (rs : RustNfaArena.Resources)
    (time : Public.Time) (cfg : MatchRelG3RawNfa.NativeConfig) (g : Nfa) (subject : String) :
    analyzePrepared cert c rs time cfg g subject =
      IterationRoute.analyzePrepared cert c rs time cfg g subject := by
  simp only [analyzePrepared, IterationRoute.analyzePrepared, replay_exact]

open _root_.RegexRel.SourceRelation.Checked
open SourceRelation.Checked.WitnessReplay (Trace)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)
open RustSearchMachine (Query Profile)

def member {mir : String} (image : OriginalValidation.Image mir) (g : Nfa)
    (side : RustSearchMachine.Side g) (text : String) : Option Bool :=
  replay image.iterator side.capacity g text

theorem member_exact {mir : String} (image : OriginalValidation.Image mir) (g : Nfa)
    (side : RustSearchMachine.Side g) (text : String) :
    member image g side text = OriginalValidation.member image g side text := by
  simp only [member, OriginalValidation.member, replay_exact]

def simulate {mir : String} (image : OriginalValidation.Image mir) (sites : WitnessReplay.Sites) :
    (query : Query) → Profile query → BackendReport → Option Trace
  | .single g, side, report => WitnessReplay.unary sites (member image g side) report
  | .product kind l r, (left,right), report =>
    WitnessReplay.binary sites image.sites.product.classifier kind
      (fun arg => match arg with | .left => member image l left | .right => member image r right)
      report

def validateTrace {mir : String} (image : OriginalValidation.Image mir) (built : Prepared)
    (report : BackendReport) : Option Trace :=
  simulate image image.sites.sites built.query built.profile report

theorem validate_trace_exact {mir : String} (image : OriginalValidation.Image mir) (built : Prepared)
    (report : BackendReport) :
    validateTrace image built report = OriginalValidation.execute image built report := by
  rcases built with ⟨query, profile⟩
  cases query with
  | single g =>
    simp only [validateTrace, simulate, OriginalValidation.execute, OriginalValidation.simulate]
    rw [funext (member_exact image g profile)]
  | product kind l r =>
    rcases profile with ⟨left,right⟩
    simp only [validateTrace, simulate, OriginalValidation.execute, OriginalValidation.simulate]
    congr 1
    funext operand text
    cases operand <;> apply member_exact

def validate {mir : String} (image : OriginalValidation.Image mir) (built : Prepared)
    (report : BackendReport) : Option (Except String BackendReport) :=
  (validateTrace image built report).map Trace.result

theorem validate_exact {mir : String} (image : OriginalValidation.Image mir) (built : Prepared)
    (report : BackendReport) :
    validate image built report = OriginalValidation.validate image built report := by
  simp only [validate, OriginalValidation.validate, validate_trace_exact]

theorem classified {mir : String} (image : OriginalValidation.Image mir) {rs : RustNfaArena.Resources}
    {input : RegexScalarCodec.QueryInput} {built : Prepared} {report : BackendReport} {text : String}
    {trace : Trace}
    (prepared : RegexAbsenceCertificate.prepare rs input = some built)
    (present : report.witness = some text) (ran : validateTrace image built report = some trace) :
    OriginalValidation.Classification input text trace := by
  rw [validate_trace_exact] at ran
  exact OriginalValidation.classified image prepared present ran

/-- Both operand membership bits come from the byte interpreter on the
same original witness. Their order also determines the direction tag. -/
theorem pair_calls {mir : String} (image : OriginalValidation.Image mir)
    (kind : RustSearchMachine.ProductQuery) (l r : Nfa)
    (left : RustSearchMachine.Side l) (right : RustSearchMachine.Side r)
    (report : BackendReport) (text : String) (present : report.witness = some text) :
    ∃ a b, member image l left text = some a ∧ member image r right text = some b ∧
      validateTrace image ⟨.product kind l r,(left,right)⟩ report =
        some (WitnessReplay.pairExit report text .left .right a b
          (RustNfaBackend.binaryTag kind a b)) := by
  simp only [member_exact, validate_trace_exact]
  exact OriginalValidation.pair_calls image kind l r left right report text present

end RegexRel.SourceMatch.Trust.ScalarRoute
