module

public import RegexRel.SourceRelation.Checked.PeakFrontPlan
public import RegexRel.SourceRelation.Checked.PeakSearch
public import RegexRel.SourceRelation.Checked.CommandBudget

/-! Publication and the metered CLI relation route. The frame and workspace
reserves depend on the cap. Physical allocation and service rates remain
parameters, as do the separately supplied command header and stack costs. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Resource SourceMatch.Trust

open OutputStorage (Fees)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax Format)
open MatchRelA4OutputCapacity (bytes bytes_append decimal_bytes)
open MatchRelA4TextCapacity (literal_bytes)
open MatchJSON
open RegexAbsenceCertificate (Prepared prepare)
open RustSearchMachine (stateCount)
open RelationModel (Request)
open RegexScalarCodec (QueryInput)

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

/-- Bounded settings and graph counters have at most 20 decimal digits.
The static allowance also covers both timing edits and their punctuation. -/
def frameBound (cap : Nat) : Nat := 4096 + 6 * WitnessReplay.allowance cap

def reportBound (cap : Nat) : Nat := 512 + WitnessReplay.allowance cap

private theorem native_word (n : UInt64) : n.toNat ≤ wordMax := by
  have h := n.toNat_lt
  unfold wordMax
  omega

private theorem graph_words (b : Prepared) (width : stateCount b.query ≤ wordMax) :
    (Rendering.sizes b).1 ≤ wordMax ∧ ((Rendering.sizes b).2.getD 0) ≤ wordMax := by
  cases g : b.query <;> simp only [g, stateCount, Rendering.sizes, Option.getD_none,
    Option.getD_some] at width ⊢ <;> omega

private theorem right_digits (b : Prepared) (width : stateCount b.query ≤ wordMax) :
    OutputStorage.rightSize b ≤ 20 := by
  have h := (graph_words b width).2
  unfold OutputStorage.rightSize
  cases g : b.query with
  | single _ =>
    simp only [Rendering.sizes, g, Option.map_none, Option.getD_none]
    decide
  | product _ _ _ =>
    simp only [Rendering.sizes, g, Option.getD_some, Option.map_some] at h ⊢
    exact FrameLimit.natural64 h

private theorem text_limit (cfg : NativeConfig) (b : Prepared)
    (width : stateCount b.query ≤ wordMax) :
    FrameLimit.textLimit (Rendering.settings cfg.policy cfg.cap.toNat cfg.deadline.toNat) b
      (WitnessReplay.allowance cfg.cap.toNat) ≤ frameBound cfg.cap.toNat := by
  have l := FrameLimit.natural64 (graph_words b width).1
  have r := right_digits b width
  have c := FrameLimit.natural64 (native_word cfg.cap)
  have d := FrameLimit.natural64 (native_word cfg.deadline)
  simp only [FrameLimit.textLimit, frameBound, FrameLimit.size_eq, Rendering.statistics,
    literal_bytes, String.utf8ByteSize_append, FrameLimit.blank, Rendering.settings]
  have z : (toString (0 : Nat)).utf8ByteSize = 1 := by
    rw [← literal_bytes, MatchJSON.decimal_text, decimal_bytes, MatchJSON.dec, Nat.toDigits_zero]
    rfl
  have a : ("states: left=" : String).utf8ByteSize = 13 := by decide
  have a₁ : (", right=" : String).utf8ByteSize = 8 := by decide
  have a₂ : (", product=" : String).utf8ByteSize = 10 := by decide
  have a₃ : (" / " : String).utf8ByteSize = 3 := by decide
  have a₄ : ("; transitions=" : String).utf8ByteSize = 14 := by decide
  have a₅ : ("; timeout=" : String).utf8ByteSize = 10 := by decide
  have a₆ : (" ms\n" : String).utf8ByteSize = 4 := by decide
  rw [show (((Rendering.sizes b).2.map toString).getD "-").utf8ByteSize =
    OutputStorage.rightSize b from rfl]
  omega

private theorem assumption_bytes (cfg : NativeConfig) :
    OutputStorage.payload (OutputStorage.assumptionLines
      (Rendering.settings cfg.policy cfg.cap.toNat cfg.deadline.toNat)) ≤ 256 := by
  have c := FrameLimit.natural64 (native_word cfg.cap)
  have d := FrameLimit.natural64 (native_word cfg.deadline)
  have r := FrameLimit.natural64 (native_word cfg.repeatLimit)
  have repeatsWidth : (toString cfg.policy.maxRepeat).utf8ByteSize ≤ 20 := r
  simp only [OutputStorage.payload_eq, OutputStorage.assumptionLines, Rendering.settings,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, literal_bytes,
    String.utf8ByteSize_append]
  have alphabet : ((if decide (cfg.policy.alphabet = .ascii) = true then "alphabet mode is ascii"
      else "alphabet mode is unicode") : String).utf8ByteSize ≤ 24 := by
    by_cases ascii : cfg.policy.alphabet = .ascii <;> simp only [ascii, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] <;> decide
  simp only [decide_eq_true_eq] at alphabet ⊢
  have dot : (toString cfg.policy.dotMatchesNewline).utf8ByteSize ≤ 5 := by
    cases value : cfg.policy.dotMatchesNewline <;> decide
  have a : ("regexes use full-string matching semantics" : String).utf8ByteSize = 42 := by decide
  have b : ("NFA and product-state limit is " : String).utf8ByteSize = 31 := by decide
  have c₁ : ("timeout is " : String).utf8ByteSize = 11 := by decide
  have d₁ : (" ms" : String).utf8ByteSize = 3 := by decide
  have e : ("max_repeat is " : String).utf8ByteSize = 14 := by decide
  have g : ("dot_matches_newline is " : String).utf8ByteSize = 23 := by decide
  omega

private theorem report_limit (cfg : NativeConfig) :
    OutputStorage.reportLimit (Rendering.settings cfg.policy cfg.cap.toNat cfg.deadline.toNat)
      (WitnessReplay.allowance cfg.cap.toNat) ≤ reportBound cfg.cap.toNat := by
  have h := assumption_bytes cfg
  have base : OutputStorage.payload OutputStorage.identityLines ≤ 64 := by decide +kernel
  unfold OutputStorage.reportLimit reportBound
  omega

private theorem json_assumptions (s : Settings)
    (capWidth : s.cap ≤ wordMax) (deadlineWidth : s.timeout ≤ wordMax)
    (repeatWidth : s.repeatBound ≤ wordMax) :
    bytes (assumptions.emit s) ≤ 512 := by
  rcases s with ⟨ascii, cap, timeout, repeatLimit, dotNewline⟩
  have c : bytes (dec cap) ≤ 20 := FrameLimit.digits64 capWidth
  have d : bytes (dec timeout) ≤ 20 := FrameLimit.digits64 deadlineWidth
  have r : bytes (dec repeatLimit) ≤ 20 := FrameLimit.digits64 repeatWidth
  have baseline : bytes (assumptions.emit ⟨ascii,0,0,0,dotNewline⟩) ≤ 448 := by
    cases ascii <;> cases dotNewline <;>
      simp only [assumptions, via, pair, alphaForm, select, stateCap, MatchJSON.deadline, repeats,
        MatchJSON.dot, flag, wrap, quantity, numeric, bytes_append, literal_bytes, List.append_nil,
        Bool.false_eq_true, ↓reduceIte, dec, Nat.toDigits_zero] <;> decide +kernel
  simp only [assumptions, via, pair, alphaForm, stateCap, MatchJSON.deadline, repeats, wrap,
    quantity, numeric, bytes_append, literal_bytes, List.append_nil] at baseline ⊢
  omega

private theorem json_prefix (cfg : NativeConfig) (b : Prepared)
    (width : stateCount b.query ≤ wordMax) :
    FrameLimit.size (Rendering.prefixJSON (.empty "")
      (Rendering.settings cfg.policy cfg.cap.toNat cfg.deadline.toNat)
      b FrameLimit.blank FrameLimit.zero).text ≤ 2048 := by
  let s := Rendering.settings cfg.policy cfg.cap.toNat cfg.deadline.toNat
  have l := FrameLimit.digits64 (graph_words b width).1
  have r : bytes (Rendering.secondCount (Rendering.sizes b).2).text ≤ 48 := by
    have h := (graph_words b width).2
    cases g : b.query with
    | single _ =>
      simp only [Rendering.sizes,g]
      decide +kernel
    | product _ _ _ =>
      simp only [Rendering.sizes,g,Option.getD_some] at h ⊢
      have n := FrameLimit.digits64 h
      have fixedBytes : bytes (Rendering.secondCount (some 0)).text ≤ 28 := by
        simp only [Rendering.secondCount, Rendering.join, cat, fixed, number, bytes_append,
          literal_bytes, dec, Nat.toDigits_zero]
        decide +kernel
      simp only [Rendering.secondCount, Rendering.join, cat, fixed, number, bytes_append] at fixedBytes ⊢
      omega
  have c : bytes (dec s.cap) ≤ 20 := FrameLimit.digits64 (native_word cfg.cap)
  have d : bytes (dec s.timeout) ≤ 20 := FrameLimit.digits64 (native_word cfg.deadline)
  have a : bytes (assumptions.emit s) ≤ 512 :=
    json_assumptions s (native_word cfg.cap) (native_word cfg.deadline) (native_word cfg.repeatLimit)
  have alphabetWidth (mode : Bool) : bytes (alphabet.emit mode) ≤ 32 := by
    cases mode <;> decide +kernel
  have fields := FrameLimit.descriptive_fields (.empty "") FrameLimit.blank
  have fixedBytes :
      bytes Rendering.lead.text + bytes (lit "\n  \"verdict\": ") +
      bytes (Rendering.witnessFields FrameLimit.blank).text +
      bytes (lit "\n  \"diagnostic\": {\n    \"id\": ") + bytes (lit "\n    \"message\": ") +
      bytes (lit "\n") + bytes (lit "  \"statistics\": {\n    \"left_nfa_states\": ") +
      3 * bytes [','] + bytes (visits.emit FrameLimit.blank.nodes) +
      bytes (moves.emit FrameLimit.blank.transitions) +
      bytes (lit "\n    \"max_product_states\": ") + bytes (lit "\n    \"timeout_ms\": ") +
      bytes (times.emit FrameLimit.zero) + bytes (lit "\n      ") + bytes (lit "") ≤ 768 := by
    simp only [Rendering.lead, Rendering.witnessFields, FrameLimit.blank, FrameLimit.zero,
      visits, moves, times, parsing, building, backTime, extraction, validation, pair, via, wrap,
      commaNat, numeric, fixed, bytes_append, literal_bytes, List.append_nil, dec, Nat.toDigits_zero]
    decide +kernel
  have mode := alphabetWidth s.ascii
  change FrameLimit.size (Rendering.prefixJSON (.empty "") s b FrameLimit.blank FrameLimit.zero).text ≤ 2048
  simp only [FrameLimit.size_eq, Rendering.prefixJSON, Rendering.join, cat, bytes_append,
    leftCount, wrap, commaNat, numeric, copied, pair, limits, maxStates, timeoutMs, List.append_nil, fixed]
  omega

private theorem json_limit (cfg : NativeConfig) (b : Prepared)
    (width : stateCount b.query ≤ wordMax) (small : cfg.cap.toNat ≤ 2^20) :
    FrameLimit.jsonLimit (Rendering.settings cfg.policy cfg.cap.toNat cfg.deadline.toNat) b
      (WitnessReplay.allowance cfg.cap.toNat) ≤ frameBound cfg.cap.toNat := by
  have head := json_prefix cfg b width
  have digits : (dec (WitnessReplay.allowance cfg.cap.toNat)).length ≤ 20 := by
    rw [← decimal_bytes]
    apply FrameLimit.digits64
    unfold WitnessReplay.allowance wordMax
    omega
  have suffix (d : Bool) : FrameLimit.size (marker rendering) + FrameLimit.size gap +
      FrameLimit.size (marker total) + FrameLimit.size ('
' :: ending.emit d) ≤ 512 := by
    cases d <;> decide +kernel
  have template : FrameLimit.witnessTemplate ≤ 128 := by
    simp only [FrameLimit.witnessTemplate, FrameLimit.size_eq, Rendering.witnessFields,
      Rendering.join, FrameLimit.blank, Option.map_none, Option.getD_none, cat, fixed, number,
      stringField, bytes_append, literal_bytes, String.length_empty, dec, Nat.toDigits_zero]
    decide +kernel
  have h := suffix cfg.policy.dotMatchesNewline
  unfold FrameLimit.jsonLimit FrameLimit.prefixLimit FrameLimit.witnessLimit frameBound
  simp only [Rendering.settings] at head ⊢
  omega

theorem frame_limit (cfg : NativeConfig) (b : Prepared)
    (width : stateCount b.query ≤ 2 * 2^20) (small : cfg.cap.toNat ≤ 2^20) :
    FrameLimit.limit cfg.policy cfg.cap.toNat cfg.deadline.toNat b ≤ frameBound cfg.cap.toNat := by
  have w := width.trans (by decide : 2 * 2^20 ≤ wordMax)
  exact max_le (text_limit cfg b w) (json_limit cfg b w small)

theorem frame_bound (cfg : NativeConfig) (opts : Publication.Options) (x : Request)
    (b : Prepared) (r : RustNfaBackend.BackendReport) (width : stateCount b.query ≤ 2 * 2^20)
    (cap : cfg.cap.toNat ≤ 2^20) (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax)
    (word : QualifiedProcess.reportBytes r ≤ WitnessReplay.allowance cfg.cap.toNat)
    (time : Fits128 opts.phases opts.rendering) :
    (Publication.frame cfg.policy cfg.cap.toNat cfg.deadline.toNat opts x b r).size ≤
      frameBound cfg.cap.toNat :=
  (FrameLimit.sound _ _ _ _ _ _ _ nodes steps word time).trans (frame_limit cfg b width cap)

/-- Publication keeps the report while collecting text lines or editing and
writing the JSON frame. The primitive workspace is supplied by the host. -/
def publicationReserve (p : Resource.LiveStorage.Policy) (f : Fees) (cap : Nat) : Nat :=
  let n := frameBound cap
  OutputStorage.owned p f 13 (reportBound cap) +
    max (OutputStorage.collection p f 6 n + 2 * OutputStorage.string p f n +
      2 * OutputStorage.string p f 20 + 2 * OutputStorage.string p f n)
      (OutputStorage.patchCost p f n 361 361) + f.libraryHeap

theorem frame_le_publication (p : Resource.LiveStorage.Policy) (f : Fees) (cap : Nat) :
    frameBound cap ≤ publicationReserve p f cap := by
  have slots := OutputStorage.slots_enough p (frameBound cap)
  unfold publicationReserve OutputStorage.patchCost OutputStorage.string OutputStorage.block
  dsimp only
  omega

theorem frameBound_mono {a b : Nat} (le : a ≤ b) : frameBound a ≤ frameBound b :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 6
    (Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right le 1))) _

theorem publicationReserve_mono (p : Resource.LiveStorage.Policy) (f : Fees) {a b : Nat}
    (le : a ≤ b) : publicationReserve p f a ≤ publicationReserve p f b := by
  have size := frameBound_mono le
  have report : reportBound a ≤ reportBound b :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right le 1)) _
  have frame := Nat.mul_le_mul_left 2 (OutputStorage.string_mono p f size)
  refine Nat.add_le_add_right (Nat.add_le_add (OutputStorage.owned_mono p f le_rfl report)
    (max_le_max (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
      (OutputStorage.collection_mono p f le_rfl size) frame) _) frame) ?_)) _
  unfold OutputStorage.patchCost
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 (OutputStorage.string_mono p f size)) _) _

private theorem publicationReserve_fees (p : Resource.LiveStorage.Policy) {f g : Fees} {cap : Nat}
    (tax : OutputStorage.tax f ≤ OutputStorage.tax g) (library : f.libraryHeap ≤ g.libraryHeap) :
    publicationReserve p f cap ≤ publicationReserve p g cap := by
  unfold publicationReserve OutputStorage.owned OutputStorage.collection OutputStorage.strings
    OutputStorage.patchCost OutputStorage.string OutputStorage.block
  dsimp only
  exact Nat.add_le_add (Nat.add_le_add (by omega) (max_le_max (by omega) (by omega))) library

theorem publicationReserve_native_lt {f : Fees} {cap : Nat}
    (tax : OutputStorage.tax f ≤ OutputStorage.tax OutputStorage.fees)
    (library : f.libraryHeap ≤ OutputStorage.fees.libraryHeap) (small : cap ≤ 2^20) :
    publicationReserve NativeStorage.policy f cap < 2^60 :=
  (publicationReserve_fees _ tax library).trans_lt
    ((publicationReserve_mono _ _ small).trans_lt (by decide +kernel))

theorem publication_width {cap : Nat} (small : cap ≤ 2^20) :
    publicationReserve NativeStorage.policy OutputStorage.fees cap < 2^60 :=
  publicationReserve_native_lt le_rfl le_rfl small

/-- The transport may supplement the primitive allowance with the parser's
allocator charge. Its workspace ceiling is separate from the block tariff. -/
theorem publication_width_with_workspace {f : Fees} {cap : Nat}
    (tariff : OutputStorage.tax f ≤ OutputStorage.tax OutputStorage.fees)
    (workspace : f.libraryHeap < 2^59) (slots : cap ≤ 2^20) :
    publicationReserve NativeStorage.policy f cap < 2^60 := by
  have buffers : publicationReserve NativeStorage.policy {f with libraryHeap := 0} cap < 2^59 :=
    (publicationReserve_fees NativeStorage.policy (f := {f with libraryHeap := 0})
      (g := OutputStorage.fees) tariff (Nat.zero_le _)).trans_lt
      ((publicationReserve_mono NativeStorage.policy OutputStorage.fees slots).trans_lt
        (show publicationReserve NativeStorage.policy OutputStorage.fees (2^20) < 2^59 by decide +kernel))
  have eq : publicationReserve NativeStorage.policy f cap =
      publicationReserve NativeStorage.policy {f with libraryHeap := 0} cap + f.libraryHeap := by
    unfold publicationReserve
    simp only [Nat.add_zero]
    rfl
  omega

private theorem extra_le (p : Resource.LiveStorage.Policy) (f : Fees) (b : Prepared) {actual bound : Nat}
    (size : actual ≤ bound) (right : OutputStorage.rightSize b ≤ 20) :
    OutputStorage.extra p f b actual ≤
      max (OutputStorage.collection p f 6 bound + 2 * OutputStorage.string p f bound +
        2 * OutputStorage.string p f 20 + 2 * OutputStorage.string p f bound)
        (OutputStorage.patchCost p f bound 361 361) := by
  have frame := OutputStorage.string_mono p f size
  have number := OutputStorage.string_mono p f right
  apply max_le_max
  · unfold OutputStorage.textCost
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (OutputStorage.collection_mono p f le_rfl size) (Nat.mul_le_mul_left _ frame))
      (Nat.mul_le_mul_left _ number)) (Nat.mul_le_mul_left _ frame)
  · unfold OutputStorage.patchCost
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ frame) _) _

def outputCharge (cfg : NativeConfig) (f : Fees) (b : Prepared) : Nat :=
  OutputStorage.owned NativeStorage.policy f 13
    (OutputStorage.reportLimit (Rendering.settings cfg.policy cfg.cap.toNat cfg.deadline.toNat)
      (WitnessReplay.allowance cfg.cap.toNat)) +
  OutputStorage.extra NativeStorage.policy f b (FrameLimit.limit cfg.policy cfg.cap.toNat cfg.deadline.toNat b) +
  f.libraryHeap

theorem outputCharge_le (cfg : NativeConfig) (f : Fees) (b : Prepared)
    (width : stateCount b.query ≤ 2 * 2^20) (cap : cfg.cap.toNat ≤ 2^20) :
    outputCharge cfg f b ≤ publicationReserve NativeStorage.policy f cfg.cap.toNat :=
  Nat.add_le_add_right (Nat.add_le_add
    (OutputStorage.owned_mono _ _ le_rfl (report_limit cfg))
    (extra_le _ _ b (frame_limit cfg b width cap)
      (right_digits b (width.trans (by decide))))) _

/-- This lease charges the actual report owner and the active renderer cut.
The old and new buffers remain live where the publication model permits it. -/
theorem output_lease_le (cfg : NativeConfig) (f : Fees) (b : Prepared)
    (opts : Publication.Options) (x : Request) (r : RustNfaBackend.BackendReport)
    {old : Nat} {event : OutputStorage.Event} {buffers : List Nat}
    (aligned : 0 < f.alignment) (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax)
    (word : QualifiedProcess.reportBytes r ≤ WitnessReplay.allowance cfg.cap.toNat)
    (initial : Fits128 opts.phases old) (time : Fits128 opts.phases opts.rendering)
    (active : OutputStorage.At cfg.policy cfg.cap.toNat cfg.deadline.toNat opts x b r old event)
    (lease : OutputStorage.Lease NativeStorage.policy
      (OutputStorage.reportCells (Rendering.settings cfg.policy cfg.cap.toNat cfg.deadline.toNat) x r ++
        event.cells b (FrameLimit.limit cfg.policy cfg.cap.toNat cfg.deadline.toNat b)) buffers) :
    (buffers.map (OutputStorage.charged f)).sum + f.libraryHeap ≤ outputCharge cfg f b ∧
      OutputStorage.stackCost f event.frames ≤ OutputStorage.stackNeed f := by
  obtain ⟨eventCost,depth⟩ := OutputStorage.event_bound NativeStorage.policy f nodes steps word
    initial time active
  obtain ⟨count,report⟩ := OutputStorage.report_bound
    (Rendering.settings cfg.policy cfg.cap.toNat cfg.deadline.toNat) x r word
  have bill := OutputStorage.lease_cost (f := f) aligned lease
  rw [OutputStorage.bill_append, OutputStorage.report_bill, OutputStorage.event_bill] at bill
  have cost := OutputStorage.owned_mono NativeStorage.policy f count report
  exact ⟨Nat.add_le_add_right (bill.trans (Nat.add_le_add cost eventCost)) _,
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right f.frame depth) _) _) _) _⟩

theorem publication_surcharge_le (ctx : Canonical.Context) (f : Fees) (b : Prepared)
    (width : stateCount b.query ≤ 2 * 2^20) (cap : ctx.cfg.cap.toNat ≤ 2^20) :
    PhaseBudget.surcharge ctx f b ≤ publicationReserve NativeStorage.policy f ctx.cfg.cap.toNat :=
  outputCharge_le ctx.cfg f b width cap

/-- The retained ASTs and the two full-width arenas remain owned after
construction. The affine graph bound includes both minimum allocations. -/
def cliRetainedBound (bytes states : Nat) : Nat :=
  builderTreesBytes bytes + (graphBytes states + graphBytes 0)

theorem cli_retained_le {rs : RustNfaArena.Resources} {q : QueryInput} {bytes : Nat}
    (word : rs.wordMax = wordMax) (trees : FrontendStorage.ast q ≤ builderTreesBytes bytes) :
    FrontendStorage.retained rs q ≤ cliRetainedBound bytes (leftStates q + rightStates q) := by
  apply Nat.add_le_add trees
  cases q with
  | single a =>
    have h : FrontendStorage.graphs rs (.single a) ≤ graphBytes (leftStates (.single a)) :=
      plannedBytes_le (by rw [word]; rfl)
    simpa only [rightStates, Nat.add_zero] using h.trans (Nat.le_add_right _ _)
  | paired kind a d =>
    have hl : Build.plannedBytes rs (FrontendStorage.tree a) ≤ graphBytes (leftStates (.paired kind a d)) :=
      plannedBytes_le (by rw [word]; rfl)
    have hr : Build.plannedBytes rs (FrontendStorage.tree d) ≤ graphBytes (rightStates (.paired kind a d)) :=
      plannedBytes_le (by rw [word]; rfl)
    apply (Nat.add_le_add hl hr).trans
    simp only [graphBytes_eq, Nat.mul_add]
    omega

/-- The search lease includes one header per actual backing block. At most
two subset columns and one moving table appear at a cut. -/
def serviceWorker (p : Resource.LiveStorage.Policy) (f : Fees) (bytes states cap : Nat) : Nat :=
  OutputStorage.prior f (cliRetainedBound bytes states) +
    searchBound p states cap + (4 * cap + 30) * OutputStorage.tax f

theorem cliRetainedBound_mono {b b' s s' : Nat} (input : b ≤ b') (width : s ≤ s') :
    cliRetainedBound b s ≤ cliRetainedBound b' s' := by
  simp only [cliRetainedBound, builderTreesBytes_eq, graphBytes_eq]
  omega

theorem resident_search_le_serviceWorker (p : Resource.LiveStorage.Policy) (f : Fees)
    (bytes l r cap : Nat) :
    builderTreesBytes bytes + (graphBytes l + graphBytes r) + searchBound p (l + r) cap ≤
      serviceWorker p f bytes (l + r) cap := by
  have retained : builderTreesBytes bytes + (graphBytes l + graphBytes r) =
      cliRetainedBound bytes (l + r) := by
    simp only [cliRetainedBound, graphBytes_eq, Nat.mul_add]
    omega
  rw [retained]
  simp only [serviceWorker, OutputStorage.prior, Nat.mul_add, Nat.mul_one]
  omega

theorem serviceWorker_width {f : Fees} {bytes states cap : Nat}
    (tariff : OutputStorage.tax f ≤ OutputStorage.tax OutputStorage.fees)
    (input : bytes ≤ 2 * 2^20) (width : states ≤ 2 * 2^20) (slots : cap ≤ 2^20) :
    serviceWorker NativeStorage.policy f bytes states cap < 2^60 := by
  have retained := Nat.mul_le_mul (cliRetainedBound_mono input width)
    (Nat.add_le_add_left tariff 1)
  have worker := searchBound_mono NativeStorage.policy width slots
  have overhead := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 4 slots) 30) tariff
  have upper := Nat.add_le_add (Nat.add_le_add retained worker) overhead
  exact upper.trans_lt (show serviceWorker NativeStorage.policy OutputStorage.fees
    (2 * 2^20) (2 * 2^20) (2^20) < 2^60 by decide +kernel)

theorem cli_worker_reserve_le {rs : RustNfaArena.Resources} {f : Fees} {q : QueryInput} {b : Prepared}
    {bytes states cap : Nat} (align : 0 < f.alignment) (packed : prepare rs q = some b)
    (resident : FrontendStorage.resident q b ≤ cliRetainedBound bytes states)
    (width : stateCount b.query ≤ states) :
    SearchBlocks.reserve f q b.query cap ≤ serviceWorker NativeStorage.policy f bytes states cap := by
  have front := OutputStorage.prior_bound f align _ (PhaseBudget.live_facts _).1
    ((WalkBudget.retained_exact q b).le.trans resident)
  have slots : SearchBlocks.blockLimit b.query cap ≤ 4 * cap + 30 := by
    cases b.query <;> simp only [SearchBlocks.blockLimit, SearchBlocks.arity] <;> omega
  have search := (search_le_prepared NativeStorage.policy cap packed).trans
    (searchBound_mono _ width le_rfl)
  have tax := Nat.mul_le_mul_right (OutputStorage.tax f) ((Nat.min_le_right (SearchStorage.peak NativeStorage.policy b.query cap) _).trans slots)
  unfold SearchBlocks.reserve PhaseBudget.inherited serviceWorker
  change WalkBudget.retained f q b.query ≤ _ at front
  have sum := Nat.add_le_add front (Nat.add_le_add search tax)
  simpa only [Nat.add_assoc] using sum

open HeaderRoute (Launch)
open BudgetedHeaders (Limit)
open MeteredRoute (Price)
open RouteEnvelope (env)

theorem joined_publication_le (pin : Canonical.Capture) (a : Limit) (l : Launch) (p : Price)
    (width : stateCount p.graphs.query ≤ 2 * 2^20)
    (cap : (env pin l.route).cfg.cap.toNat ≤ 2^20) :
    JoinedBlocks.publication pin a l p ≤
      publicationReserve NativeStorage.policy (JoinedBlocks.limit pin a l).fees
        (env pin l.route).cfg.cap.toNat :=
  publication_surcharge_le _ _ _ width cap

/-- Transport the byte reserve through the metered receipt model. The
construction estimate and optional config header have their own budgets.
The adjusted CLI tariff includes the parser's metadata allowance. -/
theorem joined_peak (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price)
    {rs : RustNfaArena.Resources} {bytes states build service : Nat}
    (packed : prepare rs p.input = some p.graphs)
    (resident : FrontendStorage.resident p.input p.graphs ≤ cliRetainedBound bytes states)
    (width : stateCount p.graphs.query ≤ states) (widthLimit : states ≤ 2 * 2^20)
    (cap : (env pin l.route).cfg.cap.toNat ≤ 2^20) (align : 0 < a.fees.alignment)
    (constructed : p.build.total ≤ build) (retainedHeader : MeteredRoute.carry early a l ≤ service) :
    (CommandBudget.need pin early a l p).heap ≤
      service + max build
        (serviceWorker NativeStorage.policy (JoinedBlocks.limit pin a l).fees bytes states (env pin l.route).cfg.cap.toNat +
        publicationReserve NativeStorage.policy (JoinedBlocks.limit pin a l).fees
          (env pin l.route).cfg.cap.toNat) :=
  Nat.add_le_add retainedHeader (max_le_max constructed (Nat.add_le_add
    (cli_worker_reserve_le align packed resident width)
    (joined_publication_le pin a l p (width.trans widthLimit) cap)))

private theorem model_ast_le {cfg : NativeConfig} {x : Request} {q : QueryInput}
    (parsed : RelationModel.parse cfg.policy x = .ok q) :
    FrontendStorage.ast q ≤ builderTreesBytes (inputBytes x) := by
  cases x with
  | empty text =>
    cases h : RustParserAnchors.checkedWhole cfg.policy text with
    | error error => simp [RelationModel.parse,h] at parsed
    | ok tree =>
      have run := (model_parse_operand cfg text tree).mpr h
      simp [RelationModel.parse,h] at parsed
      subst q
      exact builder_tree_bytes run
  | pair kind left right =>
    cases hl : RustParserAnchors.checkedWhole cfg.policy left with
    | error error => simp [RelationModel.parse,hl] at parsed
    | ok a =>
      cases hr : RustParserAnchors.checkedWhole cfg.policy right with
      | error error => simp [RelationModel.parse,hl,hr] at parsed
      | ok b =>
        have first := (model_parse_operand cfg left a).mpr hl
        have second := (model_parse_operand cfg right b).mpr hr
        simp [RelationModel.parse,hl,hr] at parsed
        subst q
        exact builder_trees_bytes first second

private theorem command_compiled_count {rs : RustNfaArena.Resources} {expr : RustAstAdapter.Expr}
    {g : RustNfaBackend.Compiled} (word : rs.wordMax = wordMax)
    (ran : RegexAbsenceCertificate.compileOperand rs expr = some g) :
    g.nfa.states.length = RustNfaCompile.stateCost wordMax expr := by
  unfold RegexAbsenceCertificate.compileOperand at ran
  split at ran
  next accepted =>
    obtain ⟨nfa, built, wf, states, _, _⟩ := RustNfaCompile.from_expr_contract rs expr
      ((RustPublicInput.check_direct_ast_exact _ _).mp accepted.1) accepted.2
    have checked := (RustNfaArena.checkNfa_iff rs nfa).mpr wf
    simp only [RustNfaBackend.compile, built, Bind.bind, Option.bind_some, checked, ↓reduceDIte] at ran
    obtain rfl := Option.some.inj ran.symm
    simpa only [word] using states
  · contradiction

private theorem command_state_count {rs : RustNfaArena.Resources} {q : QueryInput} {b : Prepared}
    (word : rs.wordMax = wordMax) (built : prepare rs q = some b) :
    stateCount b.query = leftStates q + rightStates q := by
  cases q with
  | single a =>
    obtain ⟨g,ran,eq⟩ := Option.bind_eq_some_iff.mp built
    obtain rfl := Option.some.inj eq.symm
    exact command_compiled_count word ran
  | paired kind a d =>
    obtain ⟨g,left,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨h,right,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj eq.symm
    exact congrArg₂ Nat.add (command_compiled_count word left) (command_compiled_count word right)

theorem quote_storage {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {a : Limit} {l : Launch} {p : Price} (quoted : FrontendBlocks.quote pg l a.fees = some p) :
    let bytes := inputBytes l.route.val.fields.request
    let states := leftStates p.input + rightStates p.input
    prepare (FrontendStorage.reserve p.input) p.input = some p.graphs ∧
      stateCount p.graphs.query = states ∧
      FrontendStorage.resident p.input p.graphs ≤ cliRetainedBound bytes states := by
  have price : MeteredRoute.quote pg l (JoinedBlocks.limit pin a l).fees = some p := quoted
  have plan := (MeteredRoute.quote_iff.mp price).1
  obtain ⟨parsed,built,_,covered,_⟩ := QualifiedProcess.prepared (BudgetedOutput.ready plan)
  have machine : (FrontendStorage.reserve p.input).wordMax = wordMax := by cases p.input <;> rfl
  exact ⟨built,command_state_count machine built,covered.live.trans
    (cli_retained_le machine (model_ast_le (cfg := (env pin l.route).cfg) parsed))⟩

/-- The CLI heap envelope uses the quoted construction demand and the
configured header lease alongside dimension-based search and publication. -/
def cliHeap (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price) : Nat :=
  let cap := (env pin l.route).cfg.cap.toNat
  let f := (JoinedBlocks.limit pin a l).fees
  let bytes := inputBytes l.route.val.fields.request
  let states := leftStates p.input + rightStates p.input
  MeteredRoute.carry early a l + max p.build.total
    (serviceWorker NativeStorage.policy f bytes states cap + publicationReserve NativeStorage.policy f cap)

theorem quoted_peak {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {a : Limit} {l : Launch} {p : Price} (early : Bool)
    (price : FrontendBlocks.quote pg l a.fees = some p) (align : 0 < a.fees.alignment)
    (width : leftStates p.input + rightStates p.input ≤ 2 * 2^20)
    (cap : (env pin l.route).cfg.cap.toNat ≤ 2^20) :
    (CommandBudget.need pin early a l p).heap ≤ cliHeap pin early a l p := by
  obtain ⟨prepared,count,resident⟩ := quote_storage price
  exact joined_peak pin early a l p prepared resident count.le width cap align le_rfl le_rfl

/-- The frontend price, checked by JoinedBlocks before replay, already
includes parser metadata and builder relocation. The combined signed
width further requires the recorded header and adjusted service tariffs. -/
theorem cli_heap_width (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price)
    (allowed : JoinedBlocks.permits pin early a l p = true)
    (input : inputBytes l.route.val.fields.request ≤ 2 * 2^20)
    (width : leftStates p.input + rightStates p.input ≤ 2 * 2^20)
    (cap : (env pin l.route).cfg.cap.toNat ≤ 2^20)
    (tariff : OutputStorage.tax (JoinedBlocks.limit pin a l).fees ≤ OutputStorage.tax OutputStorage.fees)
    (workspace : (JoinedBlocks.limit pin a l).fees.libraryHeap < 2^59)
    (header : MeteredRoute.carry early a l < 2^60) :
    cliHeap pin early a l p < 2^63 := by
  have worker := serviceWorker_width tariff input width cap
  have output := publication_width_with_workspace tariff workspace cap
  obtain ⟨_,_,_,_,_,heap,heapWidth,_,_⟩ := JoinedBlocks.permits_iff.mp allowed
  unfold JoinedBlocks.heapNeed at heap
  unfold cliHeap
  dsimp only
  omega

open DiagnosticRoute (BinaryReads)
open PairedReceipt (Pair)

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {svc : Startup.Services} {files : BinaryReads J} {args : List String}
  {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {io : Emit.Service}
  {raw : List ClockSites.Reading} {opt : Option ByteArray} {claim : Delivery.Seen}
  {target : String} {a : Limit} {lim : RelationEvidence.Schema.Limits} {ans : Pair}
  {early : Bool} {ordinary : List String} {l : Launch} {p : Price}

/-- An accepted receipt survives at the derived heap envelope. The same
receipt determines the exact minimum and refuses insufficient replacements. -/
theorem command_peak_replay (program : CharsetRelation.Program pg)
    (ok : CommandTranscript.recover program target a lim svc files args fs fmt io raw opt =
      some (claim,.report ans))
    (screen : CommandStart.run program.base.base.route svc files args fs fmt io =
      some (.proceed ordinary early))
    (prepared : CharsetRelation.preflight program target early a InlineFlags.reference ordinary fs fmt =
      some (l,p))
    (price : FrontendBlocks.quote pg l a.fees = some p) (align : 0 < a.fees.alignment)
    (width : leftStates p.input + rightStates p.input ≤ 2 * 2^20)
    (cap : (env pin l.route).cfg.cap.toNat ≤ 2^20)
    (signed : cliHeap pin early a l p < 2^63) :
    let n := CommandBudget.need pin early a l p
    CommandTranscript.recover program target (CommandBudget.resize a (cliHeap pin early a l p) n.stack)
      lim svc files args fs fmt io raw opt = some (claim,.report ans) ∧
    CommandTranscript.recover program target (CommandBudget.resize a n.heap n.stack)
      lim svc files args fs fmt io raw opt = some (claim,.report ans) ∧
    ∀ h k, h < n.heap ∨ k < n.stack ∨ 2^63 ≤ h ∨ 2^63 ≤ k →
      CommandTranscript.recover program target (CommandBudget.resize a h k)
        lim svc files args fs fmt io raw opt = none := by
  let n := CommandBudget.need pin early a l p
  have quoted : CommandBudget.quote program target a svc files args fs fmt io = some n := by
    simp [CommandBudget.quote,screen,prepared,n]
  have least := CommandBudget.exact_minimum program ok quoted
  obtain ⟨req,reported,lawful,replay⟩ := CommandBudget.report_budget program ok
  have eq : req = n := Option.some.inj (reported.symm.trans quoted)
  subst req
  have stack : n.stack < 2^63 := (decide_eq_true_eq.mp lawful).2.2.2
  have fit : CommandBudget.fits n (cliHeap pin early a l p) n.stack = true :=
    decide_eq_true ⟨quoted_peak early price align width cap,signed,le_rfl,stack⟩
  exact ⟨by rw [replay,fit]; rfl,least⟩

/-- Signed-width replay on the CLI relation path, with the application
receipt itself supplying the checked frontend price and permissions. -/
theorem command_peak_checked (program : CharsetRelation.Program pg)
    (ok : CommandTranscript.recover program target a lim svc files args fs fmt io raw opt =
      some (claim,.report ans))
    (screen : CommandStart.run program.base.base.route svc files args fs fmt io =
      some (.proceed ordinary early))
    (prepared : CharsetRelation.preflight program target early a InlineFlags.reference ordinary fs fmt =
      some (l,p))
    (input : inputBytes l.route.val.fields.request ≤ 2 * 2^20)
    (width : leftStates p.input + rightStates p.input ≤ 2 * 2^20)
    (cap : (env pin l.route).cfg.cap.toNat ≤ 2^20)
    (tariff : OutputStorage.tax a.fees ≤ OutputStorage.tax OutputStorage.fees)
    (workspace : (JoinedBlocks.limit pin a l).fees.libraryHeap < 2^59)
    (header : MeteredRoute.carry early a l < 2^60) :
    let n := CommandBudget.need pin early a l p
    cliHeap pin early a l p < 2^63 ∧
    CommandTranscript.recover program target (CommandBudget.resize a (cliHeap pin early a l p) n.stack)
      lim svc files args fs fmt io raw opt = some (claim,.report ans) := by
  obtain ⟨_,ordinary',early',file,started,saved,checked⟩ := (CommandReceipt.report_iff program).mp
    ((CommandTranscript.recover_iff program).mp ok)
  subst opt
  obtain ⟨argsEq,earlyEq⟩ := CommandStart.Step.proceed.inj (Option.some.inj (started.symm.trans screen))
  subst ordinary'
  subst early'
  obtain ⟨launch,price,route,_,allowed,_⟩ := (InterruptedProcess.device_iff program).mp checked
  obtain ⟨launchEq,priceEq⟩ := Prod.mk.inj (Option.some.inj (route.symm.trans prepared))
  subst launch
  subst price
  have original := (CharsetRelation.preflight_exact program).symm.trans prepared
  have opened := (VerifiedRoute.preflight_iff program.base).mp original
  have quoted : FrontendBlocks.quote pg l a.fees = some p :=
    ((IntegratedRoute.preflight_iff program.base.base.route).mp opened).2.2
  have signed := cli_heap_width pin early a l p allowed input width cap tariff workspace header
  exact ⟨signed,(command_peak_replay program ok screen prepared quoted
    (JoinedBlocks.rooms allowed).aligned width cap signed).1⟩

end RegexRel.SourceRelation.Checked.Peak
