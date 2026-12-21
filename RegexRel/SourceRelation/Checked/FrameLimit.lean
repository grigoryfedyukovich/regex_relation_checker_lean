module

public import RegexRel.SourceRelation.Checked.QualifiedProcess
public import RegexRel.MatchRelA4TextCapacity

/-! Pre-search bounds on the UTF-8 relation frame. Header bytes and graph
statistics are charged using the original settings and the prepared graphs.
The report used to measure punctuation below has no witness and only zero
counters. It is fixed, independent of the search. Counter digits, optional
fields, escaped witness data and checked phase digits get separate reserves.
No bound on physical allocator or system service consumption is inferred. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.FrameLimit

open RegexAbsenceCertificate (Prepared)
open RelationModel (Request)
open RustNfaBackend (BackendReport)
open RustSearchFound (RelationTag)
open MatchJSON
open MatchRelG3CliEndpoint (wordMax)
open MatchRelA4OutputCapacity (bytes bytes_append decimal_width quoted_capacity
  utf_bytes decimal_bytes timing_byte_bound)
open MatchRelA4TextCapacity (literal_bytes word_digits)
open QualifiedProcess (reportBytes)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def size (text : Text) := (String.ofList text).utf8ByteSize

theorem size_eq (text : Text) : size text = bytes text := by
  rw [← utf_bytes, MatchCLI.utf, String.size_toByteArray]
  rfl

theorem decimal_mono {n m : Nat} (h : n ≤ m) :
    bytes (dec n) ≤ (dec m).length := by
  have pos : 0 < (dec m).length := Nat.length_toDigits_pos
  rw [decimal_bytes]
  apply (decimal_length n _ pos).mpr
  exact h.trans_lt ((decimal_length m _ pos).mp le_rfl)

theorem digits64 {n : Nat} (width : n ≤ wordMax) : bytes (dec n) ≤ 20 :=
  word_digits n (width.trans_lt (by decide : wordMax < 2^64))

theorem natural64 {n : Nat} (width : n ≤ wordMax) : (toString n).utf8ByteSize ≤ 20 := by
  rw [← literal_bytes, decimal_text]
  exact digits64 width

theorem verdict_bytes (v : Option Bool) : (Rendering.verdict v).utf8ByteSize ≤ 7 := by
  rcases v with _ | (_|_) <;> decide +kernel

theorem command_bytes (x : Request) : (Rendering.name x).utf8ByteSize ≤ 10 := by
  rcases x with _ | ⟨(_|_|_),_,_⟩ <;> simp only [Rendering.name] <;> decide +kernel

theorem relation_bytes (t : Option RelationTag) :
    ((t.map Rendering.tagName).getD "counterexample").utf8ByteSize ≤ 14 := by
  rcases t with _ | (_|_|_|_) <;> decide +kernel

theorem label_bytes (x : Request) (t : Option RelationTag) :
    (Rendering.witnessLine x t).utf8ByteSize ≤ 41 := by
  rcases x with _ | ⟨(_|_|_),_,_⟩ <;>
    rcases t with _ | (_|_|_|_) <;> simp only [Rendering.witnessLine] <;> decide +kernel

theorem diagnostic_bytes (x : Request) (r : BackendReport) :
    (Rendering.diagnostic x r).1.utf8ByteSize + (Rendering.diagnostic x r).2.utf8ByteSize ≤ 80 := by
  rcases r with ⟨(_|_|_),_,(_|_),_,_,_⟩ <;>
    rcases x with _ | ⟨(_|_|_),_,_⟩ <;> simp only [Rendering.diagnostic] <;> decide +kernel

def blank : BackendReport := ⟨.decided, none, none, none, 0, 0⟩

def zero : Phases := ⟨0,0,0,0,0⟩

/-- Space for compact or detailed text, including the last marker patch.
The reserve is independent of both the verdict and the mode. -/
def textLimit (s : Settings) (b : Prepared) (w : Nat) :=
  size (Rendering.statistics s b blank) + 6 * w + 541

theorem statistics_bound (s : Settings) (b : Prepared) (r : BackendReport)
    (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax) :
    bytes (Rendering.statistics s b r) ≤ size (Rendering.statistics s b blank) + 38 := by
  have a := natural64 nodes
  have c := natural64 steps
  have fixed : (toString (0 : Nat)).utf8ByteSize = 1 := by
    rw [← literal_bytes, decimal_text, decimal_bytes, dec, Nat.toDigits_zero]
    rfl
  simp only [size_eq, Rendering.statistics, literal_bytes, String.utf8ByteSize_append, blank, fixed]
  omega

theorem heading_bound (x : Request) (r : BackendReport) :
    bytes (Rendering.heading x r) ≤ 6 * reportBytes r + 141 := by
  have v := verdict_bytes r.verdict
  have l := label_bytes x r.relation
  have d := diagnostic_bytes x r
  have nl : bytes ['\n'] = 1 := by decide +kernel
  have eh : ("reason: " : String).utf8ByteSize = 8 := by decide +kernel
  have en : ("\n" : String).utf8ByteSize = 1 := by decide +kernel
  have empty : bytes [] = 0 := rfl
  have esc := quoted_capacity (r.witness.getD "")
  cases h : r.witness <;> cases hv : r.verdict.isNone <;>
    simp only [Rendering.heading,reportBytes,h,hv,Bool.false_eq_true,↓reduceIte,Option.getD_some,
      bytes_append, literal_bytes, String.utf8ByteSize_append, nl, eh, en, empty] at esc ⊢ <;> omega

/-- A witness may contain the marker even when compact mode has no footer.
Such a hit replaces exactly the last 24-byte marker. -/
theorem last_patch (t : Phases) (ms : Nat) (draft : Text) (time : Fits128 t ms) :
    bytes (MatchText.finishText t ms draft) ≤ bytes draft + 337 := by
  have width := timing_byte_bound t ms time
  cases h : MatchText.locate MatchText.slot draft with
  | none =>
    rw [MatchText.finishText, MatchText.replaceLast, h]
    exact Nat.le_add_right _ _
  | some pair =>
    obtain ⟨a,tail⟩ := pair
    have eq := MatchText.byte_balance (MatchText.last_edit MatchText.slot_ne h (MatchText.timing t ms))
    change bytes (MatchText.finishText t ms draft) + bytes MatchText.slot =
      bytes draft + bytes (MatchText.timing t ms) at eq
    have marker : bytes MatchText.slot = 24 := by decide +kernel
    omega

theorem text_bound (s : Settings) (b : Prepared) (x : Request) (r : BackendReport)
    (stats : Bool) (t : Phases) (ms w : Nat)
    (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax)
    (word : reportBytes r ≤ w) (time : Fits128 t ms) :
    bytes (Rendering.text x s b r stats t ms) ≤ textLimit s b w := by
  have title := heading_bound x r
  have count := statistics_bound s b r nodes steps
  have marker : bytes MatchText.slot = 24 := by decide +kernel
  have nl : bytes ['\n'] = 1 := by decide +kernel
  unfold textLimit Rendering.text
  apply (last_patch _ _ _ time).trans
  split
  · simp only [bytes_append]
    omega
  · omega

theorem field_bound (s : String) : bytes (stringField s).text ≤ 6 * s.utf8ByteSize + 3 := by
  change bytes (quoted s ++ [',']) ≤ _
  rw [bytes_append, show bytes [','] = 1 by decide +kernel]
  have h := quoted_capacity s
  omega

theorem descriptive_fields (x : Request) (r : BackendReport) :
    bytes (stringField (Rendering.name x)).text +
    bytes (stringField (Rendering.verdict r.verdict)).text +
    bytes (stringField (Rendering.diagnostic x r).1).text +
    bytes (stringField (Rendering.diagnostic x r).2).text ≤ 594 := by
  have hn := command_bytes x
  have hv := verdict_bytes r.verdict
  have hd := diagnostic_bytes x r
  have a := field_bound (Rendering.name x)
  have b := field_bound (Rendering.verdict r.verdict)
  have c := field_bound (Rendering.diagnostic x r).1
  have d := field_bound (Rendering.diagnostic x r).2
  omega

/-- This fixed fragment pays for the witness record's punctuation. It
also includes a default tag, a pair of empty quotes and one digit. -/
def witnessTemplate := size (Rendering.witnessFields {blank with witness := some ""}).text

def witnessLimit (w : Nat) := witnessTemplate + 6 * w + (dec w).length + 90

theorem witness_digits {s : String} {w : Nat} (bound : s.utf8ByteSize ≤ w) :
    bytes (dec s.length) ≤ (dec w).length := by
  have length := SourceMatch.Resource.scalar_slots_le_bytes s
  rw [SourceMatch.Resource.scalarSlots, String.length_toList] at length
  exact decimal_mono (length.trans bound)

theorem witness_bound (r : BackendReport) (w : Nat) (word : reportBytes r ≤ w) :
    bytes (Rendering.witnessFields r).text ≤ witnessLimit w := by
  rcases r with ⟨status, v, _|s, tag, nodes, steps⟩
  · exact Nat.zero_le _
  · change s.utf8ByteSize ≤ w at word
    have chars := witness_digits word
    have label := relation_bytes tag
    have escaped := field_bound s
    have relation := field_bound ((tag.map Rendering.tagName).getD "counterexample")
    simp only [Rendering.witnessFields, Rendering.join, cat, number,
      bytes_append, witnessLimit, witnessTemplate, size_eq, blank]
    omega

theorem counts_bound (r : BackendReport)
    (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax) :
    bytes (visits.emit r.nodes) + bytes (moves.emit r.transitions) ≤
      bytes (visits.emit 0) + bytes (moves.emit 0) + 38 := by
  have a := digits64 nodes
  have b := digits64 steps
  have z : bytes (dec 0) = 1 := by rw [decimal_bytes, dec, Nat.toDigits_zero]; rfl
  simp only [visits, moves, wrap, commaNat, numeric, bytes_append, z]
  omega

theorem phase_fields (p : Phases) (ms : Nat) (time : Fits128 p ms) :
    bytes (times.emit p) ≤ bytes (times.emit zero) + 190 := by
  unfold Fits128 sum at time
  have a := (decimal_width p.parse (by omega)).2
  have b := (decimal_width p.build (by omega)).2
  have c := (decimal_width p.backend (by omega)).2
  have d := (decimal_width p.extract (by omega)).2
  have e := (decimal_width p.validate (by omega)).2
  have z : bytes (dec 0) = 1 := by rw [decimal_bytes, dec, Nat.toDigits_zero]; rfl
  simp only [times, via, pair, parsing, building, backTime, extraction, validation,
      wrap, commaNat, numeric, bytes_append, zero, z]
  omega

/-- Across all four commands, the portion unrelated to the witness has
594 bytes reserved for escaped command and diagnostic fields, 38 extra
digits for counters and 190 extra digits for phase reads. The graph sizes
and settings are the actual ones, with no rounding to fixed widths. -/
def prefixLimit (s : Settings) (b : Prepared) (w : Nat) :=
  size (Rendering.prefixJSON (.empty "") s b blank zero).text + witnessLimit w + 822

theorem prefix_bound (s : Settings) (b : Prepared) (x : Request) (r : BackendReport)
    (t : Phases) (ms w : Nat)
    (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax)
    (word : reportBytes r ≤ w) (time : Fits128 t ms) :
    bytes (Rendering.prefixJSON x s b r t).text ≤ prefixLimit s b w := by
  have fields := descriptive_fields x r
  have wit := witness_bound r w word
  have counts := counts_bound r nodes steps
  have times := phase_fields t ms time
  simp only [prefixLimit, size_eq, Rendering.prefixJSON, Rendering.join, cat, bytes_append,
    show blank.nodes = 0 from rfl, show blank.transitions = 0 from rfl]
  omega

/-- Charge both numeric slots for a 39-digit maximum. This also applies
between the rendering update and the total update. -/
def jsonLimit (s : Settings) (b : Prepared) (w : Nat) :=
  prefixLimit s b w + size (marker rendering) + size gap + size (marker total) +
    size ('\n' :: ending.emit s.dotNewline) + 78

def assemble (x : Request) (s : Settings) (b : Prepared) (r : BackendReport)
    (t : Phases) (render elapsed : Nat) :=
  assembled (Rendering.prefixJSON x s b r t) render elapsed ('\n' :: ending.emit s.dotNewline)

theorem assembled_bound (s : Settings) (b : Prepared) (x : Request) (r : BackendReport)
    (t : Phases) (ms w : Nat)
    (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax)
    (word : reportBytes r ≤ w) (time : Fits128 t ms)
    (render elapsed : Nat) (hr : render < 2^128) (he : elapsed < 2^128) :
    bytes (assemble x s b r t render elapsed) ≤ jsonLimit s b w := by
  have before := prefix_bound s b x r t ms w nodes steps word time
  have width := (decimal_width _ hr).2
  have whole := (decimal_width _ he).2
  simp only [assemble,assembled,bytes_append,jsonLimit,size_eq]
  omega

theorem pretty_bound (s : Settings) (b : Prepared) (x : Request) (r : BackendReport)
    (t : Phases) (ms w : Nat)
    (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax)
    (word : reportBytes r ≤ w) (time : Fits128 t ms) :
    bytes (Rendering.prettyJSON x s b r t ms) ≤ jsonLimit s b w :=
  assembled_bound s b x r t ms w nodes steps word time ms (sum t ms)
    (partials t ms time).2.2.2.2 time

theorem patched_frames (s : Settings) (b : Prepared) (x : Request) (r : BackendReport)
    (t : Phases) (old ms w : Nat)
    (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax)
    (word : reportBytes r ≤ w) (initial : Fits128 t old) (time : Fits128 t ms) :
    let draft := Rendering.prettyJSON x s b r t old
    let mid := assemble x s b r t ms (sum t old)
    let final := Rendering.prettyJSON x s b r t ms
    replaceNumber rendering old ms draft = some mid ∧
    replaceNumber total (sum t old) (sum t ms) mid = some final ∧
    bytes draft ≤ jsonLimit s b w ∧ bytes mid ≤ jsonLimit s b w ∧
      bytes final ≤ jsonLimit s b w := by
  exact ⟨first_patch ..,second_patch ..,pretty_bound s b x r t old w nodes steps word initial,
    assembled_bound s b x r t ms w nodes steps word time ms (sum t old)
      (partials _ _ time).2.2.2.2 initial,
    pretty_bound s b x r t ms w nodes steps word time⟩

/-- Executable before the first worker poll. The input graphs and policy
determine all static fields. No command, output mode, answer, supplied
frame length or reading is needed to choose the joint allowance. -/
def limit (policy : RegexSourceLanguage.Policy) (cap deadline : Nat) (b : Prepared) :=
  let s := Rendering.settings policy cap deadline
  let w := WitnessReplay.allowance cap
  max (textLimit s b w) (jsonLimit s b w)

theorem sound (policy : RegexSourceLanguage.Policy) (cap deadline : Nat)
    (opts : Publication.Options) (x : Request) (b : Prepared) (r : BackendReport)
    (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax)
    (word : reportBytes r ≤ WitnessReplay.allowance cap)
    (time : Fits128 opts.phases opts.rendering) :
    (Publication.frame policy cap deadline opts x b r).size ≤ limit policy cap deadline b := by
  unfold Publication.frame Rendering.bytes
  rw [String.toUTF8_eq_toByteArray,String.toByteArray_ofList]
  let s := Rendering.settings policy cap deadline
  let w := WitnessReplay.allowance cap
  split
  · exact (pretty_bound s b x r _ _ w nodes steps word time).trans (le_max_right _ _)
  · exact (text_bound s b x r opts.stats _ _ w nodes steps word time).trans (le_max_left _ _)

variable {ctx : Canonical.Context} {program : Pipeline.Program ctx.pin.mir}
  {p : Resource.LiveStorage.Policy} {x : Request} {q : RegexScalarCodec.QueryInput} {b : Prepared}
  {budget : Nat} {worker : RustSearchDriver.Report b.query}

theorem projection_counts (cert : QualifiedProcess.Certified ctx program p x q b budget worker) :
    let r := RustNfaBackend.project b.profile worker
    r.nodes ≤ wordMax ∧ r.transitions ≤ wordMax := by
  have counts := cert.trace.counted
  dsimp only [RustNfaBackend.project]
  cases worker.reason <;> exact ⟨counts.1, counts.2.2.2.1⟩

theorem certified (cert : QualifiedProcess.Certified ctx program p x q b budget worker)
    (time : Fits128 ctx.options.phases ctx.options.rendering) :
    (Publication.frame ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.options x b
      (RustNfaBackend.project b.profile worker)).size ≤
    limit ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat b :=
  sound _ _ _ _ _ _ _ (projection_counts cert).1 (projection_counts cert).2
    (QualifiedProcess.report_bound cert) time

theorem observed (trace : Clock.Trace)
    (cert : QualifiedProcess.Certified (Observed.configure ctx trace) program p x q b budget worker)
    (valid : trace.valid = true) :
    (Publication.frame ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
      (Observed.configure ctx trace).options x b (RustNfaBackend.project b.profile worker)).size ≤
    limit ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat b :=
  certified cert (Clock.valid_clock trace valid).2

open Resource.LiveStorage (Policy Growth)

/-! A patch can hold the source string, old and new output allocations,
and both the search token and its replacement. This convention also permits
reusing a source allocation in place. Internal stack use, allocator
metadata and further serializer temporaries require separate contracts. -/

def scratch (p : Policy) (n : Nat) :=
  p.vector.frozen 1 n + p.vector.resizing 1 361

/-- Round the extra scratch up to the nearest increment of the original
two-buffer reservation. Natural arithmetic keeps a large request visible
until the caller checks its machine width. -/
def workLimit (p : Policy) (n : Nat) : Nat :=
  n + ((scratch p n - 1) / (2 * p.vector.slotsPerEntry) + 1)

theorem le_workLimit (p : Policy) (n : Nat) : n ≤ workLimit p n :=
  Nat.le_add_right ..

theorem rounded (n extra stride m : Nat) (pos : 0 < extra) (wide : 0 < stride) :
    n + ((extra - 1) / stride + 1) ≤ m ↔ n * stride + extra ≤ m * stride := by
  have below := Nat.div_mul_le_self (extra - 1) stride
  have upper : extra - 1 < ((extra - 1) / stride + 1) * stride :=
    (Nat.div_lt_iff_lt_mul wide).mp (Nat.lt_succ_self _)
  constructor
  · intro h
    have scaled := Nat.mul_le_mul_right stride h
    rw [Nat.add_mul] at scaled
    omega
  · intro h
    by_contra outside
    have scaled := Nat.mul_le_mul_right stride (show m ≤ n + (extra-1)/stride by omega)
    rw [Nat.add_mul] at scaled
    omega

theorem growth_stride (v : Growth) (n : Nat) :
    v.resizing 1 n = 2 * v.initialSlots + n * (2 * v.slotsPerEntry) := by
  simp only [Growth.resizing,Growth.frozen,Growth.slots,one_mul,Nat.mul_add]
  rw [← Nat.mul_assoc, Nat.mul_comm (2*v.slotsPerEntry) n]

theorem workLimit_iff (p : Policy) (n m : Nat) (policy : SearchStorage.adequate p = true) :
    workLimit p n ≤ m ↔
    p.vector.resizing 1 n + scratch p n ≤ p.vector.resizing 1 m := by
  have stride := (of_decide_eq_true policy).1
  have large := Nat.mul_pos stride (by decide : 0 < 361)
  have pos : 0 < scratch p n := by
    simp only [scratch,Growth.resizing,Growth.frozen,Growth.slots,one_mul]
    omega
  rw [workLimit, rounded _ _ _ _ pos (by omega), growth_stride, growth_stride]
  omega

theorem scratch_fits (p : Policy) (n : Nat) (policy : SearchStorage.adequate p = true) :
    p.vector.resizing 1 n + scratch p n ≤ p.vector.resizing 1 (workLimit p n) :=
  (workLimit_iff p n _ policy).mp le_rfl

theorem work_short (p : Policy) (n : Nat) (policy : SearchStorage.adequate p = true) :
    p.vector.resizing 1 (workLimit p n - 1) < p.vector.resizing 1 n + scratch p n := by
  rw [← Nat.not_le, ← workLimit_iff p n _ policy]
  unfold workLimit
  generalize (scratch p n - 1) / (2 * p.vector.slotsPerEntry) = d
  omega

/-- Byte payloads at a single patch. In the compact case the replacement
can be prepared even if no marker is found. -/
structure Edit where
  source : Text
  needle : Text
  replacement : Text
  result : Text

def draftText (s : Settings) (b : Prepared) (x : Request) (r : BackendReport)
    (stats : Bool) : Text :=
  if stats || r.verdict.isNone then
    (Rendering.heading x r ++ Rendering.statistics s b r) ++ (MatchText.slot ++ ['\n'])
  else Rendering.heading x r

def edits (s : Settings) (opts : Publication.Options) (x : Request) (b : Prepared)
    (r : BackendReport) (old : Nat) : List Edit :=
  let t := opts.phases
  let ms := opts.rendering
  if opts.json then
    let mid := assemble x s b r t ms (sum t old)
    [⟨Rendering.prettyJSON x s b r t old, marker rendering ++ dec old, marker rendering ++ dec ms, mid⟩,
     ⟨mid, marker total ++ dec (sum t old), marker total ++ dec (sum t ms), Rendering.prettyJSON x s b r t ms⟩]
  else
    [⟨draftText s b x r opts.stats, MatchText.slot, MatchText.timing t ms,
      Rendering.text x s b r opts.stats t ms⟩]

def Edit.apply (e : Edit) (json : Bool) : Option Text :=
  if json then MatchJSON.patch e.needle e.replacement e.source
  else some (MatchText.replaceLast e.needle e.replacement e.source)

theorem edits_execute (s : Settings) (opts : Publication.Options) (x : Request)
    (b : Prepared) (r : BackendReport) (old : Nat) :
    ∀ e ∈ edits s opts x b r old, e.apply opts.json = some e.result := by
  intro e he
  unfold edits at he
  dsimp only at he
  split at he
  · rename_i json
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · rw [json]
      exact first_patch (Rendering.prefixJSON x s b r opts.phases) old opts.rendering
        (sum opts.phases old) ('\n' :: ending.emit s.dotNewline)
    · rw [json]
      exact second_patch (Rendering.prefixJSON x s b r opts.phases) opts.rendering
        (sum opts.phases old) (sum opts.phases opts.rendering) ('\n' :: ending.emit s.dotNewline)
  · rename_i text
    obtain rfl := List.mem_singleton.mp he
    rw [Bool.eq_false_iff.mpr text]
    rfl

theorem last_result (policy : RegexSourceLanguage.Policy) (cap deadline : Nat)
    (opts : Publication.Options) (x : Request) (b : Prepared) (r : BackendReport) (old : Nat) :
    ((edits (Rendering.settings policy cap deadline) opts x b r old).getLast?).map
      (fun e => (String.ofList e.result).toUTF8) =
        some (Publication.frame policy cap deadline opts x b r) := by
  unfold edits Publication.frame Rendering.bytes
  cases opts.json <;> rfl

theorem draft_bound (s : Settings) (b : Prepared) (x : Request) (r : BackendReport)
    (stats : Bool) (w : Nat)
    (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax)
    (word : reportBytes r ≤ w) :
    bytes (draftText s b x r stats) + 337 ≤ textLimit s b w := by
  have title := heading_bound x r
  have count := statistics_bound s b r nodes steps
  have marker : bytes MatchText.slot = 24 := by decide +kernel
  have nl : bytes ['\n'] = 1 := by decide +kernel
  unfold textLimit draftText
  split
  · simp only [bytes_append]
    omega
  · omega

def Edit.peak (e : Edit) : Nat := max (size e.source) (size e.result)

def Edit.Within (e : Edit) (n : Nat) : Prop := e.peak ≤ n ∧ size e.needle ≤ 361 ∧ size e.replacement ≤ 361

theorem numeric_token (field : Text) (kind : field = rendering ∨ field = total)
    (v : Nat) (width : v < 2^128) : bytes (marker field ++ dec v) ≤ 361 := by
  have digits := (decimal_width _ width).2
  have key : bytes (marker field) ≤ 16 := by
    rcases kind with rfl | rfl <;> decide +kernel
  rw [bytes_append]
  omega

theorem edit_bounds (policy : RegexSourceLanguage.Policy) (cap deadline : Nat)
    (opts : Publication.Options) (x : Request) (b : Prepared) (r : BackendReport) (old : Nat)
    (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax)
    (word : reportBytes r ≤ WitnessReplay.allowance cap)
    (initial : Fits128 opts.phases old) (time : Fits128 opts.phases opts.rendering) :
    ∀ e ∈ edits (Rendering.settings policy cap deadline) opts x b r old,
      e.Within (limit policy cap deadline b) := by
  let s := Rendering.settings policy cap deadline
  let w := WitnessReplay.allowance cap
  change ∀ e ∈ edits s opts x b r old, e.Within (max (textLimit s b w) (jsonLimit s b w))
  intro e he
  unfold edits at he
  dsimp only at he
  split at he
  · obtain ⟨_,_,first,mid,last⟩ :=
      patched_frames s b x r opts.phases old opts.rendering w nodes steps word initial time
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · simp only [Edit.Within, Edit.peak, size_eq]
      exact ⟨(max_le first mid).trans (le_max_right _ _),
        numeric_token _ (Or.inl rfl) _ (partials _ _ initial).2.2.2.2,
        numeric_token _ (Or.inl rfl) _ (partials _ _ time).2.2.2.2⟩
    · simp only [Edit.Within, Edit.peak, size_eq]
      exact ⟨(max_le mid last).trans (le_max_right _ _),
        numeric_token _ (Or.inr rfl) _ initial,
        numeric_token _ (Or.inr rfl) _ time⟩
  · obtain rfl := List.mem_singleton.mp he
    have first := draft_bound s b x r opts.stats w nodes steps word
    have last := text_bound s b x r opts.stats _ _ w nodes steps word time
    simp only [Edit.Within, Edit.peak, size_eq]
    exact ⟨(max_le ((Nat.le_add_right _ _).trans first) last).trans (le_max_left _ _),
      by decide +kernel, timing_byte_bound _ _ time⟩

/-- Source, search token and replacement are frozen. Destination may be relocating.
Slot ceilings refer to the high water of this edit. Retaining an even
larger earlier allocation needs its own growth proof. -/
structure Buffers where
  source : Nat
  outputOld : Nat
  outputNew : Nat
  needle : Nat
  replacement : Nat

def Buffers.total (a : Buffers) :=
  (a.outputOld + a.outputNew) + (a.source + (a.needle + a.replacement))

def Buffers.permitted (a : Buffers) (p : Policy) (e : Edit) :=
  decide (a.source ≤ p.vector.slots (size e.source) ∧
    a.outputOld ≤ p.vector.slots e.peak ∧ a.outputNew ≤ p.vector.slots e.peak ∧
    a.needle ≤ p.vector.slots (size e.needle) ∧
    a.replacement ≤ p.vector.slots (size e.replacement))

theorem slots_mono (v : Growth) : Monotone v.slots :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem buffer_bound {e : Edit} {n : Nat} {a : Buffers}
    (ok : e.Within n) (fits : a.permitted p e = true) :
    a.total ≤ p.vector.resizing 1 n + scratch p n := by
  obtain ⟨source,old,new,first,second⟩ := of_decide_eq_true fits
  have mono := slots_mono p.vector
  have start := source.trans (mono ((Nat.le_max_left ..).trans ok.1))
  have frame := p.vector.relocation_fits 1 n a.outputOld a.outputNew
    (old.trans (mono ok.1)) (new.trans (mono ok.1))
  have patch := p.vector.relocation_fits 1 361 a.needle a.replacement
    (first.trans (mono ok.2.1)) (second.trans (mono ok.2.2))
  simp only [Growth.resizing,Growth.frozen,one_mul] at frame patch
  simp only [scratch,Growth.resizing,Growth.frozen,one_mul,Buffers.total]
  exact Nat.add_le_add frame (Nat.add_le_add start patch)

/-- Join the actual patch sequence and its model of simultaneous payload
to the earlier publication budget. The cap bounds the report witness,
while the event timing and counter bounds come from the same run. -/
theorem publication_bound (cert : QualifiedProcess.Certified ctx program p x q b budget worker)
    (time : Fits128 ctx.options.phases ctx.options.rendering)
    (room : QualifiedProcess.publication p ctx.first x q b ctx.cfg.cap.toNat
      (workLimit p (limit ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat b)) ≤ budget) :
    let s := Rendering.settings ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
    let r := RustNfaBackend.project b.profile worker
    ∀ old, Fits128 ctx.options.phases old →
    ∀ e ∈ edits s ctx.options x b r old,
    ∀ a : Buffers, a.permitted p e = true →
    ∀ witness, witness ≤ p.vector.slots (reportBytes r) →
      FrontendStorage.resident q b + witness + a.total ≤ budget := by
  intro s r old initial e member a allowed witness kept
  have width := QualifiedProcess.report_bound cert
  have sizes := edit_bounds ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
    ctx.options x b r old (projection_counts cert).1 (projection_counts cert).2
      width initial time e member
  have buffers := (buffer_bound sizes allowed).trans (scratch_fits p _ cert.trace.adequatePolicy)
  have payload := Nat.add_le_add cert.front.live (kept.trans (slots_mono p.vector width))
  have fit := (max_le_iff.mp room).2
  unfold Growth.resizing at buffers fit
  simp only [Growth.frozen,one_mul] at buffers fit
  exact (Nat.add_le_add payload buffers).trans fit

/-- A concrete maximal assignment for the five simultaneous allocations.
Each entry is charged independently under the specified growth policy. -/
def upper (p : Policy) (e : Edit) : Buffers :=
  let hi := p.vector.slots e.peak
  ⟨p.vector.slots (size e.source),hi,hi,p.vector.slots (size e.needle),
    p.vector.slots (size e.replacement)⟩

theorem upper_permitted (p : Policy) (e : Edit) : (upper p e).permitted p e = true := by
  simp [upper,Buffers.permitted]

theorem total_le_upper {a : Buffers} {e : Edit} (h : a.permitted p e = true) :
    a.total ≤ (upper p e).total := by
  obtain ⟨source,old,fresh,needle,replacement⟩ := of_decide_eq_true h
  exact Nat.add_le_add (Nat.add_le_add old fresh)
    (Nat.add_le_add source (Nat.add_le_add needle replacement))

/-- Executable after rendering. This audits the actual edits separately
from the conservative preflight reservation. -/
def editPeak (p : Policy) : List Edit → Nat
  | [] => 0
  | e :: es => max (upper p e).total (editPeak p es)

theorem editPeak_iff (p : Policy) (es : List Edit) (n : Nat) :
    editPeak p es ≤ n ↔
      ∀ e ∈ es, ∀ a : Buffers, a.permitted p e = true → a.total ≤ n := by
  induction es with
  | nil => simp [editPeak]
  | cons e es ih =>
    rw [editPeak,max_le_iff,ih]
    constructor
    · rintro ⟨first,rest⟩ k member a valid
      rcases List.mem_cons.mp member with rfl | tail
      · exact (total_le_upper valid).trans first
      · exact rest k tail a valid
    · intro h
      exact ⟨h e List.mem_cons_self _ (upper_permitted _ _),
        fun k m => h k (List.mem_cons_of_mem _ m)⟩

/-- The first JSON render measures time with the render field set to zero.
With a valid trace the initial and final timing widths follow together.
Neither the byte count of the witness nor a choice of edit allocations
appears among the hypotheses. -/
theorem observed_peak (trace : Clock.Trace)
    (cert : QualifiedProcess.Certified (Observed.configure ctx trace) program p x q b budget worker)
    (valid : trace.valid = true)
    (room : QualifiedProcess.publication p ctx.first x q b ctx.cfg.cap.toNat
      (workLimit p (limit ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat b)) ≤ budget) :
    let s := Rendering.settings ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
    let r := RustNfaBackend.project b.profile worker
    let es := edits s (Observed.configure ctx trace).options x b r 0
    FrontendStorage.resident q b + p.vector.slots (reportBytes r) + editPeak p es ≤ budget := by
  intro s r es
  have time := (Clock.valid_clock trace valid).2
  have initial : Fits128 trace.phases 0 :=
    Nat.lt_of_le_of_lt ((elapsed_monotone _ _ _).mpr (Nat.zero_le _)) time
  have each : ∀ e ∈ es, ∀ a : Buffers, a.permitted p e = true →
      FrontendStorage.resident q b + p.vector.slots (reportBytes r) + a.total ≤ budget :=
    fun e he a h => publication_bound cert time room 0 initial e he a h _ le_rfl
  have member : ∃ e, e ∈ es := by
    unfold es edits
    dsimp only
    split <;> exact ⟨_, List.mem_cons_self⟩
  obtain ⟨e,he⟩ := member
  have base := each e he _ (upper_permitted p e)
  have bound : editPeak p es ≤ budget - (FrontendStorage.resident q b + p.vector.slots (reportBytes r)) := by
    apply (editPeak_iff ..).mpr
    intro f hf a h
    have total := each f hf a h
    omega
  omega

end RegexRel.SourceRelation.Checked.FrameLimit
