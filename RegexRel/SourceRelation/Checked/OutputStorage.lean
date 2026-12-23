module

public import RegexRel.SourceRelation.Checked.CommandTrace

/-! Publication after successful, ordinary forward analysis. Payloads are
in bytes on the 64-bit target. Charge live owners, relocations, alignment
and allocator headers. Distinguish line collection, streaming serializer,
patch, and final output. No input to the plan is a reply or a timestamp.

The addresses and allocator, stack layout and library implementation are
external. This file states the required per-block and per-activation tariffs
and derives bounds for all modeled lifetime cuts under those tariffs. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.OutputStorage

open SourceMatch
open Resource.LiveStorage (Policy Growth)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)
open RustNfaBackend (BackendReport)
open MatchJSON (Settings Text Phases Fits128 lit quoted dec marker rendering total gap)
open MatchRelA4OutputCapacity (bytes bytes_append quoted_capacity decimal_width timing_byte_bound)
open FrameLimit (size size_eq)
open QualifiedProcess (reportBytes)
open Publication (Options)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Byte tariffs. metadata is an upper bound on per-allocation overhead
before alignment. frames price compiled activations including locals.
libraryHeap and libraryStack cover opaque primitive work at a call site
beyond modeled arrays, escaped text, numeric buffers and nested groups. -/
structure Fees where
  metadata : Nat
  alignment : Nat
  frame : Nat
  libraryHeap : Nat
  libraryStack : Nat
  callerStack : Nat
  deriving Repr

/-- Exercise a concrete contract in tests. No calibration is inferred. -/
def fees : Fees := ⟨32,16,512,2048,2048,8192⟩

def tax (f : Fees) := f.metadata + (f.alignment - 1)

/-- Rounding is charged on every live backing allocation, not once for
the complete process. -/
def charged (f : Fees) (n : Nat) :=
  let raw := n + f.metadata
  ((raw + (f.alignment - 1)) / f.alignment) * f.alignment

theorem round_bounds (f : Fees) (pos : 0 < f.alignment) (n : Nat) :
    n + f.metadata ≤ charged f n ∧ charged f n ≤ n + tax f := by
  have lo := Nat.div_add_mod (n + f.metadata + (f.alignment-1)) f.alignment
  have tail := Nat.mod_lt (n + f.metadata + (f.alignment-1)) pos
  rw [Nat.mul_comm] at lo
  unfold charged tax
  dsimp only
  omega

/-- One positive payload per earlier frontend or search allocation
bounds the number of headers without assuming a known allocation count.
Zero-capacity dangling vectors pay no allocation. -/
def prior (f : Fees) (n : Nat) := n * (1 + tax f)

theorem prior_bound (f : Fees) (pos : 0 < f.alignment) (xs : List Nat)
    (allocated : ∀ n ∈ xs, 0 < n) {n : Nat} (size : xs.sum ≤ n) :
    (xs.map (charged f)).sum ≤ prior f n := by
  apply le_trans _ (Nat.mul_le_mul_right (1 + tax f) size)
  clear size
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := (round_bounds f pos x).2
    have h' : tax f ≤ x * tax f := by
      simpa using Nat.mul_le_mul_right (tax f) (allocated x (by simp))
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (by rw [Nat.mul_add,Nat.mul_one]; omega)
      (ih fun k m => allocated k (by simp [m]))

/-! Growth. The seed 128 also covers a serializer String allocated up
front. The old capacity is retained on shrinking patches. The slope is
at least two, permitting doubling, literal-size format estimates and
exact reservation. -/
def seed (p : Policy) := max 128 p.vector.initialSlots
def slope (p : Policy) := max 2 p.vector.slotsPerEntry
def slots (p : Policy) (n : Nat) := seed p + slope p * n

def grow (old requested floor : Nat) :=
  if requested ≤ old then old else max floor (max requested (2 * old))

theorem slots_mono (p : Policy) : Monotone (slots p) :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem slots_enough (p : Policy) (n : Nat) : n ≤ slots p n := by
  have h := Nat.mul_le_mul_right n (show 2 ≤ slope p from Nat.le_max_left ..)
  unfold slots
  omega

theorem growth_included (p : Policy) (n : Nat) : p.vector.slots n ≤ slots p n :=
  Nat.add_le_add (Nat.le_max_right ..) (Nat.mul_le_mul_right _ (Nat.le_max_right ..))

theorem grow_bounds (p : Policy) {old req floor n : Nat}
    (buf : old ≤ slots p n) (request : req ≤ n) (small : floor ≤ seed p) :
    req ≤ grow old req floor ∧ old ≤ grow old req floor ∧ grow old req floor ≤ slots p n := by
  have h := Nat.mul_le_mul_right n (show 2 ≤ slope p from Nat.le_max_left ..)
  unfold grow
  split
  · exact ⟨by assumption,le_rfl,buf⟩
  · unfold slots
    omega

/-- Arbitrary interleavings of increases and decreases. A resize may
release the old allocation only after its replacement is available. -/
inductive History (p : Policy) (n : Nat) : Nat → Prop where
  | initial {k : Nat} (h : k ≤ slots p n) : History p n k
  | resize {old req floor : Nat} (pre : History p n old) (requested : req ≤ n)
      (small : floor ≤ seed p) : History p n (grow old req floor)

theorem historical {p : Policy} {n k : Nat} (h : History p n k) : k ≤ slots p n := by
  induction h with
  | initial h => exact h
  | resize _ r s ih => exact (grow_bounds p ih r s).2.2

def block (p : Policy) (f : Fees) (stride n : Nat) := stride * slots p n + tax f
def string (p : Policy) (f : Fees) (n : Nat) := block p f 1 n

theorem block_mono (p : Policy) (f : Fees) (stride : Nat) : Monotone (block p f stride) :=
  fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ (slots_mono p h)) _

theorem string_mono (p : Policy) (f : Fees) : Monotone (string p f) :=
  block_mono p f 1

theorem history_cost (p : Policy) (f : Fees) (stride : Nat) {k n : Nat}
    (pos : 0 < f.alignment) (h : History p n k) :
    charged f (stride*k) ≤ block p f stride n :=
  (round_bounds f pos _).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left stride (historical h)) _)

theorem resizing (p : Policy) (f : Fees) (stride : Nat) {k n req floor : Nat}
    (pos : 0 < f.alignment) (h : History p n k) (r : req ≤ n) (s : floor ≤ seed p) :
    charged f (stride*k) + charged f (stride * grow k req floor) ≤ 2 * block p f stride n := by
  rw [two_mul]
  exact Nat.add_le_add (history_cost _ _ _ pos h) (history_cost _ _ _ pos (.resize h r s))

/-! The normal pretty printer. Sequence means iteration at constant
call depth. Group records one additional active serializer for a
struct or sequence. The six assumption strings and timing members
are primitive writes inside their respective enclosing containers.
An escape buffer is independent of witness length. -/
inductive Doc where
  | raw (xs : Text)
  | value (s : String)
  | seq (left right : Doc)
  | group (body : Doc)
  deriving Repr

def Doc.output : Doc → Text
  | .raw xs => xs
  | .value s => quoted s
  | .seq a b => a.output ++ b.output
  | .group d => d.output

def Doc.depth : Doc → Nat
  | .raw _ | .value _ => 0
  | .seq a b => max a.depth b.depth
  | .group d => d.depth + 1

/-- Any active primitive and its output prefix in a depth-first encoding. -/
inductive Writing : Doc → Text → Text → Nat → Prop where
  | bytes (before after : Text) : Writing (.raw (before ++ after)) before after 0
  | escape {s : String} {before after : Text} (h : quoted s = before ++ after) :
      Writing (.value s) before after 0
  | left {a pre post k} (run : Writing a pre post k) (b : Doc) :
      Writing (.seq a b) pre (post ++ b.output) k
  | right (a : Doc) {b pre post k} (run : Writing b pre post k) :
      Writing (.seq a b) (a.output ++ pre) post k
  | inside {a pre post k} (run : Writing a pre post k) : Writing (.group a) pre post (k+1)

theorem writing_exact {d : Doc} {a b : Text} {k : Nat} (run : Writing d a b k) :
    d.output = a ++ b ∧ k ≤ d.depth := by
  induction run with
  | bytes => exact ⟨rfl,le_rfl⟩
  | escape h => exact ⟨h,le_rfl⟩
  | left _ _ ih => exact ⟨by simp only [Doc.output,ih.1,List.append_assoc], ih.2.trans (Nat.le_max_left ..)⟩
  | right _ _ ih => exact ⟨by simp only [Doc.output,ih.1,List.append_assoc], ih.2.trans (Nat.le_max_right ..)⟩
  | inside _ ih => exact ⟨ih.1,Nat.succ_le_succ ih.2⟩

theorem writes {d : Doc} {a b : Text} (h : d.output = a ++ b) :
    ∃ k, Writing d a b k := by
  induction d generalizing a b with
  | raw xs => change xs = _ at h; subst xs; exact ⟨0,.bytes ..⟩
  | value => exact ⟨0,.escape h⟩
  | group _ ih => obtain ⟨k,run⟩ := ih h; exact ⟨k+1,.inside run⟩
  | seq x y left right =>
    change x.output ++ y.output = a ++ b at h
    rcases List.append_eq_append_iff.mp h with ⟨t,rfl,e⟩ | ⟨t,e,rfl⟩
    · obtain ⟨k,run⟩ := right e
      exact ⟨k,.right x run⟩
    · obtain ⟨k,run⟩ := left e
      exact ⟨k,.left run y⟩

theorem escape_atom (c : Char) : bytes (MatchJSON.atom c) ≤ 6 := by
  unfold MatchJSON.atom
  split
  · rename_i h
    have bound : ∀ n : Fin 32, bytes (MatchJSON.slash :: MatchJSON.control n) ≤ 6 :=
      by decide +kernel
    exact bound ⟨c.toNat,h⟩
  · split
    · rename_i h
      rcases h with rfl | rfl <;> decide +kernel
    · simp only [bytes,List.utf8Encode_singleton,List.size_toByteArray,String.length_utf8EncodeChar]
      exact c.utf8Size_le_four.trans (by decide)

/-- When escaping iteratively, even a split inside a control escape
needs only six bytes of staging. The auxiliary space does not grow
with the number of escaped scalar values. -/
theorem escape_cut (s : String) (a b : Text) (c : Char) (h : s.toList = a ++ c :: b) :
    quoted s = ([MatchJSON.quote] ++ MatchJSON.escape a) ++
      MatchJSON.atom c ++ (MatchJSON.escape b ++ [MatchJSON.quote]) ∧
    bytes (MatchJSON.atom c) ≤ 6 := by
  refine ⟨?_,escape_atom c⟩
  simp [quoted,h,MatchJSON.escape,List.append_assoc]

def Doc.list : List Doc → Doc
  | [] => .raw []
  | h :: t => .seq h (Doc.list t)

def field (s : String) : Doc := .seq (.value s) (.raw [','])

def witness (r : BackendReport) : Doc :=
  match r.witness with
  | none => .raw []
  | some s => .group (.list [
    .raw (lit "\n  \"witness\": {\n    \"value\": "),field s,.raw (lit "\n    \"relation\": "),
    field ((r.relation.map Rendering.tagName).getD "counterexample"),
    .raw (lit "\n    \"codepoints\": "),.raw (dec s.length),.raw (lit "\n  },")])

theorem witness_exact (r : BackendReport) :
    (witness r).output = (Rendering.witnessFields r).text ∧ (witness r).depth ≤ 1 := by
  unfold witness Rendering.witnessFields
  cases h : r.witness <;> exact ⟨rfl,by simp [Doc.depth,Doc.list,field]⟩

/-- One group for the outer report. The maximum path goes through
statistics into timings, or through diagnostic into assumptions.
Adjacent punctuation is attached to its field. The terminal LF emitted
by println! is included even while sizing the preceding String. -/
def document (s : Settings) (x : Request) (b : Prepared) (r : BackendReport)
    (t : Phases) (old : Nat) : Doc :=
  .group (.list [
    .group (.raw Rendering.lead.text),field (Rendering.name x),.raw (lit "\n  \"verdict\": "),
    field (Rendering.verdict r.verdict),witness r,
    .group (.list [
      .raw (lit "\n  \"diagnostic\": {\n    \"id\": "),field (Rendering.diagnostic x r).1,
      .raw (lit "\n    \"message\": "),field (Rendering.diagnostic x r).2,.raw (lit "\n"),
      .group (.raw (MatchJSON.assumptions.emit s))]),
    .group (.list [
      .raw (MatchJSON.leftCount.emit (Rendering.sizes b).1),
      .raw (Rendering.secondCount (Rendering.sizes b).2).text,
      .raw (MatchJSON.visits.emit r.nodes),.raw (MatchJSON.moves.emit r.transitions),
      .raw (MatchJSON.copied.emit (MatchJSON.limits s)),
      .group (.list [
        .raw (MatchJSON.times.emit t),.raw (lit "\n      "),.raw (marker rendering),
        .raw (dec old),.raw gap,.raw (marker total),.raw (dec (MatchJSON.sum t old))])]),
    .group (.raw ('\n' :: MatchJSON.ending.emit s.dotNewline))])

theorem document_exact (s : Settings) (x : Request) (b : Prepared) (r : BackendReport)
    (t : Phases) (old : Nat) :
    (document s x b r t old).output = Rendering.prettyJSON x s b r t old := by
  simp only [document,Doc.list,Doc.output,field,(witness_exact r).1,Rendering.prettyJSON,
    Rendering.prefixJSON,Rendering.join,MatchJSON.assembled,MatchJSON.cat,MatchJSON.stringField,
    MatchJSON.fixed,List.append_assoc,List.append_nil,show lit "" = [] from rfl]

theorem document_depth (s : Settings) (x : Request) (b : Prepared) (r : BackendReport)
    (t : Phases) (old : Nat) : (document s x b r t old).depth = 3 := by
  have h := (witness_exact r).2
  simp only [document,Doc.list,Doc.depth,field]
  omega

/-- Same rows and final empty sentinel as render_text in main.rs.
The maximal vector length of six also covers reports with both a
diagnostic and a witness without requiring that combination to occur. -/
def lines (s : Settings) (x : Request) (b : Prepared) (r : BackendReport) (stats : Bool) :=
  let pre := [lit (Rendering.verdict r.verdict)] ++
     (r.witness.map fun word => lit (Rendering.witnessLine x r.relation) ++ quoted word).toList ++
     RenderSites.diagnosticRows RenderSites.canonical.text x r
  if stats || r.verdict.isNone then
    pre ++ [RenderSites.stateRow RenderSites.canonical.text s b r, MatchText.slot]
  else pre

theorem lines_exact (s : Settings) (x : Request) (b : Prepared) (r : BackendReport)
    (stats : Bool) :
    RenderSites.printRows (lines s x b r stats) = FrameLimit.draftText s b x r stats := by
  have same := RenderSites.draft_exact x s b r stats
  simp only [RenderSites.draft,RenderSites.witness_rows,RenderSites.footer_exact,
    Bind.bind,Option.bind_some,pure] at same
  exact Option.some.inj same

theorem six_lines (s : Settings) (x : Request) (b : Prepared) (r : BackendReport)
    (stats : Bool) : (lines s x b r stats ++ [[]]).length ≤ 6 := by
  unfold lines RenderSites.diagnosticRows
  cases r.witness <;> split_ifs <;> simp

def payload (xs : List Text) := (xs.map size).sum

theorem payload_eq (xs : List Text) : payload xs = (xs.map bytes).sum := by
  rw [payload,show size = bytes from funext size_eq]

theorem lines_size (xs : List Text) :
    bytes (RenderSites.printRows xs) = payload xs + xs.length := by
  rw [RenderSites.print_rows]
  simp only [payload_eq]
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.length_cons,bytes_append,
      show bytes ['\n'] = 1 from by decide +kernel,ih]
    omega

theorem line_prefix {xs ys zs : List Text} (h : xs ++ ys = zs ++ [[]]) :
    payload xs ≤ bytes (RenderSites.printRows zs) ∧ xs.length ≤ zs.length + 1 := by
  have total := congrArg payload h
  have count := congrArg List.length h
  simp only [payload_eq,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_nil,List.sum_cons,show bytes [] = 0 from rfl,List.length_append,
    List.length_cons,List.length_nil] at total count
  rw [lines_size]
  simp only [payload_eq]
  omega

/-- Retaining all lines costs a single affine payload term plus
a per-line minimum capacity and allocation metadata. -/
def strings (p : Policy) (f : Fees) (count n : Nat) :=
  count * (seed p + tax f) + slope p * n

theorem strings_exact (p : Policy) (f : Fees) (xs : List Text) :
    (xs.map (string p f ∘ bytes)).sum = strings p f xs.length (payload xs) := by
  induction xs with
  | nil => simp [strings,payload_eq]
  | cons h t ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Function.comp_apply,
      strings,payload_eq,string,block,slots,one_mul,Nat.succ_mul,Nat.mul_add]
    omega

theorem strings_mono (p : Policy) (f : Fees) {m n a b : Nat} (count : m ≤ n) (size : a ≤ b) :
    strings p f m a ≤ strings p f n b :=
  Nat.add_le_add (Nat.mul_le_mul_right _ count) (Nat.mul_le_mul_left _ size)

/-- Report.base_report owns three backend strings, two diagnostic
strings, the assumptions vector with six strings, and on success the
witness value and relation. Static schema, version and semantics fields
are borrowed. Orientation and unsupported failures are separate routes. -/
def assumptionLines (s : Settings) : List Text := [
  lit "regexes use full-string matching semantics",
  lit (if s.ascii then "alphabet mode is ascii" else "alphabet mode is unicode"),
  lit ("NFA and product-state limit is " ++ toString s.cap),
  lit ("timeout is " ++ toString s.timeout ++ " ms"),
  lit ("max_repeat is " ++ toString s.repeatBound),
  lit ("dot_matches_newline is " ++ toString s.dotNewline)]

def identityLines : List Text := [lit "in_process_automata",lit "0.1.2",lit "forward"]

def reportLines (s : Settings) (x : Request) (r : BackendReport) : List Text :=
  identityLines ++ assumptionLines s ++
    [lit (Rendering.diagnostic x r).1,lit (Rendering.diagnostic x r).2] ++
    match r.witness with
    | none => []
    | some w => [lit w,lit ((r.relation.map Rendering.tagName).getD "counterexample")]

def reportLimit (s : Settings) (w : Nat) :=
  payload identityLines + payload (assumptionLines s) + 80 + w + 14

theorem report_bound (s : Settings) (x : Request) (r : BackendReport)
    {w : Nat} (word : reportBytes r ≤ w) :
    (reportLines s x r).length ≤ 13 ∧ payload (reportLines s x r) ≤ reportLimit s w := by
  have diag := FrameLimit.diagnostic_bytes x r
  have tag := FrameLimit.relation_bytes r.relation
  have one : identityLines.length = 3 := rfl
  have two : (assumptionLines s).length = 6 := rfl
  cases h : r.witness <;>
    simp only [reportLines,h,reportLimit,payload_eq,reportBytes,List.length_append,List.length_cons,
      List.length_nil,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,one,two,MatchRelA4TextCapacity.literal_bytes] at word ⊢ <;> omega

/-! Source lifetimes from analysis.rs assumptions/base_report and
main.rs:550–585, 669–699, 733–814. The native primitive call budgets
are parameters. The number of simultaneously retained buffers, their
logical lengths and the structural serializer depth are derived. -/

def rightSize (b : Prepared) :=
  (((Rendering.sizes b).2.map toString).getD "-").utf8ByteSize

def escapeSize (r : BackendReport) :=
  match r.witness with
  | none => 0
  | some word => size (quoted word)

theorem escapeSize_le (r : BackendReport) : escapeSize r ≤ 6 * reportBytes r + 2 := by
  unfold escapeSize reportBytes
  cases r.witness with
  | none => simp
  | some w => exact (size_eq _).le.trans (quoted_capacity w)

/-- One 24-byte String header per entry on x86_64. Count old and new
vector blocks. The payload is held independently of header relocation. -/
def collection (p : Policy) (f : Fees) (count total : Nat) :=
  2 * block p f 24 count + strings p f count total

theorem collection_mono (p : Policy) (f : Fees) {m n a b : Nat}
    (count : m ≤ n) (size : a ≤ b) :
    collection p f m a ≤ collection p f n b :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (block_mono p f 24 count)) (strings_mono p f count size)

/-- Overlap of assumptions and temporary Debug formatting, to_lowercase,
and the relation string replaced after independent witness validation. -/
def owned (p : Policy) (f : Fees) (count total : Nat) :=
  collection p f count total + 3 * string p f total + string p f 14

theorem owned_mono (p : Policy) (f : Fees) {m n a b : Nat}
    (count : m ≤ n) (size : a ≤ b) :
    owned p f m a ≤ owned p f n b :=
  Nat.add_le_add_right (Nat.add_le_add (collection_mono p f count size)
    (Nat.mul_le_mul_left 3 (string_mono p f size))) _

/-- At a push the argument can still be under construction. During
join the rows remain live as the concatenation buffer grows. Both
use the two main buffers. Allow escaped and right_nfa_states
temporaries to overlap, even though they are used on distinct paths. -/
def textCost (p : Policy) (f : Fees) (b : Prepared) (n count total escaped : Nat) :=
  collection p f count total + 2 * string p f escaped +
    2 * string p f (rightSize b) + 2 * string p f n

/-- Previous frame storage can outlive a shortening edit. Reserve at
the high-water mark n through both patches and the subsequent write.
Needle and replacement are independent allocations. -/
def patchCost (p : Policy) (f : Fees) (n needle replacement : Nat) :=
  3 * string p f n + 2 * string p f needle + 2 * string p f replacement

inductive Event where
  | text (rows : List Text) (escaped : Nat)
  | json (buffered depth : Nat)
  | patch (e : FrameLimit.Edit)
  | emit (output : Nat)

def Event.cost (p : Policy) (f : Fees) (b : Prepared) (n : Nat) : Event → Nat
  | .text xs a => textCost p f b n xs.length (payload xs) a
  | .json a _ => 2 * string p f a
  | .patch e => patchCost p f (max n e.peak) (size e.needle) (size e.replacement)
  | .emit a => string p f n + string p f a

def extra (p : Policy) (f : Fees) (b : Prepared) (n : Nat) :=
  max (textCost p f b n 6 n n) (patchCost p f n 361 361)

/-- An activation here is a source operation including its fixed
adapter chain. Count the publication caller, renderer, primitive,
and each nested serializer. Native bytes per operation are separate.
The six-byte scalar escape and 39-digit u128 cell are both charged. -/
def Event.frames : Event → Nat
  | .text .. => 4
  | .json _ depth => 3 + depth
  | .patch _ => 4
  | .emit _ => 2

def stackCost (f : Fees) (depth : Nat) :=
  f.callerStack + depth * f.frame + f.libraryStack + 6 + 39

def stackNeed (f : Fees) := stackCost f 6

def settings (ctx : Canonical.Context) :=
  Rendering.settings ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat

def heapNeed (ctx : Canonical.Context) (p : Policy) (f : Fees) (x : Request)
    (q : QueryInput) (b : Prepared) : Nat :=
  prior f (BudgetedOutput.budget ctx p x q b) +
    owned p f 13 (reportLimit (settings ctx) (WitnessReplay.allowance ctx.cfg.cap.toNat)) +
    extra p f b (BudgetedOutput.frameSize ctx b) + f.libraryHeap

/-- Both address bounds use the signed allocation limit. The sum is
therefore representable in usize too. -/
def check (ctx : Canonical.Context) (p : Policy) (f : Fees) (x : Request)
    (q : QueryInput) (b : Prepared) (heap stack : Nat) : Bool :=
  decide (0 < f.alignment ∧ 0 < f.frame ∧ heapNeed ctx p f x q b ≤ heap ∧
    heap < 2^63 ∧ stackNeed f ≤ stack ∧ stack < 2^63)

theorem check_iff (ctx : Canonical.Context) (p : Policy) (f : Fees) (x : Request)
    (q : QueryInput) (b : Prepared) (heap stack : Nat) :
    check ctx p f x q b heap stack = true ↔
    0 < f.alignment ∧ 0 < f.frame ∧ heapNeed ctx p f x q b ≤ heap ∧
    heap < 2^63 ∧ stackNeed f ≤ stack ∧ stack < 2^63 := decide_eq_true_iff

open RelationEvidence
variable {ctx : Canonical.Context} {program : CommandTrace.Program ctx.pin}
  {p : Policy} {f : Fees} {x : Request} {q : QueryInput} {b : Prepared}
  {heap stack : Nat} {context : Context} {raw : List ClockSites.Reading} {pk : CommandTrace.Packet}

theorem combined (ok : check ctx p f x q b heap stack = true) : heap + stack < 2^64 := by
  obtain ⟨_,_,_,a,_,z⟩ := (check_iff ..).mp ok
  omega

theorem monotone (ok : check ctx p f x q b heap stack = true)
    {h k : Nat} (lh : heap ≤ h) (lk : stack ≤ k) (bh : h < 2^63) (bk : k < 2^63) :
    check ctx p f x q b h k = true := by
  obtain ⟨a,d,g,_,l,_⟩ := (check_iff ..).mp ok
  exact (check_iff ..).mpr ⟨a,d,g.trans lh,bh,l.trans lk,bk⟩

theorem refuses (small : heap < heapNeed ctx p f x q b ∨ stack < stackNeed f) :
    check ctx p f x q b heap stack = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,_,g,_,l,_⟩ := (check_iff ..).mp h
  omega


/-- Each constructor locates an operation using the actual data
being rendered. The compact guard discards the text patch when its
placeholder was omitted. Both versions use the same reservation. -/
inductive At (policy : RegexSourceLanguage.Policy) (cap deadline : Nat)
    (opts : Options) (x : Request) (b : Prepared) (r : BackendReport) (old : Nat) : Event → Prop where
  | text (xs ys : List Text)
      (cut : xs ++ ys = lines (Rendering.settings policy cap deadline) x b r opts.stats ++ [[]]) :
      At policy cap deadline opts x b r old (.text xs (escapeSize r))
  | json (a z : Text) (k : Nat)
      (cut : Writing (document (Rendering.settings policy cap deadline) x b r opts.phases old) a z k) :
      At policy cap deadline opts x b r old (.json (size a) k)
  | patch (e : FrameLimit.Edit)
      (member : e ∈ FrameLimit.edits (Rendering.settings policy cap deadline) opts x b r old) :
      At policy cap deadline opts x b r old (.patch e)
  | emit : At policy cap deadline opts x b r old
      (.emit (Publication.frame policy cap deadline opts x b r).size)
  | guarded : At policy cap deadline opts x b r old
      (.emit (CommandTrace.Guard.frame policy cap deadline opts x b r).size)

open MatchRelG3CliEndpoint (wordMax)
variable {policy : RegexSourceLanguage.Policy} {cap deadline old : Nat}
  {opts : Options} {r : BackendReport} {ev : Event}

theorem guarded_bound (policy : RegexSourceLanguage.Policy) (cap deadline : Nat)
    (opts : Options) (x : Request) (b : Prepared) (r : BackendReport)
    (nodes : r.nodes ≤ wordMax) (steps : r.transitions ≤ wordMax)
    (word : reportBytes r ≤ WitnessReplay.allowance cap) (time : Fits128 opts.phases opts.rendering) :
    (CommandTrace.Guard.frame policy cap deadline opts x b r).size ≤
      FrameLimit.limit policy cap deadline b := by
  unfold CommandTrace.Guard.frame
  split
  · exact FrameLimit.sound _ _ _ _ _ _ _ nodes steps word time
  · rw [String.toUTF8_eq_toByteArray,String.toByteArray_ofList]
    apply le_trans _ (Nat.le_max_left ..)
    change bytes (Rendering.heading x r) ≤ FrameLimit.textLimit _ _ _
    have h := FrameLimit.heading_bound x r
    unfold FrameLimit.textLimit
    omega

theorem emit_bound (p : Policy) (f : Fees) (b : Prepared) {n a : Nat} (h : a ≤ n) :
    Event.cost p f b n (.emit a) ≤ extra p f b n := by
  apply le_trans _ (Nat.le_max_right ..)
  simp only [Event.cost,patchCost]
  have := string_mono p f h
  omega

theorem event_bound (p : Policy) (f : Fees) (nodes : r.nodes ≤ wordMax)
    (steps : r.transitions ≤ wordMax) (word : reportBytes r ≤ WitnessReplay.allowance cap)
    (initial : Fits128 opts.phases old) (time : Fits128 opts.phases opts.rendering)
    (run : At policy cap deadline opts x b r old ev) :
    ev.cost p f b (FrameLimit.limit policy cap deadline b) ≤
      extra p f b (FrameLimit.limit policy cap deadline b) ∧ ev.frames ≤ 6 := by
  let s := Rendering.settings policy cap deadline
  let w := WitnessReplay.allowance cap
  let n := FrameLimit.limit policy cap deadline b
  have text : FrameLimit.textLimit s b w ≤ n := Nat.le_max_left ..
  have json : FrameLimit.jsonLimit s b w ≤ n := Nat.le_max_right ..
  cases run with
  | text xs ys cut =>
    refine ⟨le_trans ?_ (Nat.le_max_left ..),by simp [Event.frames]⟩
    obtain ⟨size,count⟩ := line_prefix cut
    rw [lines_exact] at size
    have rows := six_lines s x b r opts.stats
    rw [List.length_append] at rows
    have count' : xs.length ≤ 6 := count.trans rows
    have bytes' : payload xs ≤ n :=
      size.trans ((Nat.le_add_right _ _).trans
        ((FrameLimit.draft_bound s b x r opts.stats w nodes steps word).trans text))
    have quoted' : escapeSize r ≤ n := by
      have q := escapeSize_le r
      change reportBytes r ≤ w at word
      unfold FrameLimit.textLimit at text
      omega
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (collection_mono p f count' bytes')
        (Nat.mul_le_mul_left 2 (string_mono p f quoted'))) _) _
  | json a z k cut =>
    obtain ⟨emitted,depth⟩ := writing_exact cut
    rw [document_depth] at depth
    rw [document_exact] at emitted
    have written := (FrameLimit.pretty_bound s b x r opts.phases old w
      nodes steps word initial).trans json
    change Rendering.prettyJSON x s b r opts.phases old = a ++ z at emitted
    rw [emitted,bytes_append] at written
    have h : size a ≤ n := (size_eq _).le.trans ((Nat.le_add_right _ _).trans written)
    refine ⟨le_trans ?_ (Nat.le_max_right ..),by simp only [Event.frames]; omega⟩
    have : string p f (size a) ≤ string p f n := string_mono p f h
    change 2 * string p f (size a) ≤ patchCost p f n 361 361
    unfold patchCost
    omega
  | patch e member =>
    obtain ⟨peak,a,z⟩ := FrameLimit.edit_bounds policy cap deadline opts x b r old
      nodes steps word initial time e member
    refine ⟨le_trans ?_ (Nat.le_max_right ..),by simp [Event.frames]⟩
    simp only [Event.cost,patchCost,max_eq_left peak]
    exact Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (string_mono p f a)) _)
      (Nat.mul_le_mul_left 2 (string_mono p f z))
  | emit =>
    exact ⟨emit_bound p f b (FrameLimit.sound _ _ _ _ _ _ _ nodes steps word time),by simp [Event.frames]⟩
  | guarded =>
    exact ⟨emit_bound p f b (guarded_bound _ _ _ _ _ _ _ nodes steps word time),by simp [Event.frames]⟩


/-- A budget for each simultaneous live cut, over arbitrary partitions
of the inherited payload into positive allocations. -/
def optsOf (ctx : Canonical.Context) (pk : CommandTrace.Packet) :=
  (Observed.configure ctx pk.clock).options

def guard (ctx : Canonical.Context) (x : Request) (b : Prepared) (pk : CommandTrace.Packet) :=
  CommandTrace.Guard.frame ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
    (optsOf ctx pk) x b pk.result.reply

def occurs (ctx : Canonical.Context) (x : Request) (b : Prepared)
    (pk : CommandTrace.Packet) (ev : Event) :=
  At ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat (optsOf ctx pk)
    x b pk.result.reply 0 ev

def reportCost (p : Policy) (f : Fees) (s : Settings) (x : Request) (r : BackendReport) :=
  let xs := reportLines s x r
  owned p f xs.length (payload xs)

structure Covered (ctx : Canonical.Context) (p : Policy) (f : Fees) (x : Request)
    (q : QueryInput) (b : Prepared) (heap stack : Nat) (pk : CommandTrace.Packet) : Prop where
  checked : check ctx p f x q b heap stack = true
  width : heap + stack < 2^64
  request : pk.result.request = x
  built : pk.result.built = b
  frame : pk.frame = Publication.frame ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
    (optsOf ctx pk) x b pk.result.reply
  output : pk.frame.size ≤ BudgetedOutput.frameSize ctx b
  guarded : (guard ctx x b pk).size ≤ BudgetedOutput.frameSize ctx b
  edits : ∀ e ∈ FrameLimit.edits (settings ctx) (optsOf ctx pk) x b pk.result.reply 0,
    e.apply (optsOf ctx pk).json = some e.result ∧ e.Within (BudgetedOutput.frameSize ctx b)
  live : ∀ ev, occurs ctx x b pk ev →
    ∀ xs : List Nat, (∀ n ∈ xs, 0 < n) → xs.sum ≤ BudgetedOutput.budget ctx p x q b →
      (xs.map (charged f)).sum + reportCost p f (settings ctx) x pk.result.reply +
        ev.cost p f b (BudgetedOutput.frameSize ctx b) + f.libraryHeap ≤ heap ∧
      stackCost f ev.frames ≤ stack

theorem run_bound (ok : CommandTrace.run ctx program p context raw = some pk)
    (planned : BudgetedOutput.plan ctx program.pipeline p context.request = some (q,b))
    (ready : check ctx p f context.request q b heap stack = true) :
    Covered ctx p f context.request q b heap stack pk := by
  obtain ⟨events,_,made⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,g,actual,plan,ran,_,_,rfl⟩ := CommandTrace.produce_iff.mp made
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (planned.symm.trans plan))
  let packet := CommandTrace.packet ctx context b actual
  let r := packet.result.reply
  let opts := optsOf ctx packet
  have cert := BudgetedOutput.certify_run plan ran
  obtain ⟨nodes,steps⟩ : r.nodes ≤ wordMax ∧ r.transitions ≤ wordMax :=
    FrameLimit.projection_counts cert
  have word : reportBytes r ≤ WitnessReplay.allowance ctx.cfg.cap.toNat :=
    QualifiedProcess.report_bound (ctx := Observed.configure (QualifiedProcess.allocate ctx q) actual.timed.trace) cert
  have time : Fits128 opts.phases opts.rendering :=
    (Clock.valid_clock _ (Observed.inspect_exact program.pipeline.base.worker ran).2.1).2
  have initial : Fits128 opts.phases 0 := by
    unfold Fits128 MatchJSON.sum at time ⊢
    omega
  obtain ⟨aligned,_,room,_,space,_⟩ := (check_iff ..).mp ready
  refine ⟨ready,combined ready,rfl,rfl,rfl,
    FrameLimit.sound _ _ _ opts context.request b r nodes steps word time,
    guarded_bound _ _ _ opts context.request b r nodes steps word time,?_,?_⟩
  · intro e member
    exact ⟨FrameLimit.edits_execute _ _ _ _ _ _ e member,
      FrameLimit.edit_bounds _ _ _ opts context.request b r 0 nodes steps word initial time e member⟩
  intro ev live xs allocated inherited
  obtain ⟨cost,depth⟩ := event_bound p f nodes steps word initial time live
  have paid := prior_bound f aligned xs allocated inherited
  obtain ⟨count,bytes⟩ := report_bound (settings ctx) context.request r word
  refine ⟨le_trans ?_ room,le_trans ?_ space⟩
  · exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add paid (owned_mono p f count bytes)) cost) _
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right f.frame depth) _) _) _) _

/-- Complete preparation and width checks before accepting any readings. -/
def plan (ctx : Canonical.Context) (program : CommandTrace.Program ctx.pin)
    (p : Policy) (f : Fees) (x : Request) (heap stack : Nat) : Option (QueryInput × Prepared) := do
  let (a,g) ← BudgetedOutput.plan ctx program.pipeline p x
  if check ctx p f x a g heap stack then some (a,g) else none

theorem plan_iff : plan ctx program p f x heap stack = some (q,b) ↔
    BudgetedOutput.plan ctx program.pipeline p x = some (q,b) ∧
    check ctx p f x q b heap stack = true := by
  unfold plan
  constructor
  · intro h
    obtain ⟨⟨a,g⟩,made,h⟩ := Option.bind_eq_some_iff.mp h
    by_cases fits : check ctx p f x a g heap stack = true
    · simp only [fits,ite_true] at h
      cases h
      exact ⟨made,fits⟩
    · simp [fits] at h
  · rintro ⟨h,w⟩
    simp [h,w]

theorem preflight (ok : CommandTrace.run ctx program p context raw = some pk)
    (good : plan ctx program p f context.request heap stack = some (q,b)) :
    Covered ctx p f context.request q b heap stack pk :=
  run_bound ok (plan_iff.mp good).1 (plan_iff.mp good).2

theorem automatic (ok : CommandTrace.run ctx program p context raw = some pk) (f : Fees) :
    ∃ q b, BudgetedOutput.plan ctx program.pipeline p context.request = some (q,b) ∧
      ∀ heap stack, check ctx p f context.request q b heap stack = true →
        Covered ctx p f context.request q b heap stack pk := by
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,g,_,h,_⟩ := CommandTrace.produce_iff.mp made
  exact ⟨a,g,h,fun _ _ => run_bound ok h⟩

theorem checked_renderer (ok : CommandTrace.run ctx program p context raw = some pk) :
    let opts := optsOf ctx pk
    RenderSites.checkedFrame program.render ctx.cfg.policy ctx.cfg.cap.toNat
      ctx.cfg.deadline.toNat opts context.request pk.result.built pk.result.reply
      0 (MatchJSON.sum opts.phases 0) = some pk.frame := by
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,actual,_,ran,_,_,rfl⟩ := CommandTrace.produce_iff.mp made
  have time := (Clock.valid_clock _ (Observed.inspect_exact program.pipeline.base.worker ran).2.1).2
  exact RenderSites.checked_frame_exact program.text _ _ _
    (Observed.configure ctx actual.timed.trace).options _ _ _ _ _ time


/-! Connect the simultaneous tariff to actual charged allocations.
Every live cell can be absent (including a zero-capacity buffer),
or carry any capacity from a growth history. No exact capacity,
particular growth schedule or equality of old and new buffers is needed. -/
structure Cell where
  stride : Nat
  length : Nat

def bill (p : Policy) (f : Fees) (cells : List Cell) :=
  (cells.map fun a => block p f a.stride a.length).sum

inductive Lease (p : Policy) : List Cell → List Nat → Prop where
  | nil : Lease p [] []
  | skip {cells ns} (c : Cell) (rest : Lease p cells ns) : Lease p (c :: cells) ns
  | live {cells ns k} (c : Cell) (history : History p c.length k) (rest : Lease p cells ns) :
      Lease p (c :: cells) ((c.stride * k) :: ns)

theorem lease_cost {cells : List Cell} {ns : List Nat} (aligned : 0 < f.alignment)
    (seen : Lease p cells ns) : (ns.map (charged f)).sum ≤ bill p f cells := by
  induction seen with
  | nil => exact Nat.le_refl _
  | skip _ _ ih => exact ih.trans (Nat.le_add_left ..)
  | live _ h _ ih => exact Nat.add_le_add (history_cost _ _ _ aligned h) ih

def vectorCells (xs : List Text) : List Cell :=
  ⟨24,xs.length⟩ :: ⟨24,xs.length⟩ :: xs.map (fun a => ⟨1,size a⟩)

theorem vector_bill (p : Policy) (f : Fees) (xs : List Text) :
    bill p f (vectorCells xs) = collection p f xs.length (payload xs) := by
  have h := strings_exact p f xs
  unfold vectorCells bill
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,size_eq] at h ⊢
  rw [collection,← h,two_mul,Nat.add_assoc]
  rfl

def reportCells (s : Settings) (x : Request) (r : BackendReport) : List Cell :=
  let xs := reportLines s x r
  let n := payload xs
  vectorCells xs ++ [⟨1,n⟩,⟨1,n⟩,⟨1,n⟩,⟨1,14⟩]

def Event.cells (b : Prepared) (n : Nat) : Event → List Cell
  | .text xs a => vectorCells xs ++ [⟨1,a⟩,⟨1,a⟩,⟨1,rightSize b⟩,⟨1,rightSize b⟩,⟨1,n⟩,⟨1,n⟩]
  | .json a _ => [⟨1,a⟩,⟨1,a⟩]
  | .patch e =>
    let z := max n e.peak
    [⟨1,z⟩,⟨1,z⟩,⟨1,z⟩,⟨1,size e.needle⟩,⟨1,size e.needle⟩,
      ⟨1,size e.replacement⟩,⟨1,size e.replacement⟩]
  | .emit a => [⟨1,n⟩,⟨1,a⟩]

theorem bill_append (p : Policy) (f : Fees) (xs ys : List Cell) :
    bill p f (xs ++ ys) = bill p f xs + bill p f ys := by
  simp only [bill,List.map_append,List.sum_append]

theorem report_bill (p : Policy) (f : Fees) (s : Settings) (x : Request) (r : BackendReport) :
    bill p f (reportCells s x r) = reportCost p f s x r := by
  simp only [reportCells,bill_append,vector_bill,reportCost,owned]
  simp only [bill,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,string]
  omega

theorem event_bill (p : Policy) (f : Fees) (b : Prepared) (n : Nat) (ev : Event) :
    bill p f (ev.cells b n) = ev.cost p f b n := by
  cases ev <;>
    simp only [Event.cells,Event.cost,bill_append,vector_bill,textCost,patchCost] <;>
    simp only [bill,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,string] <;> omega

theorem Covered.allocations (cover : Covered ctx p f x q b heap stack pk)
    (active : occurs ctx x b pk ev) {xs ns : List Nat}
    (pos : ∀ n ∈ xs, 0 < n) (earlier : xs.sum ≤ BudgetedOutput.budget ctx p x q b)
    (slots : Lease p (reportCells (settings ctx) x pk.result.reply ++
      ev.cells b (BudgetedOutput.frameSize ctx b)) ns) :
    ((xs ++ ns).map (charged f)).sum + f.libraryHeap ≤ heap ∧
      stackCost f ev.frames ≤ stack ∧
      ∀ n ∈ xs ++ ns, n ≤ charged f n ∧ charged f n < 2^63 := by
  obtain ⟨aligned,_,_,width,_,_⟩ := (check_iff ..).mp cover.checked
  obtain ⟨bound,depth⟩ := cover.live ev active xs pos earlier
  have cost := lease_cost aligned slots
  rw [bill_append,report_bill,event_bill] at cost
  have paid : ((xs ++ ns).map (charged f)).sum + f.libraryHeap ≤ heap := by
    rw [List.map_append,List.sum_append]
    omega
  refine ⟨paid,depth,?_⟩
  intro n h
  have h' : charged f n ≤ ((xs ++ ns).map (charged f)).sum :=
    List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map.mpr ⟨n,h,rfl⟩)
  have rounded := (round_bounds f aligned n).1
  omega

/-- Recover the operation for any cut in the computed bytes of
the pre-patch JSON or any prefix of the exact vector passed to join.
A supplied split never has to include a depth or size bound. -/
theorem json_prefix {a z : Text}
    (h : Rendering.prettyJSON x (settings ctx) b pk.result.reply
      (optsOf ctx pk).phases 0 = a ++ z) :
    ∃ k, occurs ctx x b pk (.json (size a) k) ∧ k ≤ 3 := by
  obtain ⟨k,active⟩ := writes ((document_exact ..).trans h)
  have depth := (writing_exact active).2
  rw [document_depth] at depth
  exact ⟨k,.json a z k active,depth⟩

theorem text_prefix (i : Nat) (ctx : Canonical.Context) (x : Request) (b : Prepared)
    (pk : CommandTrace.Packet) :
    let xs := lines (settings ctx) x b pk.result.reply (optsOf ctx pk).stats ++ [[]]
    occurs ctx x b pk (.text (xs.take i) (escapeSize pk.result.reply)) := by
  intro xs
  exact .text (xs.take i) (xs.drop i) (List.take_append_drop i xs)

theorem Covered.finalized (cover : Covered ctx p f x q b heap stack pk) :
    ((FrameLimit.edits (settings ctx) (optsOf ctx pk) x b pk.result.reply 0).getLast?).map
      (fun e => (String.ofList e.result).toUTF8) = some pk.frame ∧
    occurs ctx x b pk (.emit pk.frame.size) ∧
    occurs ctx x b pk (.emit (guard ctx x b pk).size) := by
  rw [cover.frame]
  exact ⟨FrameLimit.last_result ..,.emit,.guarded⟩

/-- Simultaneous scratch for an unrolled escape and any checked
decimal value. The timestamp sum dominates every timing component,
including either rendering counter during the two refresh operations. -/
theorem Covered.staging (cover : Covered ctx p f x q b heap stack pk)
    (active : occurs ctx x b pk ev) (c : Char) {n : Nat} (fit : n < 2^128) :
    f.callerStack + ev.frames * f.frame + f.libraryStack +
      size (MatchJSON.atom c) + size (dec n) ≤ stack := by
  have depth := (cover.live ev active [] (by simp) (by simp)).2
  have h := escape_atom c
  have k := (decimal_width n fit).2
  rw [size_eq,size_eq]
  unfold stackCost at depth
  omega

theorem timing_width (ok : CommandTrace.run ctx program p context raw = some pk)
    {n : Nat} (small : n ≤ MatchJSON.sum (optsOf ctx pk).phases (optsOf ctx pk).rendering) :
    n < 2^128 := by
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,ran,_,_,rfl⟩ := CommandTrace.produce_iff.mp made
  have valid := (Observed.inspect_exact program.pipeline.base.worker ran).2.1
  exact lt_of_le_of_lt small (Clock.valid_clock _ valid).2

end RegexRel.SourceRelation.Checked.OutputStorage
