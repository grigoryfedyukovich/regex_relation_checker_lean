module
public import RegexRel.SourceMatch.NfaServices

/-!
# Auxiliary heap for a compiled NFA

This explicit x86-64 service charges eight bytes per state ID and one
byte per mark. Table storage including control bytes and key descriptors
is charged at 64 bytes per logical slot of the M7 doubling service.
A key clone gets an exact array. Rehash moves its descriptor. It does
not allocate a second copy of its backing array.

Charge both sides of relocation for each of four index vectors (current
subset, transition targets, closure stack, result). This deliberately
overcounts simultaneous moves. The two sets of marks remain charged.
The validator uses the same work space after the worker. At return we
allow the UTF-8 copy and the eleven ASCII bytes of "in_language".
Graph, borrowed input, allocator fragmentation and stack are separate.
This is a contract for a possible layout, not a measured std allocation.
-/
@[expose] public section
namespace RegexRel.SourceMatch.NfaReserve

open MatchRelC3Timed (Invocation)
open MatchRelC1NfaResource (requestCeiling exact_request_le_ceiling
  request_ceiling_mono push_request_le_ceiling)
open RustNfaArena (NfaWF Resources edgeCount)
open MatchSource (nanos)

structure Envelope (rs : Resources) (x : Invocation) : Prop where
  wf : NfaWF rs x.graph
  slots : x.graph.states.length ≤ x.slots
  nodes : x.graph.states.length ≤ 2^24
  edges : edgeCount x.graph.states ≤ 2^32
  bytes : x.subject.utf8ByteSize ≤ 2^30
  cap : x.cap < 2^64
  deadline : x.deadlineMs < 2^64
  duration : ∀ i ≤ x.subject.length, nanos x.samples i < 2^64 * 1000000000

def scratch (n : Nat) := 2 * n + 4 * (16 * requestCeiling 4 n)

def cache (n keys : Nat) :=
  128 * max 4 (2 * keys) + keys * (8 * n) + 8 * n

def peak (x : Invocation) :=
  scratch x.graph.states.length + cache x.graph.states.length (Seen.limit x) +
    x.subject.utf8ByteSize + 11

variable {rs : Resources} {x : Invocation}

theorem limit_le (h : Envelope rs x) : Seen.limit x ≤ 2^30 + 1 := by
  have small := MatchRelA3Counters.scalar_count_le_utf8_bytes x.subject
  change (RustPublicParsedMatch.sourceWord x.subject).length ≤ _ at small
  rw [MatchSubjectIdentity.source_length] at small
  exact (Nat.min_le_right _ _).trans (Nat.succ_le_succ (small.trans h.bytes))

/-- The older service premise included two layout inequalities on the graph,
a table allocation inequality and a separate subject width proof. -/
theorem platform (h : Envelope rs x) : Platform rs x 64 := by
  have n := h.nodes
  have edges := h.edges
  have b := h.bytes
  have keys := limit_le h
  refine ⟨h.wf, h.slots, ⟨?_,?_⟩, by omega, ⟨by decide,?_⟩, h.cap, h.deadline, h.duration⟩
  · change 48 * requestCeiling 4 x.graph.states.length < 2^63
    unfold requestCeiling
    omega
  · change 32 * requestCeiling 4 (edgeCount x.graph.states) < 2^63
    unfold requestCeiling
    omega
  · omega

theorem peak_width (h : Envelope rs x) : peak x < 2^63 := by
  have n := h.nodes
  have b := h.bytes
  have keys := limit_le h
  have payload := Nat.mul_le_mul keys (Nat.mul_le_mul_left 8 n)
  unfold peak scratch cache requestCeiling
  omega

/-- Primitive requests for a vector with high water mark n. The push rule
only applies at a full vector, so the old capacity is the pre-push count.
The exact rule covers an initial allocation by collect or cloning. -/
inductive Reservation (n : Nat) : Nat → Nat → Prop
  | exactSize (k : Nat) (size : k ≤ n) : Reservation n 0 k
  | grow (old next : Nat) (full : old + 1 ≤ n)
      (covers : old + 1 ≤ next) (policy : next ≤ max 4 (max (old + 1) (2 * old))) :
      Reservation n old next

theorem relocation {n old next : Nat} (r : Reservation n old next) :
    8 * old + 8 * next ≤ 16 * requestCeiling 4 n := by
  have enough := exact_request_le_ceiling 4 n
  cases r with
  | exactSize k size => omega
  | grow _ _ _ _ policy =>
    have next := push_request_le_ceiling (by assumption : old + 1 ≤ n) policy
    omega

/-- An auxiliary usage includes old and new buffers even at the same
instant. The vector sizes are unconstrained except for local reserve
events at the four collection sites. -/
structure Buffers (n : Nat) where
  old : Fin 4 → Nat
  next : Fin 4 → Nat
  requests : ∀ i, Reservation n (old i) (next i)

def Buffers.bytes {n : Nat} (b : Buffers n) :=
  2 * n + ∑ i : Fin 4, (8 * b.old i + 8 * b.next i)

theorem scratch_bound {n : Nat} (b : Buffers n) : b.bytes ≤ scratch n := by
  have steps : (∑ i : Fin 4, (8 * b.old i + 8 * b.next i)) ≤
      ∑ _ : Fin 4, 16 * requestCeiling 4 n :=
    Finset.sum_le_sum fun i _ => relocation (b.requests i)
  simpa [Buffers.bytes, scratch, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using Nat.add_le_add_left steps (2*n)

end RegexRel.SourceMatch.NfaReserve
