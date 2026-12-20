module
public import RegexRel.SourceMatch.NfaReserveTrace

/-!
# Auxiliary payload bound at the pinned NFA entry

The finite trace supplies the actual insertions and the full table.
Each initial segment of those insertions replays the physical table
with the same hash. A refusal is charged only in the step scratch,
and no terminal timing or success assumption is required.
-/
@[expose] public section
namespace RegexRel.SourceMatch.NfaReserve

open MatchRelC3Timed (Invocation)
open RustNfaArena (Resources interpret)
open RustNfaMatch (Report Key)
open RustPublicParsedMatch (sourceWord)
open Seen (Table Hash Valid project)
open Timed (History Action Output)

variable {rs : Resources} {x : Invocation} {r : Report} {hash : Hash}
  {out : Output Table} {files : NfaPin.Files} {p : MatchRelA1MirDecode.Lookup}

def cold (hash : Hash) (keys : List Key) := replay hash (Seen.calls hash).new keys

theorem cold_keys (hash : Hash) (keys : List Key) :
    Valid hash (cold hash keys) ∧ project (cold hash keys) = keys.toFinset := by
  have h := replay_keys hash (Seen.calls hash).new (Seen.laws hash).newValid keys
  exact ⟨h.1,h.2.trans (Finset.empty_union _)⟩

def charge (x : Invocation) (hash : Hash) (t : Table) (pending : Key)
    (buffers : Buffers x.graph.states.length) :=
  buffers.bytes + relocating hash t pending + x.subject.utf8ByteSize + 11

def Within (x : Invocation) (hash : Hash) (t : Table) :=
  ∀ pending, Graph.KeySafe x.graph pending →
    ∀ buffers, charge x hash t pending buffers ≤ peak x

theorem within {t : Table} (valid : Valid hash t) (stored : project t ⊆ r.position.seen)
    (bound : r.position.seen.card ≤ Seen.limit x)
    (safe : ∀ k ∈ r.position.seen, Graph.KeySafe x.graph k) : Within x hash t := by
  intro pending next buffers
  have first := scratch_bound buffers
  have second := relocating_bound valid stored bound safe next
  unfold charge peak
  omega

structure Bound (x : Invocation) (hash : Hash) (r : Report) (out : Output Table) : Prop where
  width : peak x < 2^63
  count : 1 + (out.trace.filterMap Action.installed).length ≤ Seen.limit x
  resident : ∀ key ∈ project out.live.state.seen, Graph.KeySafe x.graph key
  prefixes : ∃ seed, Graph.KeySafe x.graph seed ∧
    let allKeys := seed :: out.trace.filterMap Action.installed
    cold hash allKeys = out.live.state.seen ∧
    ∀ front rest, allKeys = front ++ rest → Within x hash (cold hash front)
  stages : ∀ t, Stage x r hash t → Within x hash t
  validator : ∀ buffers : Buffers x.graph.states.length, buffers.bytes ≤ scratch x.graph.states.length ∧
    buffers.bytes + x.subject.utf8ByteSize + 11 ≤ peak x
  steps : Graph.PrefixStorage x.graph x.subject x.slots
  stack : ∀ seeds done work, RustNfaClosure.Invariant x.graph seeds done work →
    work.pending.length ≤ x.graph.states.length ∧
    work.marks.length = x.graph.states.length

theorem bound (h : Envelope rs x) {f mem o}
    (e : NfaEvidence files f mem hash x 64 r out o) : Bound x hash r out := by
  have executed := e.executed
  unfold NfaPin.sourceWorker at executed
  cases linked : NfaPin.link files f mem with
  | none => simp [linked] at executed
  | some m =>
    rw [linked,Option.map_some,Option.some.injEq] at executed
    obtain ⟨start,first,full⟩ := start_replay executed
    obtain ⟨seed,started,history⟩ := Timed.run_history (Seen.laws hash) executed
    cases Option.some.inj (first.symm.trans started)
    change History x.cap {start} out.trace (project out.live.state.seen) at history
    rw [e.services.installed] at history
    obtain ⟨count, safe⟩ := final_keys (platform h) e.exactStop history
    have exactSeen := history.installed_keys
    have length := exactSeen.2
    rw [Finset.card_singleton] at length
    have firstSafe := safe start (by rw [exactSeen.1]; simp)
    refine ⟨peak_width h, length.symm.le.trans count, ?_, ⟨start,firstSafe,full,?_⟩,
      fun _ stage => within stage.1 (stage_subset stage) count safe, ?_,
      e.storage.paths _ h.slots, ?_⟩
    · rw [e.services.installed]
      exact safe
    · intro front rest eq
      apply within (cold_keys hash front).1 _ count safe
      have all : project (cold hash (front ++ rest)) = r.position.seen := by
        rw [← eq]
        exact (congrArg project full).trans e.services.installed
      rw [← all, (cold_keys ..).2, (cold_keys ..).2, List.toFinset_append]
      exact Finset.subset_union_left
    · intro buffers
      have upper := scratch_bound buffers
      exact ⟨upper, by unfold peak; omega⟩
    · intro seeds done work inv
      have size := RustNfaClosure.count_bound inv
      exact ⟨by omega, inv.size⟩

/-- This entry derives both the M7 platform certificate and a joint
payload inequality for every insertion prefix and independent replay. -/
theorem source (pin : NfaPin.load files = some p) (h : Envelope rs x)
    (hash : Hash) (swapped : Bool) :
    ∃ r out o, NfaEvidence files binary (Edges.packed swapped) hash x 64 r out o ∧
      Bound x hash r out ∧ NfaProfile.Verdict x
        (sourceWord x.subject ∈ (interpret x.graph h.wf).toMathlib.accepts) out.live.report := by
  obtain ⟨r,out,o,e,verdict⟩ := timed_nfa_concrete pin (platform h) hash swapped
  exact ⟨r,out,o,e,bound h e,verdict⟩

open ServiceExample (input)

theorem instance_envelope : Envelope ⟨1,1,1⟩ input where
  wf := ServiceExample.platform.wf
  slots := ServiceExample.platform.slots
  nodes := by decide +kernel
  edges := by decide +kernel
  bytes := by decide +kernel
  cap := ServiceExample.platform.cap
  deadline := ServiceExample.platform.deadline
  duration := ServiceExample.platform.duration

theorem instance_bytes :
    Seen.limit input = 2 ∧ scratch input.graph.states.length = 258 ∧
    cache input.graph.states.length (Seen.limit input) = 536 ∧ peak input = 807 := by
  decide +kernel

/-- With one constant hash and four distinct singleton keys, ignoring
the old bucket array would miss 256 bytes at the fifth insertion. -/
theorem relocation_control :
    let hash := ServiceExample.hash
    let t := cold hash [[0],[1],[2],[3]]
    t.capacity = 4 ∧ (Seen.reserveOne hash t).capacity = 8 ∧
    relocating hash t [4] = 808 ∧
    64 * (Seen.reserveOne hash t).capacity + payload (project t) + 8 = 552 ∧
    relocating hash t [4] ≤ cache 5 5 := by
  decide +kernel

end RegexRel.SourceMatch.NfaReserve
