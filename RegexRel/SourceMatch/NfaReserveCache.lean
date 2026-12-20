module
public import RegexRel.SourceMatch.NfaReserveLayout

/-! # Rehash and key payload at any prefix of the physical worker trace -/
@[expose] public section
namespace RegexRel.SourceMatch.NfaReserve

open MatchRelC3Timed (Invocation)
open RustNfaArena (Resources)
open RustNfaMatch (Report Key)
open RustPublicParsedMatch (sourceWord)
open Seen (Table Hash Valid project reserveOne copyWords)
open Timed (History Action)

variable {x : Invocation} {rs : Resources} {r : Report} {hash : Hash}
  {trace : List Action} {keys final : Finset Key}

/-- This includes the zero-cap seed. Only the insert branch can change
the cardinality, and that branch has checked the cap. -/
theorem history_bound {cap : Nat} (h : History cap keys trace final)
    (initial : keys.card ≤ max 1 cap) : final.card ≤ max 1 cap := by
  induction h with
  | done | timeout | refuse => exact initial
  | hit _ _ _ _ ih => exact ih initial
  | insertKey fresh room _ _ _ ih =>
    exact ih (by rw [Finset.card_insert_of_notMem fresh]; omega)

/-- Read the key sizes back from the exact charged prefix. These are
the physically installed keys, even for timeout and fresh refusal. -/
theorem final_keys (p : Platform rs x 64) (exactStop : NfaProfile.Exact x r)
    {start : Key} (history : History x.cap {start} trace r.position.seen) :
    r.position.seen.card ≤ Seen.limit x ∧
      ∀ key ∈ r.position.seen, Graph.KeySafe x.graph key := by
  obtain ⟨first, keys, began, path, installed⟩ := exactStop.installed
  obtain ⟨initial, same, canonical, _⟩ := RustNfaStep.start_semantic p.wf _ p.slots
  cases Option.some.inj (same.symm.trans began)
  obtain ⟨ordered,computed,route,valid⟩ :=
    RustNfaMatch.checked_prefix_states
      (word := (sourceWord x.subject).take r.position.cursor) p.wf p.slots canonical
  cases Option.some.inj (computed.symm.trans path)
  have size := RustNfaMatch.route_count route
  rw [List.length_take,MatchSubjectIdentity.source_length] at size
  have cap := history_bound history (by simp)
  refine ⟨le_min cap ?_, ?_⟩
  · rw [installed]
    exact (List.toFinset_card_le _).trans (by omega)
  · rw [installed]
    intro key mem
    exact Graph.key_safe (Graph.represent p.wf p.plan p.bytes).layout
      (valid key (List.mem_toFinset.mp mem))

def payload (keys : Finset Key) := ∑ k ∈ keys, 8 * (copyWords k).size

/-- Descriptors and bucket metadata are charged twice. Rehashing moves
each key and its backing storage stays unique. One additional fresh key
can already have been cloned before insertion. -/
def relocating (hash : Hash) (t : Table) (pending : Key) :=
  64 * t.capacity + 64 * (reserveOne hash t).capacity + payload (project t) +
    8 * (copyWords pending).size

theorem relocating_bound {t : Table} {pending : Key}
    (valid : Valid hash t) (stored : project t ⊆ final)
    (bound : final.card ≤ Seen.limit x)
    (safe : ∀ k ∈ final, Graph.KeySafe x.graph k) (next : Graph.KeySafe x.graph pending) :
    relocating hash t pending ≤ cache x.graph.states.length (Seen.limit x) := by
  have count : t.rows.length = (project t).card := (Seen.laws hash).lenExact _ valid
  have cap := (Finset.card_le_card stored).trans bound
  have sizes : payload (project t) ≤ (Seen.limit x) * (8 * x.graph.states.length) := by
    have sum : payload (project t) ≤ ∑ _ ∈ project t, 8 * x.graph.states.length := by
      apply Finset.sum_le_sum
      intro k h
      have ok := safe k (stored h)
      rw [ok.cloneSize]
      exact Nat.mul_le_mul_left _ ok.size
    rw [Finset.sum_const, nsmul_eq_mul] at sum
    exact sum.trans (Nat.mul_le_mul_right _ cap)
  have before := valid.2.2
  obtain ⟨reserved, _, len, _, _⟩ := Seen.reserve_exact hash t valid
  have after := reserved.2.2
  have pendingSize := next.size
  unfold relocating cache
  rw [next.cloneSize]
  omega

/-- An intermediate table has a continuation of the installed-key
history. The empty table is also charged before seed insertion. -/
def Stage (x : Invocation) (r : Report) (hash : Hash) (t : Table) : Prop :=
  Valid hash t ∧ (project t = ∅ ∨ ∃ suffix, History x.cap (project t) suffix r.position.seen)

theorem stage_subset {t : Table} (stage : Stage x r hash t) : project t ⊆ r.position.seen := by
  rcases stage.2 with before | ⟨_, h⟩
  · rw [before]
    exact Finset.empty_subset _
  · have later := h.installed_keys.1
    exact later.symm ▸ Finset.subset_union_left

end RegexRel.SourceMatch.NfaReserve
