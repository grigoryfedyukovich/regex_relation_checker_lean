module

public import RegexRel.SourceMatch.Subject
public import RegexRel.SourceMatch.GraphBorrow

/-! # Addressability certificate for a precompiled graph and input -/

@[expose] public section
namespace RegexRel.SourceMatch.Graph

open RustPublicParsedMatch (sourceWord)
open RustParserStream (currentOffset)
open RustNfaArena (Nfa NfaWF Resources edgeCount)
open RustNfaSubset (Canonical)
open MatchRelC1NfaResource

/-- One shared growth ceiling applies to the destination worklist, the
epsilon stack and the ascending output vector. -/
theorem growth {g : Nfa} (layout : ArenaLayouts g.states) {old proposed : Nat}
    (next : old + 1 ≤ g.states.length)
    (policy : proposed ≤ max 4 (max (old + 1) (2 * old))) :
    FitsLayout 8 proposed ∧ FitsWord (2 * old) ∧ FitsWord (old + 1) := by
  have oldFit : FitsLayout 8 old :=
    layout_mono ((Nat.le_of_succ_le next).trans (exact_request_le_ceiling 4 _)) layout.subsets
  exact ⟨layout_mono (push_request_le_ceiling next policy) layout.subsets,
    push_arithmetic (by decide) oldFit (le_refl _)⟩

structure SafeMove (g : Nfa) (slots : Nat) (ids : List Nat) (ch : Scalar) : Prop where
  input : KeySafe g ids
  targets : ∃ targets, RustNfaStep.targets g slots ch ids = some targets ∧
    targets.Nodup ∧ targets.length ≤ g.states.length ∧
    FitsLayout 8 (requestCeiling 4 targets.length) ∧
    (∀ id ∈ targets, Cell 1 g.states.length id) ∧
    ∃ next, RustNfaSubset.closureSubset g slots targets = some next ∧
      RustNfaStep.step g slots ids ch = some next ∧ KeySafe g next

theorem move {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (layout : ArenaLayouts g.states)
    {slots : Nat} (room : g.states.length ≤ slots) {ids : List Nat}
    (canon : Canonical g.states.length ids) (ch : Scalar) : SafeMove g slots ids ch := by
  obtain ⟨targets, ran, distinct, inside, _⟩ :=
    RustNfaStep.targets_contract wf slots room ch ids canon.2
  have count := MatchRelA4ArrayReach.vector_fits distinct inside
  obtain ⟨next, closed, ordered, _⟩ :=
    RustNfaSubset.closure_canonical rs g wf slots room targets inside
  exact ⟨key_safe layout canon, targets, ran, distinct, count,
    layout_mono (request_ceiling_mono count) layout.subsets,
    fun id h => cell (by decide) layout.marks (inside id h), next, closed,
    by simp [RustNfaStep.step, ran, closed], key_safe layout ordered⟩

/-- This accounts for all prefixes, including any successor which is
computed before a capacity refusal. No worker execution is assumed. -/
def PrefixStorage (g : Nfa) (s : String) (slots : Nat) : Prop :=
  ∃ start path, RustNfaStep.startSubset g slots = some start ∧
    RustNfaMatch.prefixStates g slots (sourceWord s) start = some path ∧
    path.length = s.length + 1 ∧ FitsWord path.length ∧
    ∀ ids ∈ path, KeySafe g ids ∧ ∀ ch, SafeMove g slots ids ch

theorem prefix_storage {rs : Resources} {g : Nfa} (wf : NfaWF rs g)
    (layout : ArenaLayouts g.states) {s : String} (bytes : s.utf8ByteSize < 2^63)
    {slots : Nat} (room : g.states.length ≤ slots) : PrefixStorage g s slots := by
  obtain ⟨start, started, canonical, _⟩ := RustNfaStep.startSubset_contract wf slots room
  obtain ⟨path, computed, route, valid⟩ := RustNfaMatch.checked_prefix_states
    (word := sourceWord s) wf room canonical
  have len := RustNfaMatch.route_count route
  rw [MatchSubjectIdentity.source_length] at len
  have width : s.length ≤ s.utf8ByteSize := (MatchSubjectIdentity.source_length s).symm.le.trans
    (MatchRelA3Counters.scalar_count_le_utf8_bytes s)
  exact ⟨start, path, started, computed, len, by unfold FitsWord; omega,
    fun ids h => ⟨key_safe layout (valid ids h), move wf layout room (valid ids h)⟩⟩

structure Represented (g : Nfa) (s : String) : Prop where
  layout : ArenaLayouts g.states
  stateWord : FitsWord g.states.length
  entry : Cell 48 g.states.length g.start
  accept : Cell 48 g.states.length g.accept
  rows : ∀ i (h : i < g.states.length), RowSafe g i g.states[i]
  labels : ∀ swapped, Edges.Represents (Edges.packed swapped) g
  work : ∀ seeds done work, RustNfaClosure.Invariant g seeds done work →
    FitsLayout 1 work.marks.length ∧ FitsLayout 8 (requestCeiling 4 work.pending.length)
  reserve : ∀ old proposed, old + 1 ≤ g.states.length →
    proposed ≤ max 4 (max (old + 1) (2 * old)) →
    FitsLayout 8 proposed ∧ FitsWord (2 * old) ∧ FitsWord (old + 1)
  input : FitsLayout 1 s.utf8ByteSize
  counter : FitsWord (s.length + 1)
  cursor : ∀ i, i ≤ s.length →
    (⟨currentOffset s i⟩ : String.Pos.Raw).IsValid s ∧
    i ≤ currentOffset s i ∧ currentOffset s i ≤ s.utf8ByteSize ∧
    (UInt64.ofNat i).toNat = i ∧ (UInt64.ofNat (currentOffset s i)).toNat = currentOffset s i
  paths : ∀ slots, g.states.length ≤ slots → PrefixStorage g s slots
  allMoves : ∀ slots, g.states.length ≤ slots →
    ∀ ids, Canonical g.states.length ids → ∀ ch, SafeMove g slots ids ch

theorem represent {rs : Resources} {g : Nfa} {s : String} (wf : NfaWF rs g)
    (plan : PlanLayouts g.states.length (edgeCount g.states)) (bytes : s.utf8ByteSize < 2^63) :
    Represented g s := by
  have layout := arena_layouts plan (le_refl _) (le_refl _) wf.labels
  have width : s.length ≤ s.utf8ByteSize := (MatchSubjectIdentity.source_length s).symm.le.trans
    (MatchRelA3Counters.scalar_count_le_utf8_bytes s)
  exact ⟨layout, layout_capacity_word (by decide) layout.states,
    cell (by decide) layout.states wf.startValid, cell (by decide) layout.states wf.acceptValid,
    row_safe wf layout, Edges.packed_valid wf, fun _ _ _ h => closure_worklist_layouts layout h,
    fun _ _ h p => growth layout h p, by simpa only [FitsLayout, Nat.one_mul] using bytes,
    by unfold FitsWord; omega, fun _ h => Subject.cursor_bounds s h bytes,
    fun _ room => prefix_storage wf layout bytes room,
    fun _ room _ canon => move wf layout room canon⟩

/-- With a clear target bit there is space for the pending push. The
proof counts the fresh ID together with every queued and processed ID. -/
theorem fresh_capacity {g : Nfa} {s : String} (rep : Represented g s)
    {seeds done : List Nat} {work : RustNfaClosure.Worklist}
    (inv : RustNfaClosure.Invariant g seeds done work) {id : Nat}
    (valid : id < g.states.length) (clear : work.marks[id]? = some false) :
    work.pending.length + 1 ≤ g.states.length ∧
    ∀ proposed, proposed ≤ max 4 (max (work.pending.length + 1) (2 * work.pending.length)) →
      FitsLayout 8 proposed ∧ FitsWord (2 * work.pending.length) ∧
      FitsWord (work.pending.length + 1) := by
  have fresh : id ∉ work.pending ++ done := by
    intro mem
    have marked := (inv.visible id).mpr mem
    exact Bool.false_ne_true (Option.some.inj (clear.symm.trans marked))
  have bound := MatchRelA4ArrayReach.vector_fits (List.nodup_cons.mpr ⟨fresh, inv.unique⟩)
    (count := g.states.length) (by
      intro other seen
      rcases List.mem_cons.mp seen with rfl | h
      · exact valid
      · exact inv.bounded other h)
  rw [List.length_cons, List.length_append] at bound
  have room : work.pending.length + 1 ≤ g.states.length := by omega
  exact ⟨room, fun _ => rep.reserve _ _ room⟩

namespace Controls
open RustNfaArena (checkNfa checkNfa_iff)
open RustNfaArena.Controls (oneState limits crossingLabel)

def dangling : Nfa := ⟨[⟨[], [⟨crossingLabel, 1⟩]⟩], 0, 0⟩

theorem dangling_rejected :
    ¬ NfaWF limits dangling ∧ dangling.states.toArray[1]? = none ∧
    (Array.replicate dangling.states.length false)[1]? = none := by
  rw [← checkNfa_iff]
  decide +kernel

theorem one_state_witness : Represented oneState "a雪" := by
  refine represent ((checkNfa_iff limits oneState).mp (by decide +kernel)) ?_ (by decide +kernel)
  constructor <;> unfold FitsLayout <;> decide +kernel

end Controls
end RegexRel.SourceMatch.Graph
