module

public import RegexRel.SourceRelation.Checked.NativeStorage
import RegexRel.RustCostedBuilderPreflightBudget
import RegexRel.RustNfaLabelBudget

/-! Search storage depends on the combined width of the actual operands
and the discovery cap. The peak charges independently owned subset
arrays, table relocation, representative collection and witness recovery.
Validator scratch is charged after release of the search tables. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open Resource.LiveStorage
open RustSearchMachine (Query Profile stateCount)
open RustNfaArena (Arena Resources edgeCount)
open RustNfaOutgoing (intervals labels)
open RegexAbsenceCertificate (Prepared compileOperand prepare)
open RegexScalarCodec (QueryInput)

/-- A pair of subset allocations pays the initial capacity charge twice.
The variable part charges the actual sum of the operand widths. -/
def keyBound (p : Policy) (states : Nat) : Nat :=
  p.layout.usize * (2 * p.vector.initialSlots + p.vector.slotsPerEntry * states)

def stepBound (p : Policy) (states : Nat) : Nat :=
  6 * subsetPayload p states + 2 * p.vector.resizing p.layout.boolean states

def labelBound (states : Nat) : Nat := 2 * states

def intervalBound (states : Nat) : Nat := 0x110000 * labelBound states

def fanoutBound (states : Nat) : Nat := 2 + 2 * intervalBound states

def scanBound (p : Policy) (states labels endpoints : Nat) : Nat :=
  SearchStorage.iterator p labels endpoints + max (stepBound p states) (2 * keyBound p states)

def validatorBound (p : Policy) (states witnessBytes : Nat) : Nat :=
  p.vector.resizing 1 witnessBytes + 2 * p.vector.resizing 1 11 +
    2 * keyBound p states + stepBound p states

def searchEnvelope (p : Policy) (states labels endpoints cap : Nat) : Nat :=
  let letters := cap - 1
  let witnessBytes := 4 * letters
  max (SearchStorage.tables p cap + (cap + cap) * keyBound p states +
    max (scanBound p states labels endpoints) (reconstruction p letters witnessBytes))
    (validatorBound p states witnessBytes)

def searchBound (p : Policy) (states cap : Nat) : Nat :=
  searchEnvelope p states (labelBound states) (fanoutBound states) cap

theorem key_le (p : Policy) (q : Query) :
    SearchStorage.key p q ≤ keyBound p (stateCount q) := by
  cases q with
  | single g =>
    apply Nat.mul_le_mul_left
    simp only [Growth.slots, stateCount]
    omega
  | product _ l r =>
    apply Nat.le_of_eq
    simp [SearchStorage.key, keyBound, Growth.frozen, Growth.slots, stateCount, Nat.two_mul,
      Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]

theorem validation_le (p : Policy) (q : Query) (bytes : Nat) :
    validation p q bytes ≤ validatorBound p (stateCount q) bytes := by
  rw [validation, SearchStorage.key_double]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (key_le p q)) _) _

theorem search_le (p : Policy) (q : Query) (cap labels endpoints : Nat)
    (refs : labelCeiling q ≤ labels) (fan : RustSearchResources.fanout q ≤ endpoints) :
    SearchStorage.peak p q cap ≤ searchEnvelope p (stateCount q) labels endpoints cap := by
  have iter := Nat.add_le_add (p.vector.resizing_mono p.layout.labelRef refs)
    (Nat.mul_le_mul_left 2 (p.vector.resizing_mono p.layout.scalar fan))
  have slot := max_le_max (Nat.le_refl (stepWorkspace p q))
    (Nat.mul_le_mul_left 2 (key_le p q))
  exact max_le_max (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left (cap + cap) (key_le p q)) _)
    (max_le_max (Nat.add_le_add iter slot) (Nat.le_refl _))) (validation_le p q _)

private theorem labels_le_edges (a : Arena) : (labels a).length ≤ edgeCount a := by
  induction a with
  | nil => simp [labels, edgeCount]
  | cons row rest ih =>
    simp only [labels, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    simp only [edgeCount, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem compiled_counts {rs : Resources} {expr : RustAstAdapter.Expr}
    {c : RustNfaBackend.Compiled} (ran : compileOperand rs expr = some c) :
    c.nfa.states.length ≤ rs.stateSlots ∧
      (labels c.nfa.states).length ≤ labelBound c.nfa.states.length ∧
      intervals (labels c.nfa.states) ≤ intervalBound c.nfa.states.length := by
  unfold compileOperand at ran
  split at ran
  next admitted =>
    obtain ⟨g, built, wf, states, edges, _⟩ := RustNfaCompile.from_expr_contract rs expr
      ((RustPublicInput.check_direct_ast_exact rs expr).mp admitted.1) admitted.2
    have checked := (RustNfaArena.checkNfa_iff rs g).mpr wf
    simp only [RustNfaBackend.compile, built, Bind.bind, Option.bind_some, checked, ↓reduceDIte] at ran
    have edge : edgeCount g.states ≤ 2 * g.states.length := by
      rw [edges, states]
      exact RustNfaCompile.uniform_edge_bound _ _
    have labelsFit : RustNfaLabelBudget.Fits 0x110000 g.states := by
      intro row member t used
      exact RustCostedBuilderPreflightBudget.unicode_label_length_bound t.label (wf.labels row member t used)
    have count := (RustNfaLabelBudget.arena_intervals 0x110000 g.states labelsFit).trans
      (Nat.mul_le_mul_left _ edge)
    obtain rfl := Option.some.inj ran.symm
    exact ⟨wf.stateSlots,(labels_le_edges _).trans edge,count⟩
  · contradiction

/-- Both stored widths come from the completed automata. The per-operand
slot cap is used only to bound the maximum possible width. -/
theorem prepared_search_counts {rs : Resources} {q : QueryInput} {b : Prepared}
    (ran : prepare rs q = some b) :
    stateCount b.query ≤ 2 * rs.stateSlots ∧
      labelCeiling b.query ≤ labelBound (stateCount b.query) ∧
      RustSearchResources.globalIntervals b.query ≤ intervalBound (stateCount b.query) := by
  cases q with
  | single a =>
    unfold prepare at ran
    obtain ⟨g,built,eq⟩ := Option.bind_eq_some_iff.mp ran
    obtain rfl := Option.some.inj eq.symm
    obtain ⟨size,refs,ends⟩ := compiled_counts built
    exact ⟨size.trans (by omega),refs,ends⟩
  | paired kind l r =>
    unfold prepare at ran
    obtain ⟨a,left,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b,right,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj eq.symm
    obtain ⟨leftSize,leftRefs,leftEnds⟩ := compiled_counts left
    obtain ⟨rightSize,rightRefs,rightEnds⟩ := compiled_counts right
    simp only [stateCount,labelCeiling,RustSearchResources.globalIntervals]
    simp only [intervalBound,labelBound] at leftRefs rightRefs leftEnds rightEnds ⊢
    omega

theorem search_le_prepared (p : Policy) (cap : Nat) {rs : Resources} {q : QueryInput} {b : Prepared}
    (ran : prepare rs q = some b) :
    SearchStorage.peak p b.query cap ≤ searchBound p (stateCount b.query) cap := by
  obtain ⟨_,refs,ends⟩ := prepared_search_counts ran
  exact search_le p b.query cap _ _ refs (Nat.add_le_add_left (Nat.mul_le_mul_left _ ends) _)

private theorem frozen_mono (g : Growth) (stride : Nat) {a b : Nat} (le : a ≤ b) :
    g.frozen stride a ≤ g.frozen stride b :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)

theorem tableBound_mono (p : Policy) {lo hi : Nat} (le : lo ≤ hi) :
    SearchStorage.tables p lo ≤ SearchStorage.tables p hi := by
  have arena := frozen_mono p.vector p.layout.nodeRow le
  have table := frozen_mono p.hash p.layout.hashRow (Nat.add_le_add_right le 1)
  have queue := frozen_mono p.vector p.layout.usize le
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add arena table) queue)
    (max_le_max arena (max_le_max table queue))

theorem searchEnvelope_mono (p : Policy) {s t l r e f lo hi : Nat}
    (states : s ≤ t) (labels : l ≤ r) (endpoints : e ≤ f) (caps : lo ≤ hi) :
    searchEnvelope p s l e lo ≤ searchEnvelope p t r f hi := by
  have key : keyBound p s ≤ keyBound p t :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ states) _)
  have step : stepBound p s ≤ stepBound p t :=
    Nat.add_le_add (Nat.mul_le_mul_left 6 (p.vector.resizing_mono p.layout.usize states))
      (Nat.mul_le_mul_left 2 (p.vector.resizing_mono p.layout.boolean states))
  have scan := Nat.add_le_add (Nat.add_le_add (p.vector.resizing_mono p.layout.labelRef labels)
    (Nat.mul_le_mul_left 2 (p.vector.resizing_mono p.layout.scalar endpoints)))
    (max_le_max step (Nat.mul_le_mul_left 2 key))
  have letters : lo - 1 ≤ hi - 1 := Nat.sub_le_sub_right caps _
  have bytes := Nat.mul_le_mul_left 4 letters
  have valid : validatorBound p s (4 * (lo - 1)) ≤ validatorBound p t (4 * (hi - 1)) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (p.vector.resizing_mono 1 bytes) _)
      (Nat.mul_le_mul_left 2 key)) step
  exact max_le_max (Nat.add_le_add
    (Nat.add_le_add (tableBound_mono p caps) (Nat.mul_le_mul (Nat.add_le_add caps caps) key))
    (max_le_max scan (SearchStorage.reconstruction_mono p letters bytes))) valid

theorem searchBound_mono (p : Policy) {s t lo hi : Nat} (states : s ≤ t) (caps : lo ≤ hi) :
    searchBound p s lo ≤ searchBound p t hi := by
  have labels := Nat.mul_le_mul_left 2 states
  have ends := Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 0x110000 labels)) 2
  exact searchEnvelope_mono p states labels ends caps

theorem searchBound_native_lt {states cap : Nat}
    (width : states ≤ 2 * 2 ^ 20) (slots : cap ≤ 2 ^ 20) :
    searchBound NativeStorage.policy states cap < 2 ^ 60 :=
  (searchBound_mono _ width slots).trans_lt (by decide +kernel)

theorem search_native_check {b : Prepared} {input : QueryInput} {rs : Resources} {cap : Nat}
    (prepared : prepare rs input = some b) (counts : Resource.prepareCheck cap b = true)
    (width : rs.stateSlots ≤ 2 ^ 20) (slots : cap ≤ 2 ^ 20) :
    SearchStorage.check NativeStorage.policy b cap
      (searchBound NativeStorage.policy (stateCount b.query) cap) = true := by
  have peak := search_le_prepared NativeStorage.policy cap prepared
  have actual := (prepared_search_counts prepared).1.trans (Nat.mul_le_mul_left 2 width)
  have bound := searchBound_native_lt actual slots
  exact (SearchStorage.check_iff ..).mpr
    ⟨counts,NativeStorage.adequate,
      peak.trans ((Nat.le_of_lt bound).trans (by decide +kernel)),peak⟩

/-- The reachable hash-table histories include both allocations during
growth. Control groups and padding are charged by the native policy. -/
theorem search_tables_le (p : Bool) {a : SearchStorage.Buffers} {pad oldPad states cap : Nat}
    (reachable : NativeStorage.Reachable cap a) (current : pad ≤ 15) (old : oldPad ≤ 15) :
    NativeStorage.allocated p a pad oldPad ≤ searchBound NativeStorage.policy states cap := by
  apply (reachable.tables p current old).trans
  unfold searchBound searchEnvelope
  dsimp only
  omega

theorem search_native_step {b : Prepared} {input : QueryInput} {rs : Resources} {cap : Nat}
    {before : RustSearchInit.State b.query} {source : RustSearchMachine.Key b.query}
    {sets : SearchStorage.Sets} (prepared : prepare rs input = some b)
    (ready : RustSearchExpand.Ready b.profile cap before) (valid : RustSearchMachine.Valid b.query source)
    (read : RustSearchExpand.outgoing b.query source = some sets) :
    NativeStorage.Bounded cap before.store sets
      (searchBound NativeStorage.policy (stateCount b.query) cap) :=
  NativeStorage.checked_step ready valid read (search_le_prepared NativeStorage.policy cap prepared)

/-- The validator keeps the witness allocation and its own step scratch.
The validator's cut uses the same width bound as the search. -/
theorem search_validator_le (p : Policy) (q : Query) (cap : Nat) {bytes : Nat}
    (fits : bytes ≤ 4 * (cap - 1)) :
    validation p q bytes ≤ searchBound p (stateCount q) cap :=
  (SearchStorage.validation_mono p q fits).trans ((validation_le p q _).trans (le_max_right _ _))

theorem search_validator_replay (p : Policy) {q : Query} (profile : Profile q)
    (cap : Nat) (word : List Scalar) (fits : word.length < cap) :
    SearchStorage.Replay p word (searchBound p (stateCount q) cap) q profile := by
  apply SearchStorage.validation_replay p profile word
  exact search_validator_le p q cap ((RustCostedResources.witness_byte_bound word).trans
    (Nat.mul_le_mul_left 4 (by omega)))

end RegexRel.SourceRelation.Checked.Peak
