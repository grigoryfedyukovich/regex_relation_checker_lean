module

public import RegexRel.RustSearchOrder

@[expose] public section

namespace RegexRel.RustSearchFound

open RustSearchMachine RustSearchWitness RustSearchStorage RustSearchCoverage RustSearchOrder
open RustSearchInit (State)
open RustSearchExpand (Ready)
open RustSearchDriver (Report)
open RustAstAdapter
open RustNfaArena (Nfa interpret)

def RejectedBefore {query : Query} (profile : Profile query) (store : Store query) (next : Nat) : Prop :=
  ∀ id node, id < next → nodeAt store id = some node →
    semanticBad query profile (meaning query node.key) = false

private theorem transfer_rejected {query : Query} {profile : Profile query}
    {before after : State query} {next : Nat}
    (inside : next ≤ before.store.nodes.length)
    (frame : RustSearchExpand.PrefixCells before after)
    (rejected : RejectedBefore profile before.store next) :
    RejectedBefore profile after.store next := by
  intro id node prior read
  exact rejected id node prior ((frame.2 id (prior.trans_le inside)).symm.trans read)

structure FoundCut {query : Query} (profile : Profile query) (cap : Nat)
    (state : State query) (word : List Scalar) where
  head : Nat
  node : Node query
  ready : Ready profile cap state
  read : nodeAt state.store head = some node
  built : reconstruct state.store head = some word
  hit : semanticBad query profile (meaning query node.key) = true
  order : ArenaOrder state.store
  minima : MinimumKeys profile state.store
  expanded : ExpandedBefore profile state.store head
  rejected : RejectedBefore profile state.store head

theorem observed_found_cut {query : Query} {profile : Profile query} {cap deadline : Nat}
    {clock : RustSearchExpand.ObservationSupply} {before : State query} {next : Nat}
    {report : Report query} {word : List Scalar}
    (trace : RustSearchDriver.DriverTrace profile cap deadline clock before next report)
    (isFound : report.reason = .found word)
    (order : ArenaOrder before.store) (layer : NextLayer before.store next)
    (previous : GeneratedBefore before.store next) (minima : MinimumKeys profile before.store)
    (expanded : ExpandedBefore profile before.store next)
    (rejected : RejectedBefore profile before.store next) :
    Nonempty (FoundCut profile cap report.after word) := by
  induction trace with
  | exhausted _ _ _ _ _ => cases isFound
  | headTimeout _ _ => cases isFound
  | expansionTimeout _ _ _ _ => cases isFound
  | stateLimit _ _ _ _ => cases isFound
  | @found before active next actual node pop read rebuilt hit =>
    have same := RustSearchDriver.Stop.found.inj isFound
    subst actual
    obtain ⟨size, frame⟩ := head_cells pop
    exact ⟨⟨next, node, pop.ready, read, rebuilt, hit,
      arena_order_through_frame pop.beforeReady.parents size frame order,
      minimum_through_frame pop.beforeReady.parents size frame minima,
      head_preserves_expanded pop expanded,
      transfer_rejected pop.present.le frame rejected⟩⟩
  | @advance before active after next report node labels pop read miss outgoing scan _ ih =>
    obtain ⟨word, inspected⟩ := active_after_pop pop (ordered_depth _ order) layer read
    obtain ⟨sameSize, polled⟩ := head_cells pop
    have startsOrdered := arena_order_through_frame pop.beforeReady.parents sameSize polled order
    have priorMinimum := minimum_through_frame pop.beforeReady.parents sameSize polled minima
    have history : Produced active.store next (RustSearchExpand.representatives labels) := by
      intro id node parent letter stored incoming
      have present := (List.getElem?_eq_some_iff.mp stored).1
      rw [sameSize] at present
      exact Or.inl (previous id node parent letter ((polled.2 id present).symm.trans stored) incoming)
    obtain ⟨done, ordered, origins, finalMinimum, explored⟩ :=
      scan_order scan node word inspected startsOrdered history (representatives_order labels)
        priorMinimum (head_preserves_expanded pop expanded) labels [] outgoing rfl (by simp [Marked])
    obtain ⟨_, kept, _⟩ := scan_certified scan node word inspected
    have prior := transfer_rejected pop.present.le (polled.trans kept) rejected
    have nextRejected : RejectedBefore profile after.store (next + 1) := by
      intro id entry earlier stored
      by_cases priorId : id < next
      · exact prior id entry priorId stored
      · have head : id = next := by omega
        subst id
        have equal := Option.some.inj (done.node.symm.trans stored)
        subst entry
        exact miss
    exact ih isFound ordered (next_layer_after_scan done) (completed_generated_before origins)
      finalMinimum explored nextRejected

theorem through_found_depth {query : Query} {profile : Profile query} {cap : Nat}
    {state : State query} {found : List Scalar} (cut : FoundCut profile cap state found) :
    ∀ alternative key, alternative.length ≤ found.length →
      execute query profile alternative = some key → key ≠ dead query → key ∈ state.store.visited := by
  intro candidate
  induction candidate using List.reverseRecOn with
  | nil =>
    intro key _ ran _
    have existsNode := (List.getElem?_eq_some_iff.mp cut.read).1
    let root := state.store.nodes[0]'(by omega)
    have there : nodeAt state.store 0 = some root := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
    have kind : execute query profile [] = some root.key := by
      simp [execute, advance, cut.ready.edges.initialized root there]
    have exactKey := Option.some.inj (kind.symm.trans ran)
    rw [← exactKey]
    exact (cut.ready.store.synchronized root.key).mpr (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? there)))
  | append_singleton prefixWord letter ih =>
    intro key depth evaluates living
    rw [extend_execution] at evaluates
    obtain ⟨prior, initial, advanced⟩ := Option.bind_eq_some_iff.mp evaluates
    have edge : step query profile prior letter = some key := by simpa [advance] using advanced
    have priorLive : prior ≠ dead query := by
      intro same
      subst prior
      rw [(dead_rejecting_absorbing query profile).2] at edge
      exact living (Option.some.inj edge).symm
    have shorter : prefixWord.length < found.length := by simp only [List.length_append, List.length_singleton] at depth; omega
    have stored := ih prior shorter.le initial priorLive
    have allocated : prior ∈ allocatedKeys state.store := by simpa using (cut.ready.store.synchronized prior).mp stored
    obtain ⟨node, member, sameKey⟩ := List.mem_map.mp allocated
    obtain ⟨id, located⟩ := List.getElem?_of_mem member
    have fitting := (List.getElem?_eq_some_iff.mp located).1
    obtain ⟨retained, known, _, _⟩ := reconstruct_admitted state.store cut.ready.parents id fitting
    have shorterStill := shortlex_length
      (cut.minima id node retained located known (sameKey.symm ▸ priorLive) prefixWord (sameKey.symm ▸ initial))
    have earlier : id < cut.head := by
      by_contra late
      have ordered := shortlex_length (cut.order cut.head id found retained (Nat.le_of_not_gt late) cut.built known)
      omega
    have admissible : Valid query node.key := cut.ready.store.admitted _ (sameKey.symm ▸ stored)
    obtain ⟨labels, emitted⟩ := RustSearchExpand.outgoing_total query node.key admissible
    rcases representative_covers profile node.key admissible labels emitted letter with
      ⟨rep, emittedRep, _, agrees⟩ | missing
    · obtain ⟨destination, stepped, position, receiver, _, read, expectedKey, _, _⟩ :=
        cut.expanded id node retained earlier located known labels emitted rep emittedRep
      have eq := Option.some.inj (stepped.symm.trans (agrees.trans (sameKey.symm ▸ edge)))
      exact (cut.ready.store.synchronized key).mpr (Or.inl (List.mem_map.mpr
        ⟨receiver, List.mem_of_getElem? read, expectedKey.trans eq⟩))
    · have edge' : step query profile node.key letter = some key := sameKey.symm ▸ edge
      exact (living (Option.some.inj (edge'.symm.trans missing))).elim

def queryEvaluation (query : Query) (profile : Profile query) (word : List Scalar) : Semantic query :=
  word.foldl (semanticStep query profile) (semanticStart query profile)

def witnessLanguage (query : Query) (profile : Profile query) : Set (List Scalar) :=
  {word | semanticBad query profile (queryEvaluation query profile word) = true}

private theorem accepts_value (nfa : Nfa) (profile : Side nfa) (word : List Scalar) :
    semanticAccept nfa profile ((eNfa nfa profile).eval word) = true ↔ word ∈ (eNfa nfa profile).accepts := by
  classical
  unfold semanticAccept
  rw [decide_eq_true_eq]
  let terminal : Fin nfa.states.length := ⟨nfa.accept, profile.wellFormed.acceptValid⟩
  constructor
  · intro reached
    exact ⟨terminal, by simp [terminal, eNfa, interpret, FinENFA.toMathlib], reached⟩
  · rintro ⟨selected, accepts, reached⟩
    have same : selected = terminal := Fin.ext (by simpa [terminal, eNfa, interpret, FinENFA.toMathlib] using accepts)
    subst selected
    exact reached

theorem single_witness_language (nfa : Nfa) (profile : Side nfa) (word : List Scalar) :
    word ∈ witnessLanguage (.single nfa) profile ↔ word ∈ (eNfa nfa profile).accepts :=
  accepts_value nfa profile word

theorem product_evaluation (left right : Nfa) (a : Side left) (b : Side right)
    (kind : ProductQuery) (word : List Scalar) :
    queryEvaluation (.product kind left right) (a, b) word =
      ((eNfa left a).eval word, (eNfa right b).eval word) := by
  have fold (word : List Scalar) (l : Set (Fin left.states.length)) (r : Set (Fin right.states.length)) :
      word.foldl (semanticStep (.product kind left right) (a, b)) (l, r) =
        (word.foldl (eNfa left a).stepSet l, word.foldl (eNfa right b).stepSet r) := by
    induction word generalizing l r with
    | nil => rfl
    | cons letter later ih => exact ih ((eNfa left a).stepSet l letter) ((eNfa right b).stepSet r letter)
  exact fold word ((eNfa left a).eval []) ((eNfa right b).eval [])

theorem product_witness_language (left right : Nfa) (a : Side left) (b : Side right)
    (kind : ProductQuery) (word : List Scalar) :
    word ∈ witnessLanguage (.product kind left right) (a, b) ↔
      match kind with
      | .overlap => word ∈ (eNfa left a).accepts ∧ word ∈ (eNfa right b).accepts
      | .inclusion => word ∈ (eNfa left a).accepts ∧ word ∉ (eNfa right b).accepts
      | .equivalence => (word ∈ (eNfa left a).accepts ∧ word ∉ (eNfa right b).accepts) ∨
          (word ∉ (eNfa left a).accepts ∧ word ∈ (eNfa right b).accepts) := by
  change semanticBad (.product kind left right) (a, b) (queryEvaluation (.product kind left right) (a, b) word) = true ↔ _
  rw [product_evaluation]
  have acceptsA := accepts_value left a word
  have acceptsB := accepts_value right b word
  cases ha : semanticAccept left a ((eNfa left a).eval word) <;>
    cases hb : semanticAccept right b ((eNfa right b).eval word) <;> cases kind <;>
      simp_all [semanticBad, ProductQuery.bad]

theorem execute_semantic (query : Query) (profile : Profile query) (word : List Scalar) :
    ∃ final, execute query profile word = some final ∧ Valid query final ∧
      meaning query final = queryEvaluation query profile word := by
  have scan (word : List Scalar) (before : Key query) (valid : Valid query before) :
      ∃ final, advance profile before word = some final ∧ Valid query final ∧
        meaning query final = word.foldl (semanticStep query profile) (meaning query before) := by
    induction word generalizing before with
    | nil => exact ⟨before, rfl, valid, rfl⟩
    | cons letter later ih =>
      obtain ⟨next, selected, admitted, reached⟩ := key_step_correct query profile before valid letter
      obtain ⟨final, ran, safe, described⟩ := ih next admitted
      refine ⟨final, by simp [advance, selected, ran], safe, ?_⟩
      rw [described, reached]
      rfl
  obtain ⟨first, selected, admitted, start⟩ := start_correct query profile
  obtain ⟨final, running, valid, finishes⟩ := scan word first admitted
  exact ⟨final, by simp [execute, selected, running], valid, by rw [finishes, start]; rfl⟩

theorem live_hit {query : Query} {profile : Profile query} {key : Key query}
    (valid : Valid query key) (hit : semanticBad query profile (meaning query key) = true) :
    key ≠ dead query := by
  intro deadKey
  have queried := queryBad_correct query profile key valid
  rw [hit, deadKey, (dead_rejecting_absorbing query profile).1] at queried
  contradiction

theorem cut_minimum {query : Query} {profile : Profile query} {cap : Nat}
    {state : State query} {found : List Scalar} (cut : FoundCut profile cap state found) :
    found ∈ witnessLanguage query profile ∧
      ∀ candidate ∈ witnessLanguage query profile, Shortlex found candidate := by
  obtain ⟨computed, executed, valid, semantic⟩ := execute_semantic query profile found
  obtain ⟨known, rebuilt, code, _⟩ := run_reachable profile cap state cut.ready cut.head cut.node cut.read
  have sameWord := Option.some.inj (rebuilt.symm.trans cut.built)
  subst known
  have sameKey := Option.some.inj (executed.symm.trans code)
  subst computed
  refine ⟨?_, ?_⟩
  · change semanticBad query profile (queryEvaluation query profile found) = true
    rw [← semantic]
    exact cut.hit
  · intro candidate member
    by_contra strict
    have comparable : Shortlex candidate found := by
      rcases WordOrder.total (scalars found) (scalars candidate) with reversed | ordered
      · exact (strict reversed).elim
      · exact ordered
    obtain ⟨key, ran, enabled, meaning⟩ := execute_semantic query profile candidate
    have bad : semanticBad query profile (RustSearchMachine.meaning query key) = true := by
      rw [meaning]
      exact member
    have living := live_hit enabled bad
    have visited := through_found_depth cut candidate key (shortlex_length comparable) ran living
    have allocated : key ∈ allocatedKeys state.store := by
      simpa using (cut.ready.store.synchronized key).mp visited
    obtain ⟨node, included, keyEq⟩ := List.mem_map.mp allocated
    obtain ⟨id, fetched⟩ := List.getElem?_of_mem included
    have fits := (List.getElem?_eq_some_iff.mp fetched).1
    obtain ⟨retained, rebuilt, _, _⟩ := reconstruct_admitted state.store cut.ready.parents id fits
    have best := cut.minima id node retained fetched rebuilt (keyEq.symm ▸ living) candidate (keyEq.symm ▸ ran)
    have prior : id < cut.head := by
      by_contra later
      exact strict ((cut.order cut.head id found retained (Nat.le_of_not_gt later) cut.built rebuilt).trans best)
    have misses := cut.rejected id node prior fetched
    rw [keyEq, bad] at misses
    contradiction

inductive RelationTag where
  | accepted
  | overlap
  | leftOnly
  | rightOnly
  deriving DecidableEq

noncomputable def acceptanceTag : (query : Query) → Profile query → Semantic query → Option RelationTag
  | .single nfa, profile, state => if semanticAccept nfa profile state then some .accepted else none
  | .product kind left right, (a, b), (first, second) =>
    let leftAccepts := semanticAccept left a first
    let rightAccepts := semanticAccept right b second
    match kind with
    | .overlap => if leftAccepts && rightAccepts then some .overlap else none
    | .inclusion => if leftAccepts && !rightAccepts then some .leftOnly else none
    | .equivalence => if leftAccepts != rightAccepts then
        some (if leftAccepts then .leftOnly else .rightOnly)
      else none

theorem tag_exact (query : Query) (profile : Profile query) (state : Semantic query) :
    (acceptanceTag query profile state).isSome = semanticBad query profile state := by
  cases query with
  | single nfa =>
    cases hit : semanticAccept nfa profile state <;> simp [acceptanceTag, semanticBad, hit]
  | product kind left right =>
    obtain ⟨a, b⟩ := profile
    obtain ⟨first, second⟩ := state
    cases ha : semanticAccept left a first <;> cases hb : semanticAccept right b second <;>
      cases kind <;> simp [acceptanceTag, semanticBad, ProductQuery.bad, ha, hb]

theorem run_found_minimum {query : Query} (profile : Profile query) (cap deadline fanout wordLimit : Nat)
    (clock : RustSearchExpand.ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * fanout ≤ wordLimit)
    (bounds : ∀ key labels, Valid query key → RustSearchExpand.outgoing query key = some labels →
      2 + 2 * RustNfaOutgoing.intervals labels ≤ fanout)
    (report : Report query) (word : List Scalar)
    (ran : RustSearchDriver.run profile cap deadline clock = some report)
    (found : report.reason = .found word) :
    word ∈ witnessLanguage query profile ∧
      (∀ other ∈ witnessLanguage query profile, Shortlex word other) ∧
      (acceptanceTag query profile (queryEvaluation query profile word)).isSome = true ∧
      decode (encode word) = word ∧ (encode word).length = word.length := by
  obtain ⟨actual, initial, executed, _, ⟨key, starts⟩, trace⟩ :=
    RustSearchDriver.run_with_trace profile cap deadline fanout wordLimit clock positive arithmetic bounds
  have sameReport := Option.some.inj (executed.symm.trans ran)
  subst actual
  have root (id : Nat) (word : List Scalar) (ran : reconstruct initial.store id = some word) :
      word = [] := by
    rw [starts] at ran
    have index := reconstructed_allocated _ id word ran
    have zero : id = 0 := by simpa [RustSearchInit.rootStore] using index
    subst id
    simpa [reconstruct, RustSearchInit.rootStore, walk, nodeAt] using ran.symm
  have order : ArenaOrder initial.store := by
    intro i j first last _ one two
    rw [root i first one, root j last two]
    exact WordOrder.refl _
  have layer : NextLayer initial.store 0 := by
    intro word _ id known rebuilt
    rw [root id known rebuilt]
    exact Nat.zero_le _
  have origins : GeneratedBefore initial.store 0 := by
    intro id node parent letter read edge
    rw [starts] at read
    have fits := (List.getElem?_eq_some_iff.mp read).1
    have zero : id = 0 := by simpa [RustSearchInit.rootStore] using fits
    subst id
    have actual : (⟨key, none⟩ : Node query) = node := by simpa [nodeAt, RustSearchInit.rootStore] using read
    subst node
    simp at edge
  have minima : MinimumKeys profile initial.store := by
    intro id node retained _ witness _ other _
    rw [root id retained witness]
    exact WordOrder.nil_le _
  have expanded : ExpandedBefore profile initial.store 0 := by
    intro id node word outside
    omega
  have rejected : RejectedBefore profile initial.store 0 := by
    intro id node outside
    omega
  obtain ⟨cut⟩ := observed_found_cut trace found order layer origins minima expanded rejected
  obtain ⟨sound, minimum⟩ := cut_minimum cut
  exact ⟨sound, minimum, (tag_exact query profile (queryEvaluation query profile word)).trans sound,
    encode_decode_witness word⟩

namespace Controls

theorem supplementary_receipt :
    decode (encode [RustSearchWitness.Controls.supplementary]) = [RustSearchWitness.Controls.supplementary] ∧
      (encode [RustSearchWitness.Controls.supplementary]).length = 1 :=
  encode_decode_witness _

open RustSearchInit.Controls (noEdges side)

theorem empty_found :
    (RustSearchDriver.run (query := .single noEdges) side 1 1 (fun _ => 0)).map
      (fun report => match report.reason with | .found [] => true | _ => false) = some true := by decide +kernel

end Controls

end RegexRel.RustSearchFound
