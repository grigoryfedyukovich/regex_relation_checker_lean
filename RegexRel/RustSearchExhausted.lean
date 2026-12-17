module

public import RegexRel.RustSearchFound

@[expose] public section

namespace RegexRel.RustSearchExhausted

open RustSearchMachine RustSearchWitness RustSearchStorage RustSearchCoverage RustSearchFound
open RustSearchExpand (Ready PrefixCells)
open RustSearchInit (State)
open RustSearchDriver (Report)
open RustAstAdapter

structure ExhaustedCut {query : Query} (profile : Profile query) (cap : Nat)
    (initial state : State query) : Prop where
  ready : Ready profile cap state
  preserved : PrefixCells initial state
  empty : state.store.queue = []
  expanded : ExpandedBefore profile state.store state.store.nodes.length
  rejected : RejectedBefore profile state.store state.store.nodes.length

theorem observe_exhaustion {query : Query} {profile : Profile query} {cap deadline : Nat}
    {clock : RustSearchExpand.ObservationSupply} {state : State query} {head : Nat} {report : Report query}
    (trace : RustSearchDriver.DriverTrace profile cap deadline clock state head report)
    (exhausted : report.reason = .exhausted)
    (ordered : DepthOrdered state.store) (layer : NextLayer state.store head)
    (expanded : ExpandedBefore profile state.store head) (rejected : RejectedBefore profile state.store head) :
    ExhaustedCut profile cap state report.after := by
  induction trace with
  | exhausted state head ready queue empty =>
    have remaining := congrArg List.length (empty.symm.trans queue.2)
    simp at remaining
    have inside := queue.1
    have all : head = state.store.nodes.length := by omega
    exact ⟨ready, ⟨le_rfl, fun _ _ => rfl⟩, empty, all ▸ expanded, all ▸ rejected⟩
  | headTimeout _ _ => cases exhausted
  | found _ _ _ _ => cases exhausted
  | expansionTimeout _ _ _ _ => cases exhausted
  | stateLimit _ _ _ _ => cases exhausted
  | @advance before active after head report node labels visit fetched miss outgoing scan _ ih =>
    obtain ⟨word, started⟩ := active_after_pop visit ordered layer fetched
    obtain ⟨finished, scanFrame, marked⟩ := scan_certified scan node word started
    obtain ⟨_, headFrame⟩ := head_cells visit
    have beforeFrame := headFrame.trans scanFrame
    have inside : head ≤ active.store.nodes.length := (List.getElem?_eq_some_iff.mp fetched).1.le
    have old := earlier_expansions_transfer inside visit.ready.parents scanFrame
      (head_preserves_expanded visit expanded)
    have nextRejected : RejectedBefore profile after.store (head + 1) := by
      intro id entry prior read
      by_cases earlier : id < head
      · exact rejected id entry earlier ((beforeFrame.2 id (earlier.trans visit.present)).symm.trans read)
      · have current : id = head := by omega
        subst id
        have same := Option.some.inj (finished.node.symm.trans read)
        subst entry
        exact miss
    have cut := ih exhausted finished.ordered (next_layer_after_scan finished)
      (finished_expansion finished old labels outgoing marked) nextRejected
    exact {cut with preserved := beforeFrame.trans cut.preserved}

def InRegion {query : Query} (state : State query) (key : Key query) : Prop :=
  key = dead query ∨ key ∈ allocatedKeys state.store

theorem region_rejects {query : Query} {profile : Profile query} {cap : Nat}
    {initial state : State query} (cut : ExhaustedCut profile cap initial state)
    {key : Key query} (valid : Valid query key) (inside : InRegion state key) :
    semanticBad query profile (meaning query key) = false := by
  rcases inside with rfl | allocated
  · have same := queryBad_correct query profile (dead query) valid
    rw [(dead_rejecting_absorbing query profile).1] at same
    exact (Option.some.inj same).symm
  · obtain ⟨node, member, same⟩ := List.mem_map.mp allocated
    obtain ⟨id, read⟩ := List.getElem?_of_mem member
    exact same ▸ cut.rejected id node (List.getElem?_eq_some_iff.mp read).1 read

theorem region_closed {query : Query} {profile : Profile query} {cap : Nat}
    {initial state : State query} (cut : ExhaustedCut profile cap initial state)
    {before after : Key query} (inside : InRegion state before)
    (letter : Scalar) (advanced : step query profile before letter = some after) :
    InRegion state after := by
  rcases inside with rfl | allocated
  · exact Or.inl (Option.some.inj (advanced.symm.trans ((dead_rejecting_absorbing query profile).2 letter)))
  · obtain ⟨node, member, same⟩ := List.mem_map.mp allocated
    subst before
    obtain ⟨id, read⟩ := List.getElem?_of_mem member
    have fits := (List.getElem?_eq_some_iff.mp read).1
    have valid := cut.ready.store.admitted node.key ((cut.ready.store.synchronized _).mpr
      (Or.inl (List.mem_map_of_mem member)))
    obtain ⟨word, rebuilt, _, _⟩ := reconstruct_admitted state.store cut.ready.parents id fits
    obtain ⟨labels, emitted⟩ := RustSearchExpand.outgoing_total query node.key valid
    rcases representative_covers profile node.key valid labels emitted letter with
      ⟨rep, included, _, agrees⟩ | omitted
    · obtain ⟨dest, ran, target, retained, _, fetched, key, _, _⟩ :=
        cut.expanded id node word fits read rebuilt labels emitted rep included
      have answer := Option.some.inj (ran.symm.trans (agrees.trans advanced))
      exact Or.inr (List.mem_map.mpr ⟨retained, List.mem_of_getElem? fetched, key.trans answer⟩)
    · exact Or.inl (Option.some.inj (advanced.symm.trans omitted))

theorem run_exhausted_no_witness {query : Query} (profile : Profile query) (cap deadline fanout wordLimit : Nat)
    (clock : RustSearchExpand.ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * fanout ≤ wordLimit)
    (bounds : ∀ key labels, Valid query key → RustSearchExpand.outgoing query key = some labels →
      2 + 2 * RustNfaOutgoing.intervals labels ≤ fanout)
    (report : Report query) (ran : RustSearchDriver.run profile cap deadline clock = some report)
    (exhausted : report.reason = .exhausted) :
    witnessLanguage query profile = ∅ := by
  obtain ⟨actual, initial, observed, _, ⟨root, starts⟩, trace⟩ :=
    RustSearchDriver.run_with_trace profile cap deadline fanout wordLimit clock positive arithmetic bounds
  have sameReport := Option.some.inj (observed.symm.trans ran)
  subst actual
  have emptyWord (id : Nat) (word : List Scalar) (ran : reconstruct initial.store id = some word) : word = [] := by
    rw [starts] at ran
    have fit := reconstructed_allocated _ id word ran
    have zero : id = 0 := by simpa [RustSearchInit.rootStore] using fit
    subst id
    simpa [reconstruct, RustSearchInit.rootStore, walk, nodeAt] using ran.symm
  have order : DepthOrdered initial.store := by
    intro i j a b _ aRan bRan
    rw [emptyWord i a aRan, emptyWord j b bRan]
  have layer : NextLayer initial.store 0 := by
    intro word _ id known rebuilt
    rw [emptyWord id known rebuilt]
    exact Nat.zero_le _
  have expanded : ExpandedBefore profile initial.store 0 := by
    intro id node word impossible
    omega
  have rejected : RejectedBefore profile initial.store 0 := by
    intro id node impossible
    omega
  have cut := observe_exhaustion trace exhausted order layer expanded rejected
  have present : 0 < initial.store.nodes.length := by simp [starts, RustSearchInit.rootStore]
  let rootNode : Node query := ⟨root, none⟩
  have startNode : nodeAt initial.store 0 = some rootNode := by
    simp [starts, RustSearchInit.rootStore, nodeAt, rootNode]
  have finalRoot := (cut.preserved.2 0 present).trans startNode
  have rootKey : start query profile = some root := cut.ready.edges.initialized rootNode finalRoot
  have inStart : InRegion report.after root := Or.inr
    (List.mem_map.mpr ⟨rootNode, List.mem_of_getElem? finalRoot, rfl⟩)
  have follows (word : List Scalar) (before after : Key query)
      (inside : InRegion report.after before) (ran : advance profile before word = some after) :
      InRegion report.after after := by
    induction word generalizing before with
    | nil =>
      have same := Option.some.inj ran
      simpa only [← same] using inside
    | cons letter suffix ih =>
      obtain ⟨next, stepped, suffixRan⟩ := Option.bind_eq_some_iff.mp ran
      exact ih next (region_closed cut inside letter stepped) suffixRan
  ext word
  constructor
  · intro witness
    obtain ⟨key, executed, valid, evaluates⟩ := execute_semantic query profile word
    have actualPath : advance profile root word = some key := by simpa [execute, rootKey] using executed
    have safe := region_rejects cut valid (follows word root key inStart actualPath)
    rw [evaluates] at safe
    change semanticBad query profile (queryEvaluation query profile word) = true at witness
    rw [safe] at witness
    contradiction
  · intro impossible
    exact False.elim impossible

namespace Controls

open RustNfaArena (Nfa Resources checkNfa_iff)
open RustNfaArena.Controls (crossingLabel)
open RustSearchInit.Controls (noEdges side)

def emptyCycle : Nfa := ⟨[⟨[0], []⟩, ⟨[], []⟩], 0, 1⟩
def crossingEdge : Nfa := ⟨[⟨[], [⟨crossingLabel, 1⟩]⟩, ⟨[], []⟩], 0, 1⟩
def limits : Resources := ⟨2, 2, 100⟩
def cycleSide : Side emptyCycle := ⟨limits, 2, (checkNfa_iff _ _).mp (by decide +kernel), by decide⟩
def crossingSide : Side crossingEdge := ⟨limits, 2, (checkNfa_iff _ _).mp (by decide +kernel), by decide⟩

def exhausts {query : Query} (report : Report query) : Bool :=
  match report.reason with | .exhausted => true | _ => false

theorem rejects_epsilon_cycle_without_a_path :
    (RustSearchDriver.run (query := .single emptyCycle) cycleSide 1 1 (fun _ => 0)).map exhausts =
      some true := by decide +kernel

theorem exhausts_on_two_empty_languages :
    (RustSearchDriver.run (query := .product .overlap emptyCycle emptyCycle)
      (cycleSide, cycleSide) 1 1 (fun _ => 0)).map exhausts = some true := by decide +kernel

theorem exhausts_on_equal_automata :
    (RustSearchDriver.run (query := .product .equivalence noEdges noEdges)
      (side, side) 1 1 (fun _ => 0)).map exhausts = some true := by decide +kernel

theorem empty_left_subset_exhausts :
    (RustSearchDriver.run (query := .product .inclusion emptyCycle noEdges)
      (cycleSide, side) 1 1 (fun _ => 0)).map exhausts = some true := by decide +kernel

theorem timeout_differs_from_exhaustion :
    (RustSearchDriver.run (query := .single emptyCycle) cycleSide 1 1 (fun _ => 1)).map
      (fun report => match report.reason with | .timeoutHead 0 => true | _ => false) =
      some true := by decide +kernel

theorem cap_differs_from_exhaustion :
    (RustSearchDriver.run (query := .single crossingEdge) crossingSide 1 10 (fun _ => 0)).map
      (fun report => match report.reason with | .stateLimit 0 (_ :: _) => true | _ => false) =
      some true := by decide +kernel

end Controls

end RegexRel.RustSearchExhausted
