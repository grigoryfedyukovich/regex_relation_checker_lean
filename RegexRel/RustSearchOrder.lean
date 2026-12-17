module

public import RegexRel.RustSearchCoverage
public import RegexRel.WordOrder

@[expose] public section

namespace RegexRel.RustSearchOrder

open RustSearchMachine RustSearchStorage RustSearchWitness RustSearchCoverage
open RustSearchInit (State)
open RustSearchExpand (Ready)
open RustAstAdapter (CheckedSet)

def scalars (word : List Scalar) : List Nat := word.map Subtype.val

def Shortlex (first second : List Scalar) : Prop :=
  WordOrder.ShortlexLE (scalars first) (scalars second)

instance (first second : List Scalar) : Decidable (Shortlex first second) :=
  inferInstanceAs (Decidable (WordOrder.ShortlexLE (scalars first) (scalars second)))

theorem shortlex_length {first second : List Scalar} (ordered : Shortlex first second) :
    first.length ≤ second.length := by
  simpa [scalars] using WordOrder.length_le ordered

theorem continuation_order {first second : List Scalar} (ordered : Shortlex first second) (suffix : List Scalar) :
    Shortlex (first ++ suffix) (second ++ suffix) := by
  simpa [Shortlex, scalars] using WordOrder.append ordered (WordOrder.refl (scalars suffix))

theorem continuation_dominance {query : Query} (profile : Profile query)
    (first second suffix : List Scalar) (a b : Key query)
    (found : execute query profile first = some a) (competing : execute query profile second = some b)
    (validA : Valid query a) (validB : Valid query b)
    (same : meaning query a = meaning query b) (ordered : Shortlex first second) :
    execute query profile (first ++ suffix) = execute query profile (second ++ suffix) ∧
      Shortlex (first ++ suffix) (second ++ suffix) :=
  ⟨(prefix_length_dominance profile first second suffix a b found competing validA validB same
      (shortlex_length ordered)).1, continuation_order ordered suffix⟩

theorem representatives_order (labels : List CheckedSet) :
    (RustSearchExpand.representatives labels).Pairwise (fun a b => a.val < b.val) := by
  have computed : scalars (RustSearchExpand.representatives labels) =
      RustNfaRepresentatives.representatives labels := by
    rw [RustSearchExpand.representatives, scalars, List.map_map]
    exact List.attach_map_subtype_val _
  have ordered := (RustNfaRepresentatives.representatives_sorted_nodup labels).1
  rw [← computed, scalars, List.pairwise_map] at ordered
  exact ordered

private theorem arbitrary_suffix_lex {first second : List Nat} (earlier : List.Lex (· < ·) first second)
    (sameLength : first.length = second.length) (a b : Nat) :
    List.Lex (· < ·) (first ++ [a]) (second ++ [b]) := by
  induction earlier with
  | nil => simp at sameLength
  | rel smaller => exact .rel smaller
  | cons smaller ih => exact .cons (ih (by simpa using sameLength))

theorem ordered_children {first second : List Scalar} (earlier : Shortlex first second)
    (different : first ≠ second) (a b : Scalar) :
    Shortlex (first ++ [a]) (second ++ [b]) := by
  rcases earlier with small | ⟨same, lexico⟩
  · exact Or.inl (by simpa [scalars] using Nat.add_lt_add_right small 1)
  · apply Or.inr
    have differentScalars : scalars first ≠ scalars second := by
      intro equal
      apply different
      exact List.map_injective_iff.mpr (fun _ _ h => Subtype.ext h) equal
    have earlier : List.Lex (· < ·) (scalars first) (scalars second) := lt_of_le_of_ne lexico differentScalars
    refine ⟨by simp [scalars] at same ⊢; exact same, ?_⟩
    simpa [scalars] using le_of_lt (arbitrary_suffix_lex earlier same a.val b.val)

theorem siblings_in_order (stem : List Scalar) (a b : Scalar) (ordered : a.val ≤ b.val) :
    Shortlex (stem ++ [a]) (stem ++ [b]) := by
  exact by
    simpa [Shortlex, scalars] using WordOrder.append (WordOrder.refl (scalars stem))
      ((WordOrder.singleton_iff a.val b.val).mpr ordered)

theorem representative_not_later {query : Query} (profile : Profile query) (key : Key query)
    (valid : Valid query key) (labels : List CheckedSet)
    (collected : RustSearchExpand.outgoing query key = some labels) (word : List Scalar) (letter : Scalar) :
    (∃ representative ∈ RustSearchExpand.representatives labels,
      Shortlex (word ++ [representative]) (word ++ [letter]) ∧
      step query profile key representative = step query profile key letter) ∨
      step query profile key letter = some (dead query) := by
  rcases representative_covers profile key valid labels collected letter with
    ⟨rep, emitted, minimum, same⟩ | omitted
  · exact Or.inl ⟨rep, emitted, siblings_in_order word rep letter minimum, same⟩
  · exact Or.inr omitted

/-- The order to be preserved by actual FIFO appends. -/
def ArenaOrder {query : Query} (store : Store query) : Prop :=
  ∀ first second left right, first ≤ second →
    reconstruct store first = some left → reconstruct store second = some right → Shortlex left right

theorem fifo_prefix_order {query : Query} (store : Store query) (order : ArenaOrder store)
    (first second : Nat) (left right : List Scalar)
    (sequence : first ≤ second)
    (reconstructedFirst : reconstruct store first = some left)
    (reconstructedSecond : reconstruct store second = some right) :
    Shortlex left right :=
  order first second left right sequence reconstructedFirst reconstructedSecond

theorem same_reconstruction_unique {query : Query} (profile : Profile query) (cap : Nat)
    (state : State query) (ready : Ready profile cap state) (left right : Nat) (word : List Scalar)
    (first : reconstruct state.store left = some word) (second : reconstruct state.store right = some word) :
    left = right := by
  have leftFits := reconstructed_allocated state.store left word first
  have rightFits := reconstructed_allocated state.store right word second
  let a := state.store.nodes[left]
  let b := state.store.nodes[right]
  have aRead : nodeAt state.store left = some a := List.getElem?_eq_some_iff.mpr ⟨leftFits, rfl⟩
  have bRead : nodeAt state.store right = some b := List.getElem?_eq_some_iff.mpr ⟨rightFits, rfl⟩
  obtain ⟨aw, aWord, aRun⟩ := reconstruct_path profile state.store ready.parents ready.edges left a aRead
  obtain ⟨bw, bWord, bRun⟩ := reconstruct_path profile state.store ready.parents ready.edges right b bRead
  have aExact := Option.some.inj (aWord.symm.trans first)
  have bExact := Option.some.inj (bWord.symm.trans second)
  subst aw bw
  have keyEq := Option.some.inj (aRun.symm.trans bRun)
  have keyRead (id : Nat) (node : Node query) (read : nodeAt state.store id = some node) :
      (allocatedKeys state.store)[id]? = some node.key := by
    simp [allocatedKeys, List.getElem?_map, show state.store.nodes[id]? = some node from read]
  apply ready.store.uniqueNodes.eq_of_getElem?_eq (by simpa [allocatedKeys] using leftFits)
  rw [keyRead left a aRead, keyRead right b bRead, keyEq]

theorem child_reconstruction {query : Query} {store : Store query} {child parent : Nat}
    {entry : Node query} {letter : Scalar} {oldWord : List Scalar}
    (valid : ParentWF store) (childRead : nodeAt store child = some entry)
    (wrote : entry.incoming = some (parent, letter)) (earlier : parent < child)
    (before : reconstruct store parent = some oldWord) :
    reconstruct store child = some (oldWord ++ [letter]) := by
  have allocated := (List.getElem?_eq_some_iff.mp childRead).1
  obtain ⟨word, found, path, _⟩ := reconstruct_admitted store valid parent (earlier.trans allocated)
  have same := Option.some.inj (found.symm.trans before)
  subst word
  have chain : Chain store child (oldWord ++ [letter]) := .child childRead wrote earlier path
  simpa [reconstruct] using chain_walk chain store.nodes.length [] allocated

/-- Each previously generated edge came from an earlier FIFO pop, or from
an earlier representative in the current pop. -/
def Produced {query : Query} (store : Store query) (head : Nat) (waiting : List Scalar) : Prop :=
  ∀ id entry parent letter, nodeAt store id = some entry →
    entry.incoming = some (parent, letter) →
      parent < head ∨ parent = head ∧ ∀ next ∈ waiting, letter.val < next.val

theorem old_word_precedes_candidate {query : Query} (profile : Profile query) (cap parent : Nat)
    (state : State query) (word : List Scalar) (waiting : List Scalar) (letter : Scalar)
    (ready : Ready profile cap state) (wordRead : reconstruct state.store parent = some word)
    (order : ArenaOrder state.store) (produced : Produced state.store parent waiting)
    (pending : letter ∈ waiting) :
    ∀ id known, reconstruct state.store id = some known → Shortlex known (word ++ [letter]) := by
  intro id known rebuilt
  have allocated := reconstructed_allocated state.store id known rebuilt
  let entry := state.store.nodes[id]
  have selected : nodeAt state.store id = some entry := List.getElem?_eq_some_iff.mpr ⟨allocated, rfl⟩
  by_cases root : id = 0
  · subst id
    have rootEdge := ready.parents.root entry selected
    have chain : Chain state.store 0 [] := .root selected rootEdge
    have empty : reconstruct state.store 0 = some [] := by
      simpa [reconstruct] using (chain_walk chain state.store.nodes.length [] allocated)
    have same := Option.some.inj (rebuilt.symm.trans empty)
    subst known
    exact WordOrder.nil_le _
  · obtain ⟨p, l, link, prior⟩ := ready.parents.child id entry (by omega) selected
    obtain ⟨stem, stored, _, _⟩ := reconstruct_admitted state.store ready.parents p (prior.trans allocated)
    have actualChild := child_reconstruction ready.parents selected link prior stored
    have eq := Option.some.inj (rebuilt.symm.trans actualChild)
    subst known
    rcases produced id entry p l selected link with earlier | ⟨same, smaller⟩
    · have different : stem ≠ word := by
        intro equal
        subst stem
        have same := same_reconstruction_unique profile cap state ready p parent word stored wordRead
        omega
      exact ordered_children (order p parent stem word earlier.le stored wordRead) different l letter
    · subst p
      have eq := Option.some.inj (stored.symm.trans wordRead)
      subst stem
      exact siblings_in_order word l letter (smaller letter pending).le

theorem append_arena_order {query : Query} (before after : State query) (word : List Scalar) (letter : Scalar)
    (parents : ParentWF before.store)
    (order : ArenaOrder before.store)
    (earlier : ∀ id known, reconstruct before.store id = some known → Shortlex known (word ++ [letter]))
    (size : after.store.nodes.length = before.store.nodes.length + 1)
    (frame : RustSearchExpand.PrefixCells before after)
    (written : reconstruct after.store before.store.nodes.length = some (word ++ [letter])) :
    ArenaOrder after.store := by
  have previous (id : Nat) (inside : id < before.store.nodes.length) :=
    earlier_witness_preserved before.store after.store id parents inside frame.1 frame.2
  intro i j left right sequence first last
  by_cases prior : j < before.store.nodes.length
  · exact order i j left right sequence ((previous i (sequence.trans_lt prior)).symm.trans first)
      ((previous j prior).symm.trans last)
  have jFits := reconstructed_allocated after.store j right last
  have atEnd : j = before.store.nodes.length := by omega
  subst j
  have same := Option.some.inj (last.symm.trans written)
  subst right
  by_cases interior : i < before.store.nodes.length
  · exact earlier i left ((previous i interior).symm.trans first)
  · have sameId : i = before.store.nodes.length := by omega
    subst i
    have eq := Option.some.inj (first.symm.trans written)
    subst left
    exact WordOrder.refl _

theorem produced_through_frame {query : Query} {before after : State query} {head : Nat}
    {waiting : List Scalar}
    (image : after.store.nodes.length = before.store.nodes.length)
    (frame : RustSearchExpand.PrefixCells before after)
    (history : Produced before.store head waiting) :
    Produced after.store head waiting := by
  intro id node parent letter read edge
  have position := (List.getElem?_eq_some_iff.mp read).1
  rw [image] at position
  exact history id node parent letter ((frame.2 id position).symm.trans read) edge

theorem arena_order_through_frame {query : Query} {before after : State query}
    (parents : ParentWF before.store) (size : after.store.nodes.length = before.store.nodes.length)
    (frame : RustSearchExpand.PrefixCells before after) (prior : ArenaOrder before.store) :
    ArenaOrder after.store := by
  intro i j a b sequence first second
  have relevant (id : Nat) (known : List Scalar) (read : reconstruct after.store id = some known) :
      reconstruct before.store id = some known := by
    have inside := reconstructed_allocated after.store id known read
    rw [size] at inside
    exact (earlier_witness_preserved before.store after.store id parents inside frame.1 frame.2).symm.trans read
  exact prior i j a b sequence (relevant i a first) (relevant j b second)

theorem produced_tail {query : Query} {store : Store query} {head : Nat}
    {letter : Scalar} {pending : List Scalar} (prior : Produced store head (letter :: pending)) :
    Produced store head pending := by
  intro id entry parent scalar read edge
  rcases prior id entry parent scalar read edge with earlier | ⟨active, lower⟩
  · exact Or.inl earlier
  · exact Or.inr ⟨active, fun future included => lower future (List.mem_cons_of_mem _ included)⟩

theorem produced_next {query : Query} {store : Store query} {head : Nat} {pending : List Scalar}
    (prior : Produced store head pending) : Produced store (head + 1) waiting := by
  intro id entry parent scalar read edge
  rcases prior id entry parent scalar read edge with older | ⟨active, _⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)

private theorem append_produced {query : Query} {before after : State query} {head : Nat}
    {letter : Scalar} {pending : List Scalar} {node : Node query}
    (history : Produced before.store head (letter :: pending))
    (size : after.store.nodes.length = before.store.nodes.length + 1)
    (frame : RustSearchExpand.PrefixCells before after)
    (created : nodeAt after.store before.store.nodes.length = some node)
    (edge : node.incoming = some (head, letter))
    (future : ∀ next ∈ pending, letter.val < next.val) :
    Produced after.store head pending := by
  intro id entry parent scalar read origin
  by_cases prior : id < before.store.nodes.length
  · exact produced_tail history id entry parent scalar ((frame.2 id prior).symm.trans read) origin
  · have allocated := (List.getElem?_eq_some_iff.mp read).1
    have equal : id = before.store.nodes.length := by omega
    subst id
    have matched := Option.some.inj (created.symm.trans read)
    subst entry
    rw [edge] at origin
    have pair := Prod.mk.inj (Option.some.inj origin)
    obtain ⟨rfl, rfl⟩ := pair
    exact Or.inr ⟨rfl, future⟩

theorem enqueued_shape {query : Query} (profile : Profile query) (cap parent id : Nat)
    (before after : State query) (node : Node query) (letter : Scalar)
    (ready : Ready profile cap before) (selected : nodeAt before.store parent = some node)
    (ran : RustSearchSuccessor.attempt profile cap before parent letter = some (.queued id after)) :
    ∃ key, id = before.store.nodes.length ∧ after.store.nodes.length = before.store.nodes.length + 1 ∧
      nodeAt after.store id = some ⟨key, some (parent, letter)⟩ ∧
      step query profile node.key letter = some key ∧ key ∉ before.store.visited := by
  obtain ⟨key, actual, _, _, duplicate, full, append⟩ :=
    RustSearchSuccessor.successor_contract profile cap (before.generated + 1) before parent node letter
      ready.store ready.parents ready.edges selected ready.counts ready.queue (Nat.lt_succ_self _)
  by_cases seen : key ∈ before.store.visited
  · rw [ran] at duplicate
    exact (by simpa using duplicate seen)
  · by_cases fills : cap ≤ before.store.nodes.length
    · obtain ⟨finished, stopped, _⟩ := full seen fills
      rw [ran] at stopped
      cases stopped
    · obtain ⟨created, selectedRun, _, _, _, child, _, length, _⟩ :=
        append seen (Nat.lt_of_not_ge fills)
      rw [ran] at selectedRun
      have shape := RustSearchSuccessor.Attempt.queued.inj (Option.some.inj selectedRun)
      obtain ⟨rfl, rfl⟩ := shape
      exact ⟨key, rfl, length, child, actual, seen⟩

def MinimumKeys {query : Query} (profile : Profile query) (store : Store query) : Prop :=
  ∀ id node retained, nodeAt store id = some node → reconstruct store id = some retained →
    node.key ≠ dead query → ∀ alternative, execute query profile alternative = some node.key →
      Shortlex retained alternative

theorem Shortlex.antisymm {a b : List Scalar} (one : Shortlex a b) (two : Shortlex b a) : a = b :=
  List.map_injective_iff.mpr (fun _ _ h => Subtype.ext h) (WordOrder.antisymm one two)

theorem Shortlex.trans {a b c : List Scalar} (one : Shortlex a b) (two : Shortlex b c) : Shortlex a c :=
  WordOrder.trans one two

theorem parent_before_candidate {stem before : List Scalar} {candidate letter : Scalar}
    (strict : ¬ Shortlex (stem ++ [candidate]) (before ++ [letter])) :
    Shortlex before stem ∧ (before = stem → letter.val < candidate.val) := by
  refine ⟨?_, ?_⟩
  · rcases WordOrder.total (scalars before) (scalars stem) with ordered | reversed
    · exact ordered
    · by_contra notBefore
      have different : stem ≠ before := by intro eq; subst before; exact notBefore (WordOrder.refl _)
      exact strict (ordered_children reversed different candidate letter)
  · intro same
    subst before
    by_contra notSmaller
    exact strict (siblings_in_order stem candidate letter (Nat.le_of_not_gt notSmaller))

private theorem earlier_rep_already_processed (labels : List CheckedSet) (done rest : List Scalar)
    (first rep : Scalar) (partition : RustSearchExpand.representatives labels = done ++ first :: rest)
    (included : rep ∈ RustSearchExpand.representatives labels) (smaller : rep.val < first.val) :
    rep ∈ done := by
  rw [partition] at included
  rcases List.mem_append.mp included with past | pending
  · exact past
  · have order := representatives_order labels
    rw [partition] at order
    have restOrder := (List.pairwise_append.mp order).2.1
    rcases List.mem_cons.mp pending with rfl | inside
    · omega
    · have strict := (List.pairwise_cons.mp restOrder).1 rep inside
      omega

/-- At the instant before an actual representative, every strictly earlier
word whose key is live has already been discharged. The current parent's
unprocessed representatives are explicitly excluded by their scalar order. -/
theorem earlier_words_already_visited {query : Query} (profile : Profile query) (cap head : Nat)
    (state : State query) (node : Node query) (stem : List Scalar) (letter : Scalar) (remaining : List Scalar)
    (labels : List CheckedSet) (done : List Scalar)
    (live : Active profile cap head state node stem)
    (order : ArenaOrder state.store) (minima : MinimumKeys profile state.store)
    (expanded : ExpandedBefore profile state.store head)
    (outgoing : RustSearchExpand.outgoing query node.key = some labels)
    (partition : RustSearchExpand.representatives labels = done ++ letter :: remaining)
    (processed : Marked profile state.store node stem done) :
    ∀ alternative key, (¬ Shortlex (stem ++ [letter]) alternative) →
      execute query profile alternative = some key → key ≠ dead query → key ∈ state.store.visited := by
  have visit {w : List Scalar} {key : Key query}
      (smaller : ¬ Shortlex (stem ++ [letter]) w)
      (run : execute query profile w = some key) (notDead : key ≠ dead query) :
      key ∈ state.store.visited := by
    induction w using List.reverseRecOn generalizing key with
    | nil =>
      have room := (List.getElem?_eq_some_iff.mp live.node).1
      let root := state.store.nodes[0]'(by omega)
      have there : nodeAt state.store 0 = some root := List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
      have isRoot : execute query profile [] = some root.key := by
        simp [execute, live.ready.edges.initialized root there, advance]
      have exactKey := Option.some.inj (isRoot.symm.trans run)
      rw [← exactKey]
      exact (live.ready.store.synchronized root.key).mpr
        (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? there)))
    | append_singleton w last ih =>
      rw [extend_execution] at run
      obtain ⟨prior, prefixRun, advanced⟩ := Option.bind_eq_some_iff.mp run
      have stepwise : step query profile prior last = some key := by
        simpa [advance] using advanced
      have priorLive : prior ≠ dead query := by
        intro impossible
        subst prior
        rw [(dead_rejecting_absorbing query profile).2] at stepwise
        exact notDead (Option.some.inj stepwise).symm
      have stemOrder := parent_before_candidate smaller
      have prefixEarlier : ¬ Shortlex (stem ++ [letter]) w := by
        intro reverse
        have initial := shortlex_length stemOrder.1
        have largest := shortlex_length reverse
        simp only [List.length_append, List.length_singleton] at largest
        omega
      have visited := ih prefixEarlier prefixRun priorLive
      have allocated : prior ∈ allocatedKeys state.store := by
        rcases (live.ready.store.synchronized prior).mp visited with here | impossible
        · exact here
        · cases impossible
      obtain ⟨entry, membership, keyEq⟩ := List.mem_map.mp allocated
      obtain ⟨id, found⟩ := List.getElem?_of_mem membership
      have fits := (List.getElem?_eq_some_iff.mp found).1
      obtain ⟨retained, rebuilt, _, _⟩ := reconstruct_admitted state.store live.ready.parents id fits
      have retainedBefore := minima id entry retained found rebuilt (keyEq.symm ▸ priorLive) w (keyEq.symm ▸ prefixRun)
      have precedes := retainedBefore.trans stemOrder.1
      have admitted : Valid query entry.key := live.ready.store.admitted _ (keyEq.symm ▸ visited)
      obtain ⟨otherLabels, selected⟩ := RustSearchExpand.outgoing_total query entry.key admitted
      rcases representative_covers profile entry.key admitted otherLabels selected last with
        ⟨rep, representative, lower, agrees⟩ | deadStep
      · have stepActual : step query profile entry.key rep = some key := agrees.trans (keyEq.symm ▸ stepwise)
        have keys : TracedSuccessor profile entry.key rep state.store retained.length := by
          by_cases sameId : id = head
          · subst id
            have sameEntry := Option.some.inj (found.symm.trans live.node)
            have sameWord := Option.some.inj (rebuilt.symm.trans live.witness)
            subst entry retained
            have sameLabel := Option.some.inj (selected.symm.trans outgoing)
            subst otherLabels
            have sameStem := Shortlex.antisymm stemOrder.1 retainedBefore
            have lastEarlier := stemOrder.2 sameStem
            exact processed rep (earlier_rep_already_processed labels done remaining letter rep partition
              representative (lower.trans_lt lastEarlier))
          · have idEarlier : id < head := by
              by_contra notEarlier
              have reversed := order head id stem retained (Nat.le_of_not_gt notEarlier) live.witness rebuilt
              have same := Shortlex.antisymm precedes reversed
              subst retained
              exact sameId (same_reconstruction_unique profile cap state live.ready id head stem rebuilt live.witness)
            exact expanded id entry retained idEarlier found rebuilt otherLabels selected rep representative
        obtain ⟨destination, actual, position, visitedNode, retainedWord, lookup, visitedKey, rebuiltWord, budget⟩ := keys
        have selectedKey := Option.some.inj (actual.symm.trans stepActual)
        have inArena := List.mem_of_getElem? lookup
        exact (live.ready.store.synchronized key).mpr (Or.inl (List.mem_map.mpr ⟨visitedNode, inArena, visitedKey.trans selectedKey⟩))
      · have same := Option.some.inj ((keyEq ▸ deadStep).symm.trans stepwise)
        exact (notDead same.symm).elim
  exact fun word key smaller path living => visit smaller path living

theorem earlier_minimum_preserved {query : Query} {profile : Profile query}
    {before after : State query} (parents : ParentWF before.store)
    (frame : RustSearchExpand.PrefixCells before after) (minimum : MinimumKeys profile before.store)
    (id : Nat) (inside : id < before.store.nodes.length)
    (node : Node query) (retained : List Scalar)
    (selected : nodeAt after.store id = some node) (rebuilt : reconstruct after.store id = some retained)
    (living : node.key ≠ dead query) (word : List Scalar) (ran : execute query profile word = some node.key) :
    Shortlex retained word :=
  minimum id node retained ((frame.2 id inside).symm.trans selected)
    ((earlier_witness_preserved before.store after.store id parents inside frame.1 frame.2).symm.trans rebuilt)
    living word ran

theorem minimum_through_frame {query : Query} {profile : Profile query}
    {before after : State query} (parents : ParentWF before.store)
    (size : after.store.nodes.length = before.store.nodes.length)
    (frame : RustSearchExpand.PrefixCells before after) (minimum : MinimumKeys profile before.store) :
    MinimumKeys profile after.store := by
  intro id node retained selected rebuilt living word ran
  have inside := (List.getElem?_eq_some_iff.mp selected).1
  rw [size] at inside
  exact earlier_minimum_preserved parents frame minimum id inside node retained selected rebuilt living word ran

theorem append_minimum {query : Query} {profile : Profile query}
    {before after : State query} (parents : ParentWF before.store)
    (size : after.store.nodes.length = before.store.nodes.length + 1)
    (frame : RustSearchExpand.PrefixCells before after) (minimum : MinimumKeys profile before.store)
    (node : Node query) (witness : List Scalar)
    (read : nodeAt after.store before.store.nodes.length = some node)
    (rebuilt : reconstruct after.store before.store.nodes.length = some witness)
    (proved : node.key ≠ dead query → ∀ other, execute query profile other = some node.key → Shortlex witness other) :
    MinimumKeys profile after.store := by
  intro id entry word selected recovered living other ran
  by_cases prior : id < before.store.nodes.length
  · exact earlier_minimum_preserved parents frame minimum id prior entry word selected recovered living other ran
  · have inside := (List.getElem?_eq_some_iff.mp selected).1
    have slot : id = before.store.nodes.length := by omega
    subst id
    have same := Option.some.inj (read.symm.trans selected)
    have equal := Option.some.inj (rebuilt.symm.trans recovered)
    subst entry word
    exact proved living other ran

private theorem carried_marks {query : Query} {profile : Profile query}
    {before after : State query} {node : Node query} {word done : List Scalar} {letter : Scalar}
    (parents : ParentWF before.store) (frame : RustSearchExpand.PrefixCells before after)
    (earlier : Marked profile before.store node word done)
    (processed : TracedSuccessor profile node.key letter after.store word.length) :
    Marked profile after.store node word (done ++ [letter]) := by
  intro next member
  rcases List.mem_append.mp member with prior | fresh
  · exact transfer_traced parents frame (earlier next prior)
  · have same : next = letter := by simpa using fresh
    subst next
    exact processed

def OrderScan {query : Query} (profile : Profile query) (cap parent : Nat)
    (node : Node query) (word : List Scalar) : RustSearchExpand.Result query → Prop
  | .complete after =>
    Active profile cap parent after node word ∧ ArenaOrder after.store ∧
      Produced after.store parent [] ∧ MinimumKeys profile after.store ∧ ExpandedBefore profile after.store (parent + 1)
  | .timeout after remaining =>
    ArenaOrder after.store ∧ MinimumKeys profile after.store ∧ Produced after.store parent remaining
  | .limit after remaining =>
    ArenaOrder after.store ∧ MinimumKeys profile after.store ∧ ∃ halted, Produced after.store parent (halted :: remaining)

theorem scan_order {query : Query} {profile : Profile query} {cap parent deadline : Nat}
    {clock : RustSearchExpand.ObservationSupply} {before : State query} {letters : List Scalar}
    {result : RustSearchExpand.Result query}
    (trace : RustSearchExpand.PrefixTrace profile cap parent deadline clock before letters result)
    (node : Node query) (word : List Scalar)
    (active : Active profile cap parent before node word) (ordered : ArenaOrder before.store)
    (history : Produced before.store parent letters)
    (pendingOrder : letters.Pairwise (fun a b => a.val < b.val))
    (minimum : MinimumKeys profile before.store)
    (expanded : ExpandedBefore profile before.store parent)
    (labels : List CheckedSet) (done : List Scalar)
    (outgoing : RustSearchExpand.outgoing query node.key = some labels)
    (partition : RustSearchExpand.representatives labels = done ++ letters)
    (marked : Marked profile before.store node word done) :
    OrderScan profile cap parent node word result := by
  induction trace generalizing done with
  | done state =>
    have all : Marked profile state.store node word (RustSearchExpand.representatives labels) := by
      rw [partition, List.append_nil]
      exact marked
    exact ⟨active, ordered, history, minimum, finished_expansion active expanded labels outgoing all⟩
  | timeout _ _ _ _ => exact ⟨ordered, minimum, history⟩
  | @limit before after letter remaining _ attempted =>
    have ready : Ready profile cap (RustSearchExpand.poll before) :=
      ⟨active.ready.store, active.ready.parents, active.ready.edges, active.ready.counts, active.ready.queue⟩
    obtain ⟨result, confirmed, post⟩ :=
      actual_attempt_covered profile cap parent _ node word letter ready active.node active.witness
        active.ordered active.bounded
    have same := Option.some.inj (confirmed.symm.trans attempted)
    subst result
    obtain ⟨_, _, _, nodes, _⟩ := post
    have frame : RustSearchExpand.PrefixCells before after := by
      constructor
      · simp [nodes, RustSearchExpand.poll]
      · intro id _
        unfold nodeAt
        rw [nodes]
        rfl
    have size : after.store.nodes.length = before.store.nodes.length := by rw [nodes]; rfl
    exact ⟨arena_order_through_frame active.ready.parents size frame ordered,
      minimum_through_frame active.ready.parents size frame minimum, letter,
      produced_through_frame size frame history⟩
  | @duplicate before middle letter remaining outcome _ attempted _ ih =>
    have ready : Ready profile cap (RustSearchExpand.poll before) :=
      ⟨active.ready.store, active.ready.parents, active.ready.edges, active.ready.counts, active.ready.queue⟩
    obtain ⟨result, confirmed, post⟩ :=
      actual_attempt_covered profile cap parent _ node word letter ready active.node active.witness
        active.ordered active.bounded
    have same := Option.some.inj (confirmed.symm.trans attempted)
    subst result
    obtain ⟨middleReady, byLength, bounded, nowMarked, frame⟩ := post
    have size := congrArg (fun (s : Store query) => s.nodes.length)
      (RustSearchDriver.duplicate_shape profile cap parent _ middle letter attempted)
    have newOrder := arena_order_through_frame active.ready.parents size frame ordered
    have newHistory := produced_tail (produced_through_frame size frame history)
    have inside := (List.getElem?_eq_some_iff.mp active.node).1
    have newExpanded := earlier_expansions_transfer inside.le active.ready.parents frame expanded
    have newMinimum := minimum_through_frame active.ready.parents size frame minimum
    exact ih (active.afterEdge middleReady byLength bounded frame) newOrder newHistory
      (List.pairwise_cons.mp pendingOrder).2 newMinimum newExpanded (done ++ [letter])
      (by simpa [List.append_assoc] using partition) (carried_marks active.ready.parents frame marked nowMarked)
  | @enqueue before middle letter remaining outcome id _ attempted _ ih =>
    have ready : Ready profile cap (RustSearchExpand.poll before) :=
      ⟨active.ready.store, active.ready.parents, active.ready.edges, active.ready.counts, active.ready.queue⟩
    obtain ⟨result, confirmed, post⟩ :=
      actual_attempt_covered profile cap parent _ node word letter ready active.node active.witness
        active.ordered active.bounded
    have same := Option.some.inj (confirmed.symm.trans attempted)
    subst result
    obtain ⟨middleReady, byLength, bounded, nowMarked, frame⟩ := post
    obtain ⟨target, idEq, size, child, _, freshKey⟩ := enqueued_shape profile cap parent id _ middle node letter
      ready active.node attempted
    have parentFits := (List.getElem?_eq_some_iff.mp active.node).1
    subst id
    have childFits := (List.getElem?_eq_some_iff.mp child).1
    have reconstructed := new_child_witness before.store middle.store parent before.store.nodes.length
      ⟨target, some (parent, letter)⟩ letter word active.ready.parents parentFits active.witness
      parentFits childFits child rfl frame.2
    have built := append_arena_order before middle word letter active.ready.parents ordered
      (old_word_precedes_candidate profile cap parent before word (letter :: remaining) letter
        active.ready active.witness ordered history (List.mem_cons_self ..)) size frame reconstructed
    have restOrder := List.pairwise_cons.mp pendingOrder
    have produced := append_produced history size frame child rfl restOrder.1
    have exactMinimum : target ≠ dead query → ∀ other, execute query profile other = some target →
        Shortlex (word ++ [letter]) other := by
      intro liveTarget other evaluated
      by_contra earlier
      exact freshKey (earlier_words_already_visited profile cap parent before node word letter remaining labels done
        active ordered minimum expanded outgoing partition marked other target earlier evaluated liveTarget)
    have newMinimum := append_minimum active.ready.parents size frame minimum
      ⟨target, some (parent, letter)⟩ (word ++ [letter]) child reconstructed exactMinimum
    have newExpanded := earlier_expansions_transfer parentFits.le active.ready.parents frame expanded
    exact ih (active.afterEdge middleReady byLength bounded frame) built produced restOrder.2
      newMinimum newExpanded (done ++ [letter]) (by simpa [List.append_assoc] using partition)
      (carried_marks active.ready.parents frame marked nowMarked)

theorem ordered_depth {query : Query} (store : Store query) (order : ArenaOrder store) :
    DepthOrdered store := by
  intro i j first last seq left right
  exact shortlex_length (order i j first last seq left right)

def GeneratedBefore {query : Query} (store : Store query) (limit : Nat) : Prop :=
  ∀ id node parent letter, nodeAt store id = some node →
    node.incoming = some (parent, letter) → parent < limit

theorem completed_generated_before {query : Query} {store : Store query} {head : Nat}
    {waiting : List Scalar} (made : Produced store head waiting) :
    GeneratedBefore store (head + 1) := by
  intro id node parent letter atId edge
  rcases made id node parent letter atId edge with prior | ⟨same, _⟩ <;> omega

theorem scan_continuation_order {query : Query} {profile : Profile query} {cap deadline : Nat}
    {clock : RustSearchExpand.ObservationSupply} {before : State query} {next : Nat}
    {report : RustSearchDriver.Report query}
    (trace : RustSearchDriver.DriverTrace profile cap deadline clock before next report)
    (ordered : ArenaOrder before.store) (layer : NextLayer before.store next)
    (previous : GeneratedBefore before.store next)
    (minimum : MinimumKeys profile before.store) (expanded : ExpandedBefore profile before.store next) :
    ArenaOrder report.after.store ∧ MinimumKeys profile report.after.store := by
  have transport {b h : State query} {id : Nat}
      (visit : RustSearchDriver.HeadVisit profile cap id b h)
      (prior : GeneratedBefore b.store id) (order : ArenaOrder b.store)
      (minimum : MinimumKeys profile b.store) :
      ArenaOrder h.store ∧ MinimumKeys profile h.store ∧ ∀ pending, Produced h.store id pending := by
    obtain ⟨size, frame⟩ := head_cells visit
    refine ⟨arena_order_through_frame visit.beforeReady.parents size frame order,
      minimum_through_frame visit.beforeReady.parents size frame minimum, ?_⟩
    intro pending n entry p letter read edge
    have existsNode := (List.getElem?_eq_some_iff.mp read).1
    rw [size] at existsNode
    exact Or.inl (prior n entry p letter ((frame.2 n existsNode).symm.trans read) edge)
  induction trace with
  | exhausted _ _ _ _ _ => exact ⟨ordered, minimum⟩
  | headTimeout visit _ =>
    have preserved := transport visit previous ordered minimum
    exact ⟨preserved.1, preserved.2.1⟩
  | found visit _ _ _ =>
    have preserved := transport visit previous ordered minimum
    exact ⟨preserved.1, preserved.2.1⟩
  | @expansionTimeout before active after next waiting node labels visit read emitted scan =>
    obtain ⟨word, live⟩ := active_after_pop visit (ordered_depth _ ordered) layer read
    obtain ⟨newOrder, priorMinimum, history⟩ := transport visit previous ordered minimum
    have checked := scan_order scan node word live newOrder (history _) (representatives_order labels)
      priorMinimum (head_preserves_expanded visit expanded) labels [] emitted rfl (by simp [Marked])
    exact ⟨checked.1, checked.2.1⟩
  | @stateLimit before active after next waiting node labels visit read emitted scan =>
    obtain ⟨word, live⟩ := active_after_pop visit (ordered_depth _ ordered) layer read
    obtain ⟨newOrder, priorMinimum, history⟩ := transport visit previous ordered minimum
    have checked := scan_order scan node word live newOrder (history _) (representatives_order labels)
      priorMinimum (head_preserves_expanded visit expanded) labels [] emitted rfl (by simp [Marked])
    exact ⟨checked.1, checked.2.1⟩
  | @advance before active after next report node labels visit read _ emitted scan _ ih =>
    obtain ⟨word, live⟩ := active_after_pop visit (ordered_depth _ ordered) layer read
    obtain ⟨newOrder, priorMinimum, history⟩ := transport visit previous ordered minimum
    obtain ⟨finished, nodesOrdered, origins, finalMinimum, explored⟩ :=
      scan_order scan node word live newOrder (history _) (representatives_order labels)
        priorMinimum (head_preserves_expanded visit expanded) labels [] emitted rfl (by simp [Marked])
    have previous := completed_generated_before origins
    exact ih nodesOrdered (next_layer_after_scan finished) previous finalMinimum explored

theorem run_fifo_prefix_order {query : Query} (profile : Profile query) (cap deadline fanout wordLimit : Nat)
    (clock : RustSearchExpand.ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * fanout ≤ wordLimit)
    (bounds : ∀ key labels, Valid query key → RustSearchExpand.outgoing query key = some labels →
      2 + 2 * RustNfaOutgoing.intervals labels ≤ fanout) :
    ∃ report, RustSearchDriver.run profile cap deadline clock = some report ∧
      RustSearchDriver.StoreSafe profile cap report ∧ ArenaOrder report.after.store ∧
        MinimumKeys profile report.after.store := by
  obtain ⟨report, initial, executed, safe, ⟨key, starts⟩, trace⟩ :=
    RustSearchDriver.run_with_trace profile cap deadline fanout wordLimit clock positive arithmetic bounds
  have root (id : Nat) (word : List Scalar) (ran : reconstruct initial.store id = some word) :
      word = [] := by
    rw [starts] at ran
    have index := reconstructed_allocated _ id word ran
    have zero : id = 0 := by simpa [RustSearchInit.rootStore] using index
    subst id
    simpa [reconstruct, RustSearchInit.rootStore, walk, nodeAt] using ran.symm
  refine ⟨report, executed, safe, scan_continuation_order trace ?_ ?_ ?_ ?_ ?_⟩
  · intro i j first last _ one two
    rw [root i first one, root j last two]
    exact WordOrder.refl _
  · intro word _ id known rebuilt
    rw [root id known rebuilt]
    exact Nat.zero_le _
  · intro id node parent letter read edge
    rw [starts] at read
    have fits := (List.getElem?_eq_some_iff.mp read).1
    have zero : id = 0 := by simpa [RustSearchInit.rootStore] using fits
    subst id
    have actual : (⟨key, none⟩ : Node query) = node := by simpa [nodeAt, RustSearchInit.rootStore] using read
    subst node
    simp at edge
  · intro id node retained _ witness _ other _
    rw [root id retained witness]
    exact WordOrder.nil_le _
  · intro id node word outside
    omega

theorem first_discovery_minimum {query : Query} (profile : Profile query) (cap deadline fanout wordLimit : Nat)
    (clock : RustSearchExpand.ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * fanout ≤ wordLimit)
    (bounds : ∀ key labels, Valid query key → RustSearchExpand.outgoing query key = some labels →
      2 + 2 * RustNfaOutgoing.intervals labels ≤ fanout)
    (report : RustSearchDriver.Report query) (ran : RustSearchDriver.run profile cap deadline clock = some report) :
    ArenaOrder report.after.store ∧ MinimumKeys profile report.after.store := by
  obtain ⟨actual, executed, _, order, minimum⟩ :=
    run_fifo_prefix_order profile cap deadline fanout wordLimit clock positive arithmetic bounds
  have same := Option.some.inj (executed.symm.trans ran)
  subst actual
  exact ⟨order, minimum⟩

namespace Controls

def a : Scalar := RustDebugChar.ofChar 'a'
def e : Scalar := RustDebugChar.ofChar 'é'

theorem unicode_scalar_tie : Shortlex [a, e] [e, a] := by decide +kernel

theorem shorter_beats_lexical_order : Shortlex [e] [a, a] := by decide +kernel

theorem earlier_parent_survives_larger_last_scalar : Shortlex [a, e] [e, a] :=
  ordered_children (first := [a]) (second := [e]) (by decide +kernel) (by decide +kernel) e a

end Controls

end RegexRel.RustSearchOrder
