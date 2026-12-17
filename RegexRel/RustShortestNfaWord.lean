module

public import RegexRel.RustMinimumWordShortcut

@[expose] public section

namespace RegexRel.RustShortestNfaWord

open RustMinimumWordShortcut (Word)
open WordOrder
open RustNfaArena (Nfa readState)

def Before (left right : Word) : Prop :=
  ShortlexLE left right ∧ left ≠ right

theorem before_iff (left right : Word) :
    Before left right ↔ ¬ ShortlexLE right left := by
  constructor
  · intro ⟨le,ne⟩ reverse
    exact ne (WordOrder.antisymm le reverse)
  · intro notReverse
    exact ⟨(WordOrder.total left right).resolve_right notReverse, fun same =>
      notReverse (same ▸ WordOrder.refl left)⟩

instance (left right : Word) : Decidable (Before left right) :=
  inferInstanceAs (Decidable (ShortlexLE left right ∧ left ≠ right))

structure Item where
  state : Nat
  word : Word
  deriving DecidableEq

def Item.le (left right : Item) : Prop :=
  Before left.word right.word ∨ left.word = right.word ∧ left.state ≤ right.state

instance (left right : Item) : Decidable (left.le right) :=
  inferInstanceAs (Decidable
    (Before left.word right.word ∨ left.word = right.word ∧ left.state ≤ right.state))

theorem Item.refl (item : Item) : item.le item := Or.inr ⟨rfl, Nat.le_refl _⟩

theorem Item.word_le {left right : Item} (earlier : left.le right) :
    ShortlexLE left.word right.word := by
  rcases earlier with strict | ⟨same,_⟩
  · exact strict.1
  · rw [same]
    exact WordOrder.refl _

theorem Item.total (left right : Item) : left.le right ∨ right.le left := by
  by_cases same : left.word = right.word
  · exact (Nat.le_total left.state right.state).imp
      (fun h => Or.inr ⟨same,h⟩) (fun h => Or.inr ⟨same.symm,h⟩)
  · exact (WordOrder.total left.word right.word).imp
      (fun h => Or.inl ⟨h,same⟩) (fun h => Or.inl ⟨h,Ne.symm same⟩)

theorem Item.trans {a b c : Item} (ab : a.le b) (bc : b.le c) : a.le c := by
  by_cases same : a.word = c.word
  · have ba : ShortlexLE b.word a.word := same.symm ▸ (Item.word_le bc)
    have equal := WordOrder.antisymm (Item.word_le ab) ba
    have left := ab.resolve_left (fun strict => strict.2 equal)
    have right := bc.resolve_left (fun strict => strict.2 (equal.symm.trans same))
    exact .inr ⟨same,Nat.le_trans left.2 right.2⟩
  · exact .inl ⟨WordOrder.trans (Item.word_le ab) (Item.word_le bc),same⟩

/-- A list representation of the heap, with the same minimum key and multiset
of surviving entries as deleting one minimum from the Rust heap. -/
def pop : List Item → Option (Item × List Item)
  | [] => none
  | first :: rest =>
    match pop rest with
    | none => some (first,rest)
    | some (picked,left) =>
      if first.le picked then some (first,rest) else some (picked,first :: left)

theorem pop_none_iff (heap : List Item) : pop heap = none ↔ heap = [] := by
  cases heap with
  | nil => simp [pop]
  | cons first rest =>
    rw [pop]
    split
    · simp
    · split <;> simp

theorem pop_spec {heap remaining : List Item} {selected : Item}
    (ran : pop heap = some (selected,remaining)) :
    heap.Perm (selected :: remaining) ∧ ∀ item ∈ heap, selected.le item := by
  induction heap generalizing selected remaining with
  | nil => simp [pop] at ran
  | cons first rest ih =>
    rw [pop] at ran
    cases h : pop rest with
    | none =>
      simp only [h,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨rfl,rfl⟩ := ran
      have empty := (pop_none_iff rest).mp h
      subst rest
      exact ⟨List.Perm.refl _,fun item member => (List.mem_singleton.mp member) ▸ Item.refl _⟩
    | some answer =>
      obtain ⟨picked,left⟩ := answer
      obtain ⟨permutation,small⟩ := ih h
      by_cases keep : first.le picked
      · simp [h,keep] at ran
        obtain ⟨rfl,rfl⟩ := ran
        refine ⟨List.Perm.refl _,fun item member => ?_⟩
        rcases List.mem_cons.mp member with same | tail
        · exact same ▸ Item.refl _
        · exact Item.trans keep (small item tail)
      · simp [h,keep] at ran
        obtain ⟨rfl,rfl⟩ := ran
        refine ⟨(permutation.cons first).trans (List.Perm.swap picked first left),fun item member => ?_⟩
        rcases List.mem_cons.mp member with same | tail
        · exact same.symm ▸ (Item.total first picked).resolve_left keep
        · exact small item tail

def Arc := Nat → Nat → Word → Prop

inductive Arrives (arc : Arc) (start : Nat) : Nat → Word → Prop where
  | root : Arrives arc start start []
  | step {source target : Nat} {previous emitted : Word} :
      Arrives arc start source previous → arc source target emitted →
      Arrives arc start target (previous ++ emitted)

structure Search where
  best : Nat → Option Word
  settled : Finset Nat
  heap : List Item

def Search.current (search : Search) (entry : Item) : Prop :=
  entry.state ∉ search.settled ∧ search.best entry.state = some entry.word

instance (search : Search) (entry : Item) : Decidable (search.current entry) :=
  inferInstanceAs (Decidable
    (entry.state ∉ search.settled ∧ search.best entry.state = some entry.word))

structure Invariant (arc : Arc) (start : Nat) (search : Search) : Prop where
  reachable : ∀ state word, search.best state = some word → Arrives arc start state word
  settledExact : ∀ state ∈ search.settled, ∃ best, search.best state = some best ∧
    ∀ word, Arrives arc start state word → ShortlexLE best word
  queued : ∀ entry, search.current entry → entry ∈ search.heap
  startLabel : search.best start = some []
  boundary : ∀ (source target : Nat) (settledWord emitted : Word),
    source ∈ search.settled → target ∉ search.settled →
    search.best source = some settledWord → arc source target emitted →
    ∃ best, search.best target = some best ∧ ShortlexLE best (settledWord ++ emitted)

theorem unsettled_boundary {arc : Arc} {start : Nat} {search : Search}
    (valid : Invariant arc start search) {target : Nat} {word : Word}
    (path : Arrives arc start target word) (outside : target ∉ search.settled) :
    ∃ entry, search.current entry ∧ ShortlexLE entry.word word := by
  induction path with
  | root => exact ⟨⟨start,[]⟩,⟨outside,valid.startLabel⟩,WordOrder.refl []⟩
  | @step source target previous emitted prior edge ih =>
    by_cases done : source ∈ search.settled
    · obtain ⟨least,label,minimal⟩ := valid.settledExact source done
      obtain ⟨best, found, bound⟩ := valid.boundary source target least emitted done outside label edge
      exact ⟨⟨target,best⟩,⟨outside,found⟩,
        WordOrder.trans bound (WordOrder.append (minimal previous prior) (WordOrder.refl emitted))⟩
    · obtain ⟨entry,alive,least⟩ := ih done
      have extended : ShortlexLE previous (previous ++ emitted) := by
        simpa only [List.append_nil] using WordOrder.append (WordOrder.refl previous) (nil_le emitted)
      exact ⟨entry,alive,WordOrder.trans least extended⟩

theorem next_fresh_is_minimum {arc : Arc} {start : Nat} {search : Search}
    (valid : Invariant arc start search) {chosen : Item} {remaining : List Item}
    (popped : pop search.heap = some (chosen,remaining)) (fresh : search.current chosen) :
    Arrives arc start chosen.state chosen.word ∧
      ∀ other, Arrives arc start chosen.state other → ShortlexLE chosen.word other := by
  refine ⟨valid.reachable _ _ fresh.2, ?_⟩
  intro other path
  obtain ⟨item, active, lower⟩ := unsettled_boundary valid path fresh.1
  exact WordOrder.trans (Item.word_le ((pop_spec popped).2 item (valid.queued item active))) lower

theorem empty_heap_excludes_unsettled {arc : Arc} {start : Nat} {search : Search}
    (valid : Invariant arc start search) (heapEmpty : pop search.heap = none)
    (target : Nat) (outside : target ∉ search.settled) (word : Word) :
    ¬ Arrives arc start target word := by
  intro path
  obtain ⟨item,active,_⟩ := unsettled_boundary valid path outside
  have present := valid.queued item active
  rw [(pop_none_iff _).mp heapEmpty] at present
  cases present

theorem stale_removal {arc : Arc} {start : Nat} {search : Search}
    (valid : Invariant arc start search) {chosen : Item} {remaining : List Item}
    (popped : pop search.heap = some (chosen,remaining)) (stale : ¬ search.current chosen) :
    Invariant arc start {search with heap := remaining} := by
  refine ⟨valid.reachable,valid.settledExact,?_,valid.startLabel,valid.boundary⟩
  intro entry live
  have here := (pop_spec popped).1.mem_iff.mp (valid.queued entry live)
  exact (List.mem_cons.mp here).resolve_left (fun same => stale (same ▸ live))

def Search.initial (start : Nat) : Search :=
  ⟨fun state => if state = start then some [] else none, ∅, [⟨start,[]⟩]⟩

theorem initial_invariant (arc : Arc) (start : Nat) : Invariant arc start (Search.initial start) := by
  refine ⟨?_,by simp [Search.initial],?_,by simp [Search.initial],by simp [Search.initial]⟩
  · intro state word h
    by_cases equal : state = start
    · subst state
      have nil : [] = word := by simpa [Search.initial] using h
      subst word
      exact .root
    · simp [Search.initial,equal] at h
  · rintro ⟨state,word⟩ ⟨_,h⟩
    by_cases equal : state = start
    · subst state
      have nil : [] = word := by simpa [Search.initial] using h
      subst word
      simp [Search.initial]
    · simp [Search.initial,equal] at h


def beats (entry : Item) (best : Nat → Option Word) : Bool :=
  match best entry.state with
  | none => true
  | some old => decide (Before entry.word old)

def relax (search : Search) (entry : Item) : Search :=
  if beats entry search.best then
    { search with
      best := fun state => if state = entry.state then some entry.word else search.best state
      heap := entry :: search.heap }
  else search

theorem relax_settled (search : Search) (entry : Item) :
    (relax search entry).settled = search.settled := by
  unfold relax
  split <;> rfl

theorem relax_old_bound {search : Search} (entry : Item) {state : Nat} {old : Word}
    (had : search.best state = some old) :
    ∃ current, (relax search entry).best state = some current ∧ ShortlexLE current old := by
  unfold relax
  split
  next improved =>
    by_cases same : state = entry.state
    · subst state
      have wins : Before entry.word old := by simpa [beats,had] using improved
      exact ⟨entry.word,by simp,wins.1⟩
    · exact ⟨old,by simpa only [ite_eq_right same] using had,WordOrder.refl _⟩
  next _ => exact ⟨old,had,WordOrder.refl _⟩

theorem relax_new_bound (search : Search) (entry : Item) :
    ∃ best, (relax search entry).best entry.state = some best ∧ ShortlexLE best entry.word := by
  unfold relax
  split
  · exact ⟨entry.word,by simp,WordOrder.refl _⟩
  next retained =>
    cases found : search.best entry.state with
    | none => simp [beats,found] at retained
    | some old =>
      have minimal : ¬ Before entry.word old := by simpa [beats,found] using retained
      exact ⟨old,rfl,not_not.mp (fun impossible => minimal ((before_iff _ _).mpr impossible))⟩

structure Labels (arc : Arc) (start : Nat) (search : Search) : Prop where
  reachable : ∀ state word, search.best state = some word → Arrives arc start state word
  settledExact : ∀ state ∈ search.settled, ∃ best, search.best state = some best ∧
    ∀ word, Arrives arc start state word → ShortlexLE best word
  queued : ∀ entry, search.current entry → entry ∈ search.heap
  startLabel : search.best start = some []

theorem Invariant.labels {arc : Arc} {start : Nat} {search : Search} (valid : Invariant arc start search) :
    Labels arc start search := ⟨valid.reachable,valid.settledExact,valid.queued,valid.startLabel⟩

theorem relax_labels {arc : Arc} {start : Nat} {search : Search} (known : Labels arc start search)
    (entry : Item) (path : Arrives arc start entry.state entry.word) : Labels arc start (relax search entry) := by
  unfold relax
  split
  next increased =>
    have notSettled : entry.state ∉ search.settled := by
      intro settled
      obtain ⟨old,found,minimum⟩ := known.settledExact entry.state settled
      have better : Before entry.word old := by simpa [beats,found] using increased
      exact (before_iff _ _).mp better (minimum _ path)
    have notStart : entry.state ≠ start := by
      intro same
      have found : search.best entry.state = some [] := same.symm ▸ known.startLabel
      have better : Before entry.word [] := by simpa [beats,found] using increased
      exact (before_iff _ _).mp better (nil_le _)
    constructor
    · intro state word found
      simp only at found
      by_cases same : state = entry.state
      · subst state
        have eq : entry.word = word := by simpa using found
        exact eq ▸ path
      · exact known.reachable state word (by simpa [same] using found)
    · intro state settled
      have different : state ≠ entry.state := fun same => notSettled (same ▸ settled)
      obtain ⟨best,found,least⟩ := known.settledExact state settled
      exact ⟨best,by simpa [different] using found,least⟩
    · intro other active
      rcases active with ⟨unsettled,found⟩
      have splitState := Decidable.em (other.state = entry.state)
      rcases splitState with same | different
      · have equalWord : entry.word = other.word := by simpa [same] using found
        have equal : other = entry := by
          cases other
          cases entry
          simp_all
        exact List.mem_cons.mpr (.inl equal)
      · exact List.mem_cons_of_mem _ (known.queued other ⟨unsettled,by simpa [different] using found⟩)
    · simpa [Ne.symm notStart] using known.startLabel
  next _ => exact known

def relaxList (search : Search) (entries : List Item) : Search :=
  entries.foldl relax search

theorem relax_list_labels {arc : Arc} {start : Nat} {search : Search} (known : Labels arc start search)
    (entries : List Item) (path : ∀ entry ∈ entries, Arrives arc start entry.state entry.word) :
    Labels arc start (relaxList search entries) := by
  induction entries generalizing search with
  | nil => exact known
  | cons first rest ih =>
    exact ih (relax_labels known first (path first List.mem_cons_self))
      (fun entry member => path entry (List.mem_cons_of_mem _ member))

theorem relax_list_settled (search : Search) (entries : List Item) :
    (relaxList search entries).settled = search.settled := by
  induction entries generalizing search with
  | nil => rfl
  | cons first rest ih =>
    exact (ih (relax search first)).trans (relax_settled search first)

theorem relax_list_old_bound {search : Search} {state : Nat} {word : Word}
    (prior : search.best state = some word) (entries : List Item) :
    ∃ best, (relaxList search entries).best state = some best ∧ ShortlexLE best word := by
  induction entries generalizing search word with
  | nil => exact ⟨word,prior,WordOrder.refl _⟩
  | cons first rest ih =>
    obtain ⟨middle,found,lower⟩ := relax_old_bound first prior
    obtain ⟨best,after,least⟩ := ih found
    exact ⟨best,after,WordOrder.trans least lower⟩

theorem relax_list_new_bound (search : Search) {entries : List Item} {entry : Item} (listed : entry ∈ entries) :
    ∃ best, (relaxList search entries).best entry.state = some best ∧ ShortlexLE best entry.word := by
  induction entries generalizing search with
  | nil => cases listed
  | cons first rest ih =>
    rcases List.mem_cons.mp listed with rfl | later
    · obtain ⟨middle,stored,lower⟩ := relax_new_bound search entry
      obtain ⟨best,found,least⟩ := relax_list_old_bound stored rest
      exact ⟨best,found,WordOrder.trans least lower⟩
    · exact ih (relax search first) later

def Search.mark (search : Search) (chosen : Item) (remaining : List Item) : Search :=
  {search with settled := insert chosen.state search.settled, heap := remaining}

theorem mark_labels {arc : Arc} {start : Nat} {search : Search}
    (valid : Invariant arc start search) {chosen : Item} {remaining : List Item}
    (popped : pop search.heap = some (chosen,remaining)) (fresh : search.current chosen) :
    Labels arc start (search.mark chosen remaining) := by
  refine ⟨valid.reachable,?_,?_,valid.startLabel⟩
  · intro state stored
    rcases Finset.mem_insert.mp stored with same | earlier
    · subst state
      exact ⟨chosen.word,fresh.2,(next_fresh_is_minimum valid popped fresh).2⟩
    · exact valid.settledExact state earlier
  · intro entry current
    have old : search.current entry :=
      ⟨fun h => current.1 (Finset.mem_insert_of_mem h),current.2⟩
    have kept := (pop_spec popped).1.mem_iff.mp (valid.queued entry old)
    exact (List.mem_cons.mp kept).resolve_left
      (fun same => current.1 (by simp [Search.mark,same]))

structure Outgoing (arc : Arc) (entries : Nat → List (Nat × Word)) : Prop where
  sound : ∀ source target word, (target,word) ∈ entries source → arc source target word
  complete : ∀ source target word, arc source target word →
    ∃ least, (target,least) ∈ entries source ∧ ShortlexLE least word

def offers (entries : Nat → List (Nat × Word)) (chosen : Item) : List Item :=
  (entries chosen.state).map fun (target,word) => ⟨target,chosen.word ++ word⟩

theorem expansion_invariant {arc : Arc} {start : Nat} {search : Search}
    (entries : Nat → List (Nat × Word)) (enumerated : Outgoing arc entries)
    (valid : Invariant arc start search) {chosen : Item} {remaining : List Item}
    (popped : pop search.heap = some (chosen,remaining)) (fresh : search.current chosen) :
    Invariant arc start (relaxList (search.mark chosen remaining) (offers entries chosen)) := by
  let marked := search.mark chosen remaining
  let todo := offers entries chosen
  let after := relaxList marked todo
  have sound : ∀ entry ∈ todo, Arrives arc start entry.state entry.word := by
    intro item found
    obtain ⟨⟨target,word⟩,mem,rfl⟩ := List.mem_map.mp found
    exact .step (valid.reachable _ _ fresh.2) (enumerated.sound _ _ _ mem)
  have labels := relax_list_labels (mark_labels valid popped fresh) todo sound
  refine ⟨labels.reachable,labels.settledExact,labels.queued,labels.startLabel,?_⟩
  intro source target settledWord emitted wasSettled outside label edge
  rw [relax_list_settled] at wasSettled outside
  have beforeLabel : marked.best source = some settledWord := by
    obtain ⟨old,stored,least⟩ := (mark_labels valid popped fresh).settledExact source wasSettled
    obtain ⟨found,remainingLabel,h⟩ := relax_list_old_bound stored todo
    have equal : found = settledWord := Option.some.inj (remainingLabel.symm.trans label)
    have oldEqual : old = settledWord :=
      WordOrder.antisymm (least _ (labels.reachable _ _ label)) (equal ▸ h)
    exact oldEqual ▸ stored
  rcases Finset.mem_insert.mp wasSettled with atChosen | earlier
  · subst source
    have wordEq : chosen.word = settledWord := Option.some.inj (fresh.2.symm.trans beforeLabel)
    obtain ⟨least,present,lower⟩ := enumerated.complete chosen.state target emitted edge
    have listed : ⟨target,chosen.word ++ least⟩ ∈ todo := List.mem_map.mpr ⟨(target,least),present,rfl⟩
    obtain ⟨best,found,small⟩ := relax_list_new_bound marked listed
    exact ⟨best,found,WordOrder.trans (wordEq ▸ small)
      (WordOrder.append (WordOrder.refl settledWord) lower)⟩
  · have missed : target ∉ search.settled := fun h => outside (Finset.mem_insert_of_mem h)
    obtain ⟨old,oldStored,bound⟩ := valid.boundary source target settledWord emitted earlier missed beforeLabel edge
    obtain ⟨best,retained,smaller⟩ := relax_list_old_bound (search := marked) oldStored todo
    exact ⟨best,retained,WordOrder.trans smaller bound⟩


open RustNfaArena (Transition NfaWF interpret)

def transitionMinimum (edge : Transition) : Option (Nat × Word) :=
  match raw : RustIntervals.minimumRaw edge.label.val with
  | none => none
  | some n => some (edge.target,[⟨n,(RustIntervals.minimumRaw_sound raw).1⟩])

theorem transition_minimum_sound (edge : Transition) (target : Nat) (word : Word)
    (picked : transitionMinimum edge = some (target,word)) :
    target = edge.target ∧ ∃ letter, word = [letter] ∧ RustIntervals.test edge.label.val letter = true := by
  unfold transitionMinimum at picked
  split at picked
  · simp at picked
  next raw found =>
    have same := Option.some.inj picked
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    obtain ⟨letter,equal,checked,_⟩ := RustIntervals.minimumRaw_correct edge.label.val
      edge.label.property.1 edge.label.property.2 found
    have scalar : (⟨raw, (RustIntervals.minimumRaw_sound found).1⟩ : Scalar) = letter := Subtype.ext equal.symm
    exact ⟨rfl,letter,by rw [scalar],checked⟩

theorem transition_minimum_covers (edge : Transition) (letter : Scalar)
    (accepted : RustIntervals.test edge.label.val letter = true) :
    ∃ word, transitionMinimum edge = some (edge.target,word) ∧ ShortlexLE word [letter] := by
  unfold transitionMinimum
  split
  next absent =>
    have no := (RustIntervals.minimumRaw_none_iff _ edge.label.property.1 edge.label.property.2).mp absent letter
    rw [accepted] at no
    cases no
  next raw found =>
    obtain ⟨least,equal,_,lower⟩ := RustIntervals.minimumRaw_correct edge.label.val
      edge.label.property.1 edge.label.property.2 found
    have scalar : (⟨raw, (RustIntervals.minimumRaw_sound found).1⟩ : Scalar) = least := Subtype.ext equal.symm
    exact ⟨[least],by rw [scalar],(singleton_iff _ _).mpr (lower letter accepted)⟩

def outgoing (nfa : Nfa) (source : Nat) : List (Nat × Word) :=
  match readState nfa.states source with
  | none => []
  | some state =>
    state.epsilon.map (fun target => (target,[])) ++ state.transitions.filterMap transitionMinimum

def RawArc (nfa : Nfa) (source target : Nat) (word : Word) : Prop :=
  ∃ row, readState nfa.states source = some row ∧
    ((target ∈ row.epsilon ∧ word = []) ∨
      ∃ edge ∈ row.transitions, edge.target = target ∧
        ∃ letter, word = [letter] ∧ RustIntervals.test edge.label.val letter = true)

theorem outgoing_contract (nfa : Nfa) : Outgoing (RawArc nfa) (outgoing nfa) := by
  constructor
  · intro source target word chosen
    unfold outgoing at chosen
    cases read : readState nfa.states source with
    | none => simp [read] at chosen
    | some row =>
      simp only [read,List.mem_append] at chosen
      rcases chosen with eps | labeled
      · obtain ⟨next,present,equal⟩ := List.mem_map.mp eps
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
        exact ⟨row,read,.inl ⟨present,rfl⟩⟩
      · obtain ⟨edge,present,computed⟩ := List.mem_filterMap.mp labeled
        obtain ⟨same,letter,spelling,readLetter⟩ := transition_minimum_sound edge target word computed
        exact ⟨row,read,.inr ⟨edge,present,same.symm,letter,spelling,readLetter⟩⟩
  · intro source target word edge
    obtain ⟨row,read,epsilon | labeled⟩ := edge
    · obtain ⟨present,rfl⟩ := epsilon
      exact ⟨[],by simp [outgoing,read,List.mem_append,List.mem_map,present],WordOrder.refl _⟩
    · obtain ⟨edge,present,rfl,letter,rfl,accepted⟩ := labeled
      obtain ⟨least,selected,lower⟩ := transition_minimum_covers edge letter accepted
      exact ⟨least,by
        simp only [outgoing,read,List.mem_append,List.mem_filterMap]
        exact Or.inr ⟨edge,present,selected⟩,lower⟩

theorem raw_arc_bounded {resources nfa} (valid : NfaWF resources nfa)
    {p q w} (edge : RawArc nfa p q w) : p < nfa.states.length ∧ q < nfa.states.length := by
  obtain ⟨row,read,kind⟩ := edge
  have existsRow : row ∈ nfa.states := List.mem_of_getElem? read
  have source : p < nfa.states.length := by
    by_contra outside
    have absent := List.getElem?_eq_none (Nat.le_of_not_gt outside)
    rw [readState,absent] at read
    cases read
  refine ⟨source,?_⟩
  rcases kind with ⟨eps,_⟩ | ⟨edge,member,rfl,_,_,_⟩
  · exact valid.epsilonTargets row existsRow q eps
  · exact valid.labeledTargets row existsRow edge member

theorem raw_arc_iff {resources nfa} (valid : NfaWF resources nfa)
    (p q : Fin nfa.states.length) (word : Word) :
    RawArc nfa p.val q.val word ↔
      ∃ label : Option Scalar, label.toList = word ∧ (interpret nfa valid).edge p label q = true := by
  have read := RustNfaArena.read_state_admitted nfa.states p.val p.isLt
  constructor
  · rintro ⟨row,observed,kind⟩
    have same := Option.some.inj (read.symm.trans observed)
    subst row
    rcases kind with ⟨eps,rfl⟩ | ⟨edge,member,target,letter,rfl,labeled⟩
    · exact ⟨none,rfl,by simpa [interpret] using eps⟩
    · exact ⟨some letter,rfl,by
        simp only [interpret,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨edge,member,target,labeled⟩⟩
  · rintro ⟨label,rfl,edge⟩
    refine ⟨_,read,?_⟩
    cases label with
    | none => exact Or.inl ⟨by simpa [interpret] using edge,rfl⟩
    | some letter =>
      simp only [interpret,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at edge
      obtain ⟨transition,member,target,accepted⟩ := edge
      exact Or.inr ⟨transition,member,target,letter,rfl,accepted⟩

theorem path_to_arrival {resources nfa} (valid : NfaWF resources nfa)
    {source target : Fin nfa.states.length} {emit : Word}
    (path : (interpret nfa valid).Path source emit target)
    {prior : Word} (entry : Arrives (RawArc nfa) nfa.start source.val prior) :
    Arrives (RawArc nfa) nfa.start target.val (prior ++ emit) := by
  induction path generalizing prior with
  | refl => simpa using entry
  | @step p q r label word edge tail ih =>
    have taken := Arrives.step entry ((raw_arc_iff valid p q label.toList).mpr ⟨label,rfl,edge⟩)
    simpa only [List.append_assoc] using ih taken

theorem arrival_to_path {resources nfa} (valid : NfaWF resources nfa)
    {target : Nat} {word : Word} (arrived : Arrives (RawArc nfa) nfa.start target word) :
    ∃ goal : Fin nfa.states.length, goal.val = target ∧
      (interpret nfa valid).Path ⟨nfa.start,valid.startValid⟩ word goal := by
  induction arrived with
  | root => exact ⟨⟨_,valid.startValid⟩,rfl,EPath.refl _⟩
  | @step source target previous emitted entry edge ih =>
    obtain ⟨state,rfl,prior⟩ := ih
    let goal : Fin nfa.states.length := ⟨target,(raw_arc_bounded valid edge).2⟩
    obtain ⟨label,rfl,present⟩ := (raw_arc_iff valid state goal emitted).mp edge
    exact ⟨goal,rfl,prior.append (EPath.single label present)⟩

theorem raw_accepts_iff {resources nfa} (valid : NfaWF resources nfa) (word : Word) :
    Arrives (RawArc nfa) nfa.start nfa.accept word ↔
      word ∈ (interpret nfa valid).toMathlib.accepts := by
  rw [← FinENFA.accepts_iff_mathlib]
  constructor
  · intro arrived
    obtain ⟨last,identity,path⟩ := arrival_to_path valid arrived
    exact ⟨⟨_,valid.startValid⟩,by simp [interpret],last,by simp [interpret,identity],path⟩
  · rintro ⟨first,fromStart,last,accepted,path⟩
    have startId : first.val = nfa.start := by
      have same : first = ⟨nfa.start,valid.startValid⟩ := by simpa [interpret] using fromStart
      exact congrArg Fin.val same
    have endId : last.val = nfa.accept := by simpa [interpret] using accepted
    have arrived := path_to_arrival valid path (show Arrives (RawArc nfa) nfa.start first.val []
      from startId.symm ▸ Arrives.root)
    simpa only [endId,List.nil_append] using arrived

inductive Stop where
  | found (word : Word)
  | exhausted
  | timedOut
  | stateLimit
  | incomplete

inductive Turn where
  | stop (stop : Stop)
  | more (search : Search)

def advance (nfa : Nfa) (cap : Nat) (live : Bool) (search : Search) : Turn :=
  match pop search.heap with
  | none => .stop .exhausted
  | some (item,remaining) =>
    if !live then .stop .timedOut
    else if !decide (search.current item) then .more {search with heap := remaining}
    else if cap ≤ search.settled.card then .stop .stateLimit
    else if item.state = nfa.accept then .stop (.found item.word)
    else .more (relaxList (search.mark item remaining) (offers (outgoing nfa) item))

def Sound (nfa : Nfa) : Stop → Prop
  | .found word => Arrives (RawArc nfa) nfa.start nfa.accept word ∧
    ∀ other, Arrives (RawArc nfa) nfa.start nfa.accept other → ShortlexLE word other
  | .exhausted => ∀ word, ¬ Arrives (RawArc nfa) nfa.start nfa.accept word
  | .timedOut | .stateLimit | .incomplete => True

theorem advance_sound (nfa : Nfa) (cap : Nat) (live : Bool) (search : Search)
    (valid : Invariant (RawArc nfa) nfa.start search) (openAccept : nfa.accept ∉ search.settled) :
    match advance nfa cap live search with
    | .stop result => Sound nfa result
    | .more next => Invariant (RawArc nfa) nfa.start next ∧ nfa.accept ∉ next.settled := by
  cases popped : pop search.heap with
  | none =>
    simpa only [advance,popped,Sound] using empty_heap_excludes_unsettled valid popped nfa.accept openAccept
  | some pair =>
    obtain ⟨item,left⟩ := pair
    cases live with
    | false => simp [advance,popped,Sound]
    | true =>
      by_cases fresh : search.current item
      · by_cases limited : cap ≤ search.settled.card
        · simp [advance,popped,fresh,limited,Sound]
        · by_cases reached : item.state = nfa.accept
          · have result := next_fresh_is_minimum valid popped fresh
            simp only [advance,popped,Bool.not_true,Bool.false_eq_true,ite_false,
              fresh,decide_true,limited,reached,ite_true,Sound]
            simpa only [reached] using result
          · have next := expansion_invariant (outgoing nfa) (outgoing_contract nfa) valid popped fresh
            have openNext : nfa.accept ∉ (relaxList (search.mark item left) (offers (outgoing nfa) item)).settled := by
              simpa [relax_list_settled,Search.mark,Ne.symm reached] using openAccept
            simpa [advance,popped,fresh,limited,reached] using And.intro next openNext
      · simpa [advance,popped,fresh] using
          And.intro (stale_removal valid popped fresh) openAccept

def run (nfa : Nfa) (cap : Nat) (live : Nat → Bool) : Nat → Nat → Search → Stop
  | 0, _, _ => .incomplete
  | fuel+1, index, search =>
    match advance nfa cap (live index) search with
    | .stop done => done
    | .more next => run nfa cap live fuel (index+1) next

theorem run_sound (nfa : Nfa) (cap : Nat) (live : Nat → Bool) (fuel index : Nat) (search : Search)
    (valid : Invariant (RawArc nfa) nfa.start search) (openAccept : nfa.accept ∉ search.settled) :
    Sound nfa (run nfa cap live fuel index search) := by
  induction fuel generalizing index search with
  | zero => trivial
  | succ fuel ih =>
    rw [run]
    have sound := advance_sound nfa cap (live index) search valid openAccept
    split
    next done ran => simpa only [ran] using sound
    next next ran =>
      rw [ran] at sound
      exact ih _ _ sound.1 sound.2

theorem run_minimum {resources nfa} (valid : NfaWF resources nfa)
    (cap fuel : Nat) (live : Nat → Bool) :
    match run nfa cap live fuel 0 (Search.initial nfa.start) with
    | .found word => IsMinimum (interpret nfa valid).toMathlib.accepts word
    | .exhausted => (interpret nfa valid).toMathlib.accepts = 0
    | _ => True := by
  have sound := run_sound nfa cap live fuel 0 (Search.initial nfa.start)
    (initial_invariant _ _) (by simp [Search.initial])
  split
  next word result =>
    rw [result] at sound
    exact ⟨(raw_accepts_iff valid word).mp sound.1,
      fun other accepted => sound.2 other ((raw_accepts_iff valid other).mpr accepted)⟩
  next result =>
    rw [result] at sound
    ext word
    constructor
    · intro member
      exact False.elim (sound word ((raw_accepts_iff valid word).mpr member))
    · simp
  all_goals trivial


def maximumDegree (nfa : Nfa) : Nat :=
  (nfa.states.map (fun row => row.epsilon.length + row.transitions.length)).foldr max 0

private theorem member_le_max {degrees : List Nat} {d : Nat} (present : d ∈ degrees) :
    d ≤ degrees.foldr max 0 := by
  induction degrees with
  | nil => cases present
  | cons a rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact le_max_left _ _
    · exact (ih later).trans (le_max_right _ _)

theorem outgoing_bounded (nfa : Nfa) (state : Nat) :
    (outgoing nfa state).length ≤ maximumDegree nfa := by
  unfold outgoing
  cases read : readState nfa.states state with
  | none => exact Nat.zero_le _
  | some row =>
    have rowExists := List.mem_of_getElem? read
    have degree := member_le_max (List.mem_map.mpr ⟨row,rowExists,rfl⟩ :
      row.epsilon.length + row.transitions.length ∈
        nfa.states.map (fun row => row.epsilon.length + row.transitions.length))
    have kept := List.length_filterMap_le (f := transitionMinimum) (l := row.transitions)
    simpa only [List.length_append,List.length_map,maximumDegree] using
      (Nat.add_le_add_left kept row.epsilon.length).trans degree

theorem relax_length (search : Search) (item : Item) :
    (relax search item).heap.length ≤ search.heap.length + 1 := by
  unfold relax
  split
  · exact Nat.le_refl _
  · omega

theorem relax_list_length (search : Search) (items : List Item) :
    (relaxList search items).heap.length ≤ search.heap.length + items.length := by
  induction items generalizing search with
  | nil => simp [relaxList]
  | cons item rest ih =>
    have next := ih (relax search item)
    have added := relax_length search item
    change (relaxList (relax search item) rest).heap.length ≤
      search.heap.length + (item :: rest).length
    simp only [List.length_cons]
    omega

theorem arrived_bounded {resources nfa} (valid : NfaWF resources nfa)
    {state word} (arrived : Arrives (RawArc nfa) nfa.start state word) :
    state < nfa.states.length := by
  cases arrived with
  | root => exact valid.startValid
  | step _ edge => exact (raw_arc_bounded valid edge).2

theorem settled_bounded {resources nfa search} (valid : NfaWF resources nfa)
    (known : Invariant (RawArc nfa) nfa.start search) :
    search.settled ⊆ Finset.range nfa.states.length := by
  intro state settled
  obtain ⟨word,seen,_⟩ := known.settledExact state settled
  exact Finset.mem_range.mpr (arrived_bounded valid (known.reachable _ _ seen))

def potential (nfa : Nfa) (search : Search) : Nat :=
  search.heap.length + (nfa.states.length - search.settled.card) * (maximumDegree nfa + 1)

theorem advance_decreases {resources nfa search next} (valid : NfaWF resources nfa)
    (known : Invariant (RawArc nfa) nfa.start search) (cap : Nat) (live : Bool)
    (stepped : advance nfa cap live search = .more next) :
    potential nfa next < potential nfa search := by
  cases popped : pop search.heap with
  | none => simp [advance,popped] at stepped
  | some pair =>
    obtain ⟨item,remaining⟩ := pair
    have length := (pop_spec popped).1.length_eq
    simp only [List.length_cons] at length
    cases live with
    | false => simp [advance,popped] at stepped
    | true =>
      by_cases fresh : search.current item
      · by_cases limited : cap ≤ search.settled.card
        · simp [advance,popped,fresh,limited] at stepped
        · by_cases reached : item.state = nfa.accept
          · simp [advance,popped,fresh,limited,reached] at stepped
          · simp only [advance,popped,Bool.not_true,Bool.false_eq_true,ite_false,fresh,
              decide_true,limited,reached,Turn.more.injEq] at stepped
            subst next
            have remainingStates : search.settled.card < nfa.states.length := by
              have later : insert item.state search.settled ⊆ Finset.range nfa.states.length := by
                intro state stored
                rcases Finset.mem_insert.mp stored with rfl | old
                · exact Finset.mem_range.mpr (arrived_bounded valid (known.reachable _ _ fresh.2))
                · exact settled_bounded valid known old
              have cardinality := Finset.card_le_card later
              simp [Finset.card_insert_of_notMem fresh.1] at cardinality
              omega
            have removedOne : nfa.states.length - search.settled.card =
                nfa.states.length - (search.settled.card + 1) + 1 := by omega
            have added := relax_list_length (search.mark item remaining) (offers (outgoing nfa) item)
            have upper := outgoing_bounded nfa item.state
            simp only [offers,List.length_map,Search.mark] at added
            unfold potential
            rw [relax_list_settled]
            simp only [Search.mark,offers,Finset.card_insert_of_notMem fresh.1]
            rw [removedOne,Nat.add_mul]
            omega
      · have same : {search with heap := remaining} = next := by
          simpa [advance,popped,fresh] using stepped
        subst next
        simp only [potential]
        omega

theorem sufficient_fuel {resources nfa} (valid : NfaWF resources nfa)
    (cap : Nat) (live : Nat → Bool) (fuel index : Nat) (search : Search)
    (known : Invariant (RawArc nfa) nfa.start search) (openAccept : nfa.accept ∉ search.settled)
    (room : potential nfa search < fuel) :
    run nfa cap live fuel index search ≠ .incomplete := by
  induction fuel generalizing index search with
  | zero => omega
  | succ fuel ih =>
    rw [run]
    cases turn : advance nfa cap (live index) search with
    | stop answer =>
      intro impossible
      change answer = .incomplete at impossible
      subst answer
      unfold advance at turn
      split at turn
      · cases turn
      · split at turn
        · cases turn
        · split at turn
          · cases turn
          · split at turn
            · cases turn
            · split at turn <;> cases turn
    | more next =>
      have moved := advance_sound nfa cap (live index) search known openAccept
      rw [turn] at moved
      exact ih _ _ moved.1 moved.2 (by
        have := advance_decreases valid known cap (live index) turn
        omega)

def searchWord (nfa : Nfa) (cap : Nat) (live : Nat → Bool) : Stop :=
  let initial := Search.initial nfa.start
  run nfa cap live (potential nfa initial + 1) 0 initial

theorem priority_search_minimum {resources nfa} (valid : NfaWF resources nfa)
    (cap : Nat) (live : Nat → Bool) :
    searchWord nfa cap live ≠ .incomplete ∧
      match searchWord nfa cap live with
      | .found word => IsMinimum (interpret nfa valid).toMathlib.accepts word
      | .exhausted => (interpret nfa valid).toMathlib.accepts = 0
      | _ => True := by
  exact ⟨sufficient_fuel valid cap live _ _ _
    (initial_invariant _ _) (by simp [Search.initial]) (by omega),
    run_minimum valid cap _ live⟩

end RegexRel.RustShortestNfaWord
