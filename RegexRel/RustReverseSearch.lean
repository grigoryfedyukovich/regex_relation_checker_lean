module

public import RegexRel.RustMinimizedBackend
public import RegexRel.Reversal
public import RegexRel.RustMinimumWordShortcut
public import RegexRel.RustNfaBackend

@[expose] public section

namespace RegexRel.RustReverseSearch

open RustMinimumWordShortcut (Word)
open WordOrder

abbrev Edge := Nat × Scalar
abbrev Incoming := Nat → List Edge

inductive OriginalPath (incoming : Incoming) : Nat → Word → Prop where
  | root : OriginalPath incoming 0 []
  | prepend {parent node : Nat} {letter : Scalar} {word : Word} :
    (parent,letter) ∈ incoming node → OriginalPath incoming parent word →
    OriginalPath incoming node (letter :: word)

structure Layered (incoming : Incoming) (depth : Nat → Option Nat) : Prop where
  root : depth 0 = some 0
  zero : ∀ node, depth node = some 0 → node = 0
  parent : ∀ node current, depth node = some (current + 1) →
    ∀ parent letter, (parent,letter) ∈ incoming node → depth parent = some current
  hasIncoming : ∀ node current, depth node = some (current + 1) → ∃ edge, edge ∈ incoming node
  noRootIncoming : incoming 0 = []

theorem evaluated_depth {incoming depth} (graph : Layered incoming depth)
    {node word} (path : OriginalPath incoming node word) (n : Nat) (label : depth node = some n) :
    word.length = n := by
  induction path generalizing n with
  | root => exact Option.some.inj (graph.root.symm.trans label)
  | @prepend parent node letter word edge path ih =>
    cases n with
    | zero =>
      have isRoot := graph.zero node label
      subst node
      rw [graph.noRootIncoming] at edge
      cases edge
    | succ n =>
      simp [ih n (graph.parent node n label parent letter edge)]

def edges (incoming : Incoming) (viable : List Nat) : List Edge :=
  viable.flatMap incoming

def predecessors (labels : List Edge) (letter : Scalar) : List Nat :=
  labels.filterMap fun (node,selected) => if selected = letter then some node else none

theorem mem_predecessors (labels : List Edge) (letter : Scalar) (node : Nat) :
    node ∈ predecessors labels letter ↔ (node,letter) ∈ labels := by
  simp only [predecessors,List.mem_filterMap]
  constructor
  · rintro ⟨⟨parent,value⟩,member,accepted⟩
    by_cases same : value = letter
    · have also : parent = node := by simpa [same] using accepted
      subst value parent
      exact member
    · simp [same] at accepted
  · intro accepted
    exact ⟨(node,letter),accepted,by simp⟩

def reconstruct (incoming : Incoming) : Nat → List Nat → Option Word
  | 0, viable => if 0 ∈ viable then some [] else none
  | depth + 1, viable => do
    let labels := edges incoming viable
    let best ← (labels.map Prod.snd).min?
    let suffix ← reconstruct incoming depth (predecessors labels best)
    some (best :: suffix)

def TargetWords (incoming : Incoming) (viable : List Nat) : Language Scalar :=
  {word | ∃ node ∈ viable, OriginalPath incoming node word}

private theorem scalar_min_exact (letters : List Scalar) {least : Scalar}
    (selected : letters.min? = some least) : least ∈ letters ∧ ∀ x ∈ letters, least ≤ x := by
  let : Std.LawfulOrderMin Scalar :=
    {le_min_iff := fun _ _ _ => _root_.le_min_iff
     min_eq_or := fun a b => by
      rcases le_total a b with order | order
      · exact Or.inl (min_eq_left order)
      · exact Or.inr (min_eq_right order)}
  exact List.min?_eq_some_iff.mp selected

private theorem member_of_nonempty {α : Type} {xs : List α} (h : xs ≠ []) : ∃ x, x ∈ xs := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons x xs => exact ⟨x,by simp⟩

theorem greedy_reconstruction {incoming depth} (graph : Layered incoming depth) (d : Nat)
    (viable : List Nat) (nonempty : viable ≠ [])
    (sameDepth : ∀ id ∈ viable, depth id = some d) :
    ∃ word, reconstruct incoming d viable = some word ∧ IsMinimum (TargetWords incoming viable) word := by
  induction d generalizing viable with
  | zero =>
    obtain ⟨target,member⟩ : ∃ target, target ∈ viable := member_of_nonempty nonempty
    have actual : target = 0 := graph.zero target (sameDepth target member)
    have viableRoot : 0 ∈ viable := actual ▸ member
    refine ⟨[],by simp [reconstruct,viableRoot],⟨0,viableRoot,.root⟩,?_⟩
    exact fun other _ => nil_le other
  | succ d ih =>
    let labels := edges incoming viable
    have available : (labels.map Prod.snd) ≠ [] := by
      obtain ⟨target,member⟩ : ∃ target, target ∈ viable := member_of_nonempty nonempty
      obtain ⟨edge,found⟩ := graph.hasIncoming target d (sameDepth target member)
      have registered : edge ∈ labels := List.mem_flatMap.mpr ⟨target,member,found⟩
      exact List.ne_nil_of_mem (List.mem_map_of_mem registered)
    obtain ⟨best,selected⟩ : ∃ best, (labels.map Prod.snd).min? = some best := by
      cases minimum : (labels.map Prod.snd).min? with
      | none => exact False.elim (available (List.min?_eq_none_iff.mp minimum))
      | some best => exact ⟨best,rfl⟩
    obtain ⟨listed,small⟩ := scalar_min_exact _ selected
    obtain ⟨edge,present,color⟩ := List.mem_map.mp listed
    have observed : (edge.1,best) ∈ labels := by simpa only [← color,Prod.eta] using present
    have still : predecessors labels best ≠ [] :=
      List.ne_nil_of_mem ((mem_predecessors _ _ _).mpr observed)
    have parentDepth : ∀ id ∈ predecessors labels best, depth id = some d := by
      intro id parent
      obtain ⟨target,viable,edge⟩ := List.mem_flatMap.mp ((mem_predecessors _ _ _).mp parent)
      exact graph.parent target d (sameDepth target viable) id best edge
    obtain ⟨suffix,read,found,shortest⟩ := ih _ still parentDepth
    refine ⟨best::suffix,by simp [reconstruct,← show labels = edges incoming viable from rfl,selected,read],
      ?_,?_⟩
    · obtain ⟨parent,stored,path⟩ := found
      obtain ⟨target,viable,edge⟩ := List.mem_flatMap.mp ((mem_predecessors _ _ _).mp stored)
      exact ⟨target,viable,.prepend edge path⟩
    · rintro other ⟨target,member,path⟩
      cases path with
      | root =>
        have atRoot := sameDepth 0 member
        rw [graph.root] at atRoot
        simp at atRoot
      | @prepend parent node letter word edge path =>
        have beside : (parent,letter) ∈ labels := List.mem_flatMap.mpr ⟨target,member,edge⟩
        have less := small letter (List.mem_map_of_mem beside)
        by_cases same : best = letter
        · subst letter
          have shortestTail := shortest word ⟨parent,(mem_predecessors _ _ _).mpr beside,path⟩
          exact WordOrder.append (WordOrder.refl [best]) shortestTail
        · have shape : word.length = d :=
            evaluated_depth graph path d (graph.parent target d (sameDepth target member) parent letter edge)
          have suffixShape : suffix.length = d := by
            obtain ⟨s,ss,pp⟩ := found
            exact evaluated_depth graph pp d (parentDepth s ss)
          refine Or.inr ⟨by simp [suffixShape,shape],le_of_lt ?_⟩
          exact List.Lex.rel (lt_of_le_of_ne less same)

-- Equivalent accepting targets can be retained in any order or with duplicate IDs.
theorem reconstruction_viable_set {incoming depth} (graph : Layered incoming depth) (d : Nat)
    (viable other : List Nat) (sameMembers : ∀ n, n ∈ viable ↔ n ∈ other)
    (nonempty : viable ≠ []) (sameDepth : ∀ id ∈ viable, depth id = some d) :
    reconstruct incoming d viable = reconstruct incoming d other := by
  obtain ⟨word,first,minFirst⟩ := greedy_reconstruction graph d viable nonempty sameDepth
  have otherNonempty : other ≠ [] := by
    obtain ⟨target,member⟩ := member_of_nonempty nonempty
    exact List.ne_nil_of_mem ((sameMembers target).mp member)
  obtain ⟨otherWord,second,minSecond⟩ := greedy_reconstruction graph d other otherNonempty
    (fun id member => sameDepth id ((sameMembers id).mpr member))
  have identical : TargetWords incoming viable = TargetWords incoming other := by
    ext w
    constructor <;> rintro ⟨id,member,path⟩
    · exact ⟨id,(sameMembers id).mp member,path⟩
    · exact ⟨id,(sameMembers id).mpr member,path⟩
  rw [first,second]
  exact congrArg some (IsMinimum.unique (identical ▸ minFirst) minSecond)


open RustMinimizedBackend (Covers UsesColumns)

theorem dead_run {S : Type} (machine : Machine Scalar S) (dead : S)
    (absorbs : ∀ letter, machine.step dead letter = dead) (word : Word) :
    machine.runFrom dead word = dead := by
  induction word with
  | nil => rfl
  | cons first rest ih => simpa only [Machine.runFrom_cons,absorbs] using ih

theorem reverse_representative_word {S : Type} (machine : Machine Scalar S)
    (dead : S) (letters : S → List Scalar) (coverage : Covers machine dead letters)
    (absorbs : ∀ letter, machine.step dead letter = dead) (deadRejects : machine.accept dead = false)
    (start : S) (word : Word) (accepted : machine.accept (machine.runFrom start word) = true) :
    ∃ representative, UsesColumns machine letters start representative ∧
      machine.runFrom start representative = machine.runFrom start word ∧
      representative.length = word.length ∧ ShortlexLE representative.reverse word.reverse := by
  induction word generalizing start with
  | nil => exact ⟨[],trivial,rfl,rfl,WordOrder.refl _⟩
  | cons head tail ih =>
    rcases coverage start head with ⟨least,admitted,smaller,same⟩ | omitted
    · obtain ⟨rest,used,last,length,order⟩ := ih (machine.step start head)
        (by simpa only [Machine.runFrom_cons] using accepted)
      refine ⟨least::rest,⟨admitted,?_⟩,?_⟩
      · simpa only [same] using used
      · refine ⟨?_,by simp [length],?_⟩
        · simpa only [Machine.runFrom_cons,same] using last
        · simpa only [List.reverse_cons] using
            WordOrder.append order ((WordOrder.singleton_iff least head).mpr smaller)
    · simp [Machine.runFrom_cons,omitted,dead_run machine dead absorbs,deadRejects] at accepted

structure DagNode (S : Type) where
  key : S
  depth : Nat
  incoming : List Edge

def addEqualDepth {S : Type} (node : DagNode S) (candidateDepth : Nat) (edge : Edge) : DagNode S :=
  if candidateDepth = node.depth then {node with incoming := node.incoming ++ [edge]}
  else node

theorem retained_equal_depth {S : Type} (node : DagNode S) (depth : Nat) (edge selected : Edge) :
    selected ∈ (addEqualDepth node depth edge).incoming ↔
      selected ∈ node.incoming ∨ depth = node.depth ∧ selected = edge := by
  unfold addEqualDepth
  by_cases same : depth = node.depth <;> simp [same]

theorem retain_preserves_key_depth {S : Type} (node : DagNode S) (depth : Nat) (edge : Edge) :
    (addEqualDepth node depth edge).key = node.key ∧ (addEqualDepth node depth edge).depth = node.depth := by
  unfold addEqualDepth
  split <;> exact ⟨rfl,rfl⟩

/-- A finished breadth-first layer records both the absence of shorter
representative hits and coverage of every representative hit on the layer. -/
structure CompletedLayer {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (incoming : Incoming) (depths : Nat → Option Nat) (depth : Nat) (targets : List Nat) : Prop where
  layered : Layered incoming depths
  targetsExist : targets ≠ []
  uniform : ∀ node ∈ targets, depths node = some depth
  sound : ∀ word ∈ TargetWords incoming targets, machine.accept (machine.run word.reverse) = true
  lowerBound : ∀ word, UsesColumns machine letters machine.start word →
    machine.accept (machine.run word) = true → depth ≤ word.length
  completeAtDepth : ∀ word, UsesColumns machine letters machine.start word →
    machine.accept (machine.run word) = true → word.length = depth →
    word.reverse ∈ TargetWords incoming targets

theorem original_shortlex_from_layer {S : Type} (machine : Machine Scalar S)
    (dead : S) (letters : S → List Scalar) (coverage : Covers machine dead letters)
    (absorbs : ∀ letter, machine.step dead letter = dead) (deadRejects : machine.accept dead = false)
    (original : Language Scalar)
    (reversed : ∀ word, machine.accept (machine.run word.reverse) = true ↔ word ∈ original)
    (incoming : Incoming) (depths : Nat → Option Nat) (depth : Nat) (targets : List Nat)
    (layer : CompletedLayer machine letters incoming depths depth targets) :
    ∃ witness, reconstruct incoming depth targets = some witness ∧ IsMinimum original witness := by
  obtain ⟨word,computed,witness⟩ :=
    greedy_reconstruction layer.layered depth targets layer.targetsExist layer.uniform
  have length : word.length = depth := by
    obtain ⟨node,listed,path⟩ := witness.1
    exact evaluated_depth layer.layered path depth (layer.uniform node listed)
  refine ⟨word,computed,(reversed word).mp (layer.sound word witness.1),?_⟩
  intro challenger admitted
  have accepted := (reversed challenger).mpr admitted
  obtain ⟨replacement,uses,same,measure,order⟩ :=
    reverse_representative_word machine dead letters coverage absorbs deadRejects machine.start challenger.reverse accepted
  have replacementAccepted : machine.accept (machine.run replacement) = true := by
    simpa only [Machine.run,same] using accepted
  have minimal := layer.lowerBound replacement uses replacementAccepted
  by_cases sameSize : challenger.length = depth
  · have membership := layer.completeAtDepth replacement uses replacementAccepted (by simpa [measure] using sameSize)
    exact WordOrder.trans (witness.2 _ membership) (by simpa using order)
  · apply Or.inl
    rw [length]
    simpa [measure] using Nat.lt_of_le_of_ne minimal (by simpa [measure,eq_comm] using sameSize)


inductive RestrictedPath {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar) :
    S → Word → Prop where
  | root : RestrictedPath machine letters machine.start []
  | extend {source : S} {word : Word} {letter : Scalar} :
    RestrictedPath machine letters source word → letter ∈ letters source →
    RestrictedPath machine letters (machine.step source letter) (word ++ [letter])

def FirstDepth {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (node : S) (depth : Nat) : Prop :=
  (∃ word, RestrictedPath machine letters node word ∧ word.length = depth) ∧
  ∀ word, RestrictedPath machine letters node word → depth ≤ word.length

def AlreadyDiscovered {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (node : S) (depth : Nat) : Prop :=
  ∃ word, RestrictedPath machine letters node word ∧ word.length ≤ depth

theorem shortest_prefix {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    {source : S} {word : Word} {letter : Scalar} {depth : Nat}
    (path : RestrictedPath machine letters source word) (allowed : letter ∈ letters source)
    (edge : FirstDepth machine letters (machine.step source letter) (depth+1))
    (length : word.length = depth) :
    FirstDepth machine letters source depth := by
  refine ⟨⟨word,path,length⟩,?_⟩
  intro other arrival
  have lower := edge.2 (other ++ [letter]) (.extend arrival allowed)
  simp only [List.length_append,List.length_singleton] at lower
  omega

def nextCandidates {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (layer : List S) : List (S × Scalar × S) :=
  layer.flatMap fun source => (letters source).map fun letter => (source,letter,machine.step source letter)

def nextLayer {S : Type} [DecidableEq S] (machine : Machine Scalar S) (letters : S → List Scalar)
    (layer seen : List S) : List S :=
  ((nextCandidates machine letters layer).map fun edge => edge.2.2).filter
    fun target => decide (target ∉ seen)

theorem next_layer_first_depth {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (depth : Nat) (layer seen : List S)
    (current : ∀ node, node ∈ layer ↔ FirstDepth machine letters node depth)
    (seenExact : ∀ node, node ∈ seen ↔ AlreadyDiscovered machine letters node depth)
    (node : S) :
    node ∈ nextLayer machine letters layer seen ↔ FirstDepth machine letters node (depth+1) := by
  constructor
  · intro next
    have mem : node ∈ (nextCandidates machine letters layer).map (·.2.2) ∧ node ∉ seen := by
      simpa [nextLayer] using next
    obtain ⟨⟨source,letter,target⟩,selected,rfl⟩ := List.mem_map.mp mem.1
    obtain ⟨prior,priorIn,emitted⟩ := List.mem_flatMap.mp selected
    obtain ⟨scalar,scalarIn,exactEdge⟩ := List.mem_map.mp emitted
    simp only [Prod.mk.injEq] at exactEdge
    obtain ⟨rfl,rfl,rfl⟩ := exactEdge
    obtain ⟨word,path,lower⟩ := ((current prior).mp priorIn).1
    refine ⟨⟨word ++ [scalar],.extend path scalarIn,by simp [lower]⟩,?_⟩
    intro other successful
    by_contra later
    exact mem.2 ((seenExact _).mpr ⟨other,successful,by omega⟩)
  · intro first
    obtain ⟨word,path,num⟩ := first.1
    have unseen : node ∉ seen := by
      intro discovered
      obtain ⟨earlier,path,within⟩ := (seenExact node).mp discovered
      have impossible := first.2 earlier path
      omega
    cases path with
    | root => simp at num
    | @extend source word label earlierPath allowed =>
      have len : word.length = depth := by
        simp only [List.length_append,List.length_singleton] at num
        omega
      have predecessor := shortest_prefix machine letters earlierPath allowed first len
      have known := (current source).mpr predecessor
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨(source,label,machine.step source label),
        List.mem_flatMap.mpr ⟨source,known,List.mem_map.mpr ⟨label,allowed,rfl⟩⟩,rfl⟩,
        decide_eq_true (by simpa using unseen)⟩

theorem every_last_predecessor_is_on_previous_layer
    {S : Type} [DecidableEq S] (machine : Machine Scalar S) (letters : S → List Scalar)
    (depth : Nat) (layer : List S)
    (current : ∀ node, node ∈ layer ↔ FirstDepth machine letters node depth)
    {source : S} {word : Word} {label : Scalar}
    (earlierPath : RestrictedPath machine letters source word)
    (edge : label ∈ letters source) (length : word.length = depth)
    (new : FirstDepth machine letters (machine.step source label) (depth+1)) :
    (source,label,machine.step source label) ∈ nextCandidates machine letters layer := by
  exact List.mem_flatMap.mpr ⟨source,
    (current source).mpr (shortest_prefix machine letters earlierPath edge new length),
    List.mem_map.mpr ⟨label,edge,rfl⟩⟩


theorem uses_append {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (start : S) (front back : Word) :
    UsesColumns machine letters start (front ++ back) ↔
      UsesColumns machine letters start front ∧
      UsesColumns machine letters (machine.runFrom start front) back := by
  induction front generalizing start with
  | nil => simp [UsesColumns]
  | cons c front ih =>
    simp only [List.cons_append,UsesColumns,Machine.runFrom_cons,ih,and_assoc]

theorem restricted_exact {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (word : Word) (node : S) :
    RestrictedPath machine letters node word ↔
      node = machine.run word ∧ UsesColumns machine letters machine.start word := by
  constructor
  · intro selected
    induction selected with
    | root => exact ⟨rfl,trivial⟩
    | @extend parent word letter path edge ih =>
      refine ⟨?_,(uses_append machine letters _ _ _).mpr ⟨ih.2,?_⟩⟩
      · rw [ih.1]
        simp [Machine.run,Machine.runFrom_append]
      · exact ⟨by rw [← show parent = machine.runFrom machine.start word from ih.1]; exact edge,trivial⟩
  · induction word using List.reverseRecOn generalizing node with
    | nil =>
      rintro ⟨rfl,_⟩
      exact .root
    | append_singleton word letter ih =>
      rintro ⟨rfl,uses⟩
      have edges := (uses_append machine letters machine.start word [letter]).mp uses
      simpa [Machine.run,Machine.runFrom_append] using
        RestrictedPath.extend (ih (machine.run word) ⟨rfl,edges.1⟩) edges.2.1

theorem first_depth_exists {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    {word : Word} {node : S} (path : RestrictedPath machine letters node word) :
    ∃ n ≤ word.length, FirstDepth machine letters node n := by
  classical
  let reachable (n : Nat) := ∃ w, RestrictedPath machine letters node w ∧ w.length = n
  have somePath : ∃ n, reachable n := ⟨word.length,word,path,rfl⟩
  refine ⟨Nat.find somePath,Nat.find_min' somePath ⟨word,path,rfl⟩,
    Nat.find_spec somePath,?_⟩
  exact fun other found => Nat.find_min' somePath ⟨other,found,rfl⟩

/-- An indexed breadth-first cut records the first-depth keys, incoming
    transitions and full inspection of the current depth. -/
structure IndexedCut {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (key : Nat → S) (incoming : Incoming) (depths : Nat → Option Nat)
    (depth : Nat) (targets : List Nat) : Prop where
  graph : Layered incoming depths
  keyRoot : key 0 = machine.start
  firstKey : ∀ id d, depths id = some d → FirstDepth machine letters (key id) d
  coveredKey : ∀ s d, d ≤ depth → FirstDepth machine letters s d →
    ∃ id, depths id = some d ∧ key id = s
  soundEdge : ∀ id parent letter, (parent,letter) ∈ incoming id →
    letter ∈ letters (key parent) ∧ machine.step (key parent) letter = key id
  allEdges : ∀ id parent d letter, d < depth → depths parent = some d →
    depths id = some (d+1) → letter ∈ letters (key parent) →
    machine.step (key parent) letter = key id → (parent,letter) ∈ incoming id
  beforeRejects : ∀ id d, d < depth → depths id = some d → machine.accept (key id) = false
  targetsExact : ∀ id, id ∈ targets ↔ depths id = some depth ∧ machine.accept (key id) = true
  targetsExist : targets ≠ []

theorem indexed_reverse_path {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    {key incoming depths depth targets} (cut : IndexedCut machine letters key incoming depths depth targets)
    {id word} (path : OriginalPath incoming id word) :
    RestrictedPath machine letters (key id) word.reverse := by
  induction path with
  | root => rw [cut.keyRoot]; exact .root
  | @prepend parent id letter word edge path ih =>
    obtain ⟨allowed,next⟩ := cut.soundEdge id parent letter edge
    rw [List.reverse_cons,← next]
    exact .extend ih allowed

theorem indexed_shortest_path {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    {key incoming depths depth targets} (cut : IndexedCut machine letters key incoming depths depth targets)
    {node word} (path : RestrictedPath machine letters node word)
    (shortest : FirstDepth machine letters node word.length) (within : word.length ≤ depth)
    (id : Nat) (label : depths id = some word.length) (names : key id = node) :
    OriginalPath incoming id word.reverse := by
  induction path generalizing id with
  | root =>
    have isRoot := cut.graph.zero id label
    subst id
    exact .root
  | @extend parent word letter path allowed ih =>
    have shortest' : FirstDepth machine letters (machine.step parent letter)
        (word.length + 1) := by simpa using shortest
    have shorter := shortest_prefix machine letters path ‹letter ∈ letters parent› shortest' rfl
    have room : word.length < depth := by
      simp only [List.length_append,List.length_singleton] at within
      omega
    obtain ⟨prev,prevDepth,prevKey⟩ := cut.coveredKey parent word.length (Nat.le_of_lt room) shorter
    have connection : (prev,letter) ∈ incoming id := by
      apply cut.allEdges id prev word.length letter room prevDepth (by simpa using label)
      · simpa [prevKey] using ‹letter ∈ letters parent›
      · rw [prevKey,names]
    rw [List.reverse_append]
    exact .prepend connection (ih shorter (Nat.le_of_lt room) prev prevDepth prevKey)

theorem completed_cut {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    {key incoming depths depth targets} (cut : IndexedCut machine letters key incoming depths depth targets) :
    CompletedLayer machine letters incoming depths depth targets := by
  have noShorter (word : Word) (uses : UsesColumns machine letters machine.start word)
      (accepted : machine.accept (machine.run word) = true) :
      ∀ n, FirstDepth machine letters (machine.run word) n → depth ≤ n := by
    intro n first
    by_contra! early
    obtain ⟨id,label,eq⟩ := cut.coveredKey _ n (Nat.le_of_lt early) first
    have rejected := cut.beforeRejects id n early label
    rw [eq,accepted] at rejected
    cases rejected
  refine ⟨cut.graph,cut.targetsExist,fun id listed => ((cut.targetsExact id).mp listed).1,?_,?_,?_⟩
  · intro word found
    obtain ⟨id,listed,path⟩ := found
    have spelled := (restricted_exact machine letters _ _).mp (indexed_reverse_path machine letters cut path)
    exact spelled.1 ▸ ((cut.targetsExact id).mp listed).2
  · intro word uses accepted
    have path := (restricted_exact machine letters word _).mpr ⟨rfl,uses⟩
    obtain ⟨n,lower,first⟩ := first_depth_exists machine letters path
    exact Nat.le_trans (noShorter word uses accepted n first) lower
  · intro word uses accepted length
    have path := (restricted_exact machine letters word _).mpr ⟨rfl,uses⟩
    obtain ⟨n,lower,first⟩ := first_depth_exists machine letters path
    have same : n = word.length := by have := noShorter word uses accepted n first; omega
    subst n
    obtain ⟨id,label,eq⟩ := cut.coveredKey _ word.length (Nat.le_of_eq length) first
    refine ⟨id,(cut.targetsExact id).mpr ⟨by simpa [length] using label,eq.symm ▸ accepted⟩,?_⟩
    exact indexed_shortest_path machine letters cut path first (Nat.le_of_eq length) id label eq


/-- The mathematical FIFO frontiers after completing all earlier depths. The
second projection includes the current frontier as well as earlier keys. -/
def frontiers {S : Type} [DecidableEq S] (machine : Machine Scalar S) (letters : S → List Scalar) :
    Nat → List S × List S
  | 0 => ([machine.start],[machine.start])
  | d + 1 =>
    let (current,seen) := frontiers machine letters d
    let next := nextLayer machine letters current seen
    (next,seen ++ next)

theorem frontiers_exact {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (depth : Nat) :
    (∀ node, node ∈ (frontiers machine letters depth).1 ↔ FirstDepth machine letters node depth) ∧
    (∀ node, node ∈ (frontiers machine letters depth).2 ↔ AlreadyDiscovered machine letters node depth) := by
  induction depth with
  | zero =>
    have root (node : S) : AlreadyDiscovered machine letters node 0 ↔ node = machine.start := by
      constructor
      · rintro ⟨word,path,bound⟩
        cases path with
        | root => rfl
        | extend path allowed => simp at bound
      · rintro rfl
        exact ⟨[],.root,Nat.le_refl _⟩
    constructor
    · intro node
      simp only [frontiers,List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨⟨[],.root,rfl⟩,fun _ _ => Nat.zero_le _⟩
      · rintro ⟨⟨word,path,length⟩,_⟩
        exact (root node).mp ⟨word,path,Nat.le_of_eq length⟩
    · intro node
      simpa [frontiers] using (root node).symm
  | succ depth ih =>
    have next := next_layer_first_depth machine letters depth (frontiers machine letters depth).1
      (frontiers machine letters depth).2 ih.1 ih.2
    refine ⟨next,?_⟩
    intro node
    change node ∈ (frontiers machine letters depth).2 ++
      nextLayer machine letters (frontiers machine letters depth).1 (frontiers machine letters depth).2 ↔ _
    rw [List.mem_append,ih.2,next]
    constructor
    · rintro (⟨word,path,within⟩ | ⟨⟨word,path,within⟩,_⟩)
      · exact ⟨word,path,by omega⟩
      · exact ⟨word,path,Nat.le_of_eq within⟩
    · rintro ⟨word,path,bound⟩
      obtain ⟨n,lower,first⟩ := first_depth_exists machine letters path
      by_cases prior : n ≤ depth
      · obtain ⟨w,arrived,length⟩ := first.1
        exact Or.inl ⟨w,arrived,by omega⟩
      · have exactDepth : n = depth+1 := by omega
        exact Or.inr (exactDepth ▸ first)

open RustNfaArena (Nfa State Transition Resources interpret)
open RustSearchMachine (Side ProductQuery eNfa)
open RustSearchFound (RelationTag witnessLanguage)

def reverseState (nfa : Nfa) (target : Nat) : State where
  epsilon := (List.finRange nfa.states.length).filterMap fun source =>
    if target ∈ nfa.states[source.val].epsilon then some source.val else none
  transitions := (List.finRange nfa.states.length).flatMap fun source =>
    (nfa.states[source.val].transitions.filter (fun edge => edge.target == target)).map
      fun edge => ⟨edge.label,source.val⟩

def reversedNfa (nfa : Nfa) : Nfa :=
  ⟨(List.range nfa.states.length).map (reverseState nfa),nfa.accept,nfa.start⟩

@[simp] theorem reversed_length (nfa : Nfa) :
    (reversedNfa nfa).states.length = nfa.states.length := by simp [reversedNfa]

theorem reversed_row (nfa : Nfa) (source : Fin (reversedNfa nfa).states.length) :
    (reversedNfa nfa).states[source.val] = reverseState nfa source.val := by
  simp [reversedNfa]

theorem stored_reverse_edge (nfa : Nfa) (p q : Fin (reversedNfa nfa).states.length)
    (label : Option Scalar) :
    RustNfaArena.StoredEdge (reversedNfa nfa) p label q ↔
      RustNfaArena.StoredEdge nfa (Fin.cast (reversed_length nfa) q) label
        (Fin.cast (reversed_length nfa) p) := by
  cases label with
  | none =>
    simp only [RustNfaArena.StoredEdge,reversed_row,reverseState,List.mem_filterMap]
    constructor
    · rintro ⟨source,_,selected⟩
      by_cases present : p.val ∈ nfa.states[source.val].epsilon
      · simp [present] at selected
        have same : source = Fin.cast (reversed_length nfa) q := Fin.ext selected
        simpa [same] using present
      · simp [present] at selected
    · intro listed
      have known : p.val ∈ nfa.states[(Fin.cast (reversed_length nfa) q).val].epsilon := listed
      exact ⟨Fin.cast (reversed_length nfa) q,by simp,ite_eq_left known⟩
  | some char =>
    simp only [RustNfaArena.StoredEdge,reversed_row,reverseState,List.mem_flatMap,List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨edge,⟨source,_,original,⟨listed,target⟩,rfl⟩,same,range⟩
      have asId : source = Fin.cast (reversed_length nfa) q := Fin.ext same
      exact ⟨original,by simpa [asId] using listed,by simpa using target,range⟩
    · rintro ⟨original,listed,target,range⟩
      exact ⟨⟨original.label,q.val⟩,⟨Fin.cast (reversed_length nfa) q,by simp,
        original,⟨listed,by simpa using target⟩,rfl⟩,rfl,range⟩

theorem reverse_epsilon_path {S : Type} (edge : S → Option Scalar → S → Prop)
    {p q word} (path : EPath edge p word q) :
    EPath (fun start label finish => edge finish label start) q word.reverse p := by
  induction path with
  | refl q => exact .refl q
  | step letter next tail ih =>
    have same : letter.toList.reverse = letter.toList := by cases letter <;> rfl
    rw [List.reverse_append,same]
    exact EPath.append ih (EPath.single letter next)

theorem nfa_reversal_exact (nfa : Nfa) (original : Side nfa) (reversed : Side (reversedNfa nfa))
    (word : Word) : word ∈ (eNfa (reversedNfa nfa) reversed).accepts ↔
      word.reverse ∈ (eNfa nfa original).accepts := by
  rw [RustSearchMachine.eNfa, RustSearchMachine.eNfa,← FinENFA.accepts_iff_mathlib,
    ← FinENFA.accepts_iff_mathlib]
  constructor
  · rintro ⟨p,pStart,q,qAccept,path⟩
    have pName : p.val = nfa.accept := by
      have exactStart := Finset.mem_singleton.mp pStart
      exact congrArg Fin.val exactStart
    have qName : q.val = nfa.start := of_decide_eq_true qAccept
    have backed := reverse_epsilon_path _ path
    refine ⟨Fin.cast (reversed_length nfa) q,?_,Fin.cast (reversed_length nfa) p,?_,?_⟩
    · apply Finset.mem_singleton.mpr
      exact Fin.ext qName
    · simpa [interpret] using pName
    · apply EPath.map (Fin.cast (reversed_length nfa)) _ backed
      intro source label target edge
      exact (RustNfaArena.interpret_edge_iff original.wellFormed _ _ _).mpr
        ((stored_reverse_edge nfa target source _).mp
          ((RustNfaArena.interpret_edge_iff reversed.wellFormed _ _ _).mp edge))
  · rintro ⟨p,pStart,q,qAccept,path⟩
    have pName : p.val = nfa.start := congrArg Fin.val (Finset.mem_singleton.mp pStart)
    have qName : q.val = nfa.accept := by simpa [interpret] using qAccept
    have backed := reverse_epsilon_path _ path
    let uncast := Fin.cast (reversed_length nfa).symm
    refine ⟨uncast q,?_,uncast p,?_,?_⟩
    · apply Finset.mem_singleton.mpr
      exact Fin.ext qName
    · exact decide_eq_true pName
    · have lifted : (interpret (reversedNfa nfa) reversed.wellFormed).Path
          (uncast q) word.reverse.reverse (uncast p) := by
        apply EPath.map uncast _ backed
        intro source label target edge
        apply (RustNfaArena.interpret_edge_iff reversed.wellFormed _ _ _).mpr
        apply (stored_reverse_edge nfa (uncast source) (uncast target) _).mpr
        simpa [uncast] using (RustNfaArena.interpret_edge_iff original.wellFormed _ _ _).mp edge
      simpa using lifted

theorem reverse_product_witness_exact (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right) (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (word : Word) :
    word.reverse ∈ witnessLanguage (.product kind (reversedNfa left) (reversedNfa right)) (ar,br) ↔
    word ∈ witnessLanguage (.product kind left right) (a,b) := by
  rw [RustSearchFound.product_witness_language,RustSearchFound.product_witness_language]
  have first := nfa_reversal_exact left a ar word.reverse
  have second := nfa_reversal_exact right b br word.reverse
  rw [List.reverse_reverse] at first second
  cases kind <;> simp [first,second]


open RustSearchMachine (Query Profile Key Valid meaning dead start step queryBad semanticBad)

abbrev AdmittedKey (query : Query) := {key : Key query // Valid query key}

def selectedKey {query : Query} (operation : Option (Key query))
    (success : ∃ key, operation = some key ∧ Valid query key) : AdmittedKey query :=
  match operation with
  | none => False.elim (by obtain ⟨key,ran,_⟩ := success; cases ran)
  | some key => ⟨key,by
      obtain ⟨selected,ran,valid⟩ := success
      have equal := Option.some.inj ran
      exact equal.symm ▸ valid⟩

theorem selected_key_value {query : Query} (operation : Option (Key query))
    (success : ∃ key, operation = some key ∧ Valid query key) :
    operation = some (selectedKey operation success).val := by
  cases operation with
  | none => obtain ⟨key,observed,_⟩ := success; cases observed
  | some key => rfl

def reverseMachine (query : Query) (profile : Profile query) : Machine Scalar (AdmittedKey query) where
  start := selectedKey (start query profile) (by
    obtain ⟨key,ran,safe,_⟩ := RustSearchMachine.start_correct query profile
    exact ⟨key,ran,safe⟩)
  step := fun key scalar => selectedKey (step query profile key.val scalar) (by
    obtain ⟨next,ran,safe,_⟩ := RustSearchMachine.key_step_correct query profile key.val key.property scalar
    exact ⟨next,ran,safe⟩)
  accept := fun key => (queryBad query key.val).getD false

def reverseColumns {query : Query} (key : AdmittedKey query) : List Scalar :=
  ((RustSearchExpand.outgoing query key.val).map RustSearchExpand.representatives).getD []

def sinkingKey (query : Query) : AdmittedKey query := ⟨dead query,by
  have empty (n : Nat) : RustNfaSubset.Canonical n [] := ⟨by simp,by simp⟩
  cases query with
  | single _ => exact empty _
  | product _ _ _ => exact ⟨empty _,empty _⟩⟩

theorem reverse_start_exact (query : Query) (profile : Profile query) :
    start query profile = some (reverseMachine query profile).start.val :=
  selected_key_value _ _

theorem reverse_step_exact (query : Query) (profile : Profile query)
    (key : AdmittedKey query) (letter : Scalar) :
    step query profile key.val letter = some ((reverseMachine query profile).step key letter).val :=
  selected_key_value _ _

theorem reverse_columns_cover (query : Query) (profile : Profile query) :
    Covers (reverseMachine query profile) (sinkingKey query) (reverseColumns (query := query)) := by
  intro key letter
  obtain ⟨labels,collected⟩ := RustSearchExpand.outgoing_total query key.val key.property
  rcases RustSearchCoverage.representative_covers profile key.val key.property labels collected letter with
    ⟨rep,listed,lower,same⟩ | missing
  · refine Or.inl ⟨rep,by simpa [reverseColumns,collected] using listed,lower,?_⟩
    exact Subtype.ext (Option.some.inj ((reverse_step_exact query profile key rep).symm.trans
      (same.trans (reverse_step_exact query profile key letter))))
  · exact Or.inr (Subtype.ext (Option.some.inj
      ((reverse_step_exact query profile key letter).symm.trans missing)))

theorem reverse_sink (query : Query) (profile : Profile query) :
    (reverseMachine query profile).accept (sinkingKey query) = false ∧
    ∀ c, (reverseMachine query profile).step (sinkingKey query) c = sinkingKey query := by
  have deadEnd := RustSearchMachine.dead_rejecting_absorbing query profile
  refine ⟨by simp [reverseMachine,sinkingKey,deadEnd.1],?_⟩
  intro c
  apply Subtype.ext
  exact Option.some.inj
    ((reverse_step_exact query profile (sinkingKey query) c).symm.trans (deadEnd.2 c))

theorem reverse_word_exact (query : Query) (profile : Profile query) (word : Word) :
    (reverseMachine query profile).accept ((reverseMachine query profile).run word) = true ↔
      word ∈ witnessLanguage query profile := by
  have advance (before : AdmittedKey query) (suffix : Word) :
      RustSearchWitness.advance profile before.val suffix =
        some ((reverseMachine query profile).runFrom before suffix).val := by
    induction suffix generalizing before with
    | nil => rfl
    | cons head tail ih =>
      simp [RustSearchWitness.advance,reverse_step_exact,Machine.runFrom_cons,ih]
  have actual : RustSearchWitness.execute query profile word =
      some ((reverseMachine query profile).run word).val := by
    simp [RustSearchWitness.execute,reverse_start_exact,Machine.run,advance]
  obtain ⟨key,observed,safe,semantic⟩ := RustSearchFound.execute_semantic query profile word
  have same := Option.some.inj (observed.symm.trans actual)
  change (queryBad query ((reverseMachine query profile).run word).val).getD false = true ↔ _
  rw [RustSearchMachine.queryBad_correct query profile _ ((reverseMachine query profile).run word).property]
  simp only [Option.getD_some,← same,semantic,witnessLanguage,Set.mem_ofPred_eq]


/-- Rows processed at the first accepting depth, with the clock sample taken
before inspecting each target. The optional boundary sample is the pop at the
start of the next depth, if that pop exists. -/
def collectTargets (deadline : Nat) (accepts : Nat → Bool) :
    List (Nat × Nat) → Option Nat → Option (List Nat)
  | [], boundary => if boundary.any (fun time => decide (deadline ≤ time)) then none else some []
  | (id,time)::rest, boundary =>
    if deadline ≤ time then none
    else (collectTargets deadline accepts rest boundary).map
      (fun targets => if accepts id then id :: targets else targets)

theorem targets_observed (deadline : Nat) (accepts : Nat → Bool)
    (rows : List (Nat × Nat)) (boundary : Option Nat) {targets : List Nat}
    (reported : collectTargets deadline accepts rows boundary = some targets) :
    (∀ id time, (id,time) ∈ rows → time < deadline) ∧
    (∀ time, boundary = some time → time < deadline) ∧
    (∀ id, id ∈ targets ↔ id ∈ rows.map Prod.fst ∧ accepts id = true) := by
  induction rows generalizing targets with
  | nil =>
    cases boundary with
    | none =>
      obtain rfl : [] = targets := by simpa [collectTargets] using reported
      simp
    | some time =>
      have before : time < deadline := by
        by_contra! after
        simp [collectTargets,after] at reported
      obtain rfl : [] = targets := by
        simpa [collectTargets,Nat.not_le_of_gt before] using reported
      simp [before]
  | cons entry rest ih =>
    obtain ⟨id,time⟩ := entry
    by_cases after : deadline ≤ time
    · simp [collectTargets,after] at reported
    · obtain ⟨tail,seen,produced⟩ := Option.map_eq_some_iff.mp
        (by simpa only [collectTargets,after,ite_false] using reported)
      obtain ⟨clocks,finished,selected⟩ := ih seen
      subst targets
      refine ⟨?_,finished,?_⟩
      · intro node now listed
        rcases List.mem_cons.mp listed with same | remaining
        · exact (Prod.mk.inj same).2 ▸ Nat.lt_of_not_ge after
        · exact clocks node now remaining
      · intro node
        cases hit : accepts id with
        | false =>
          simp only [Bool.false_eq_true,ite_false,selected,List.map_cons,List.mem_cons,
            or_and_right]
          exact ⟨Or.inr,fun h => h.elim (fun impossible => by simp_all) (fun kept => kept)⟩
        | true =>
          simp only [ite_true,List.mem_cons,selected,List.map_cons,or_and_right]
          exact or_congr_left ⟨fun eq => ⟨eq,eq.symm ▸ hit⟩,And.left⟩

inductive ReverseResult where
  | timeout
  | stateLimit
  | inconclusive
  | found (word : Word) (tag : RelationTag)

def finishOriginal (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (incoming : Incoming) (depth deadline : Nat) (accepts : Nat → Bool)
    (rows : List (Nat × Nat)) (boundary : Option Nat) (stateLimited : Bool) : ReverseResult :=
  if stateLimited then .stateLimit
  else
    match collectTargets deadline accepts rows boundary with
    | none => .timeout
    | some [] => .inconclusive
    | some (target :: targets) =>
      match reconstruct incoming depth (target :: targets) with
      | none => .inconclusive
      | some word =>
        match RustNfaBackend.replayTag (.product kind left right) (a,b) word with
        | none => .inconclusive
        | some tag => .found word tag

theorem incomplete_layer_never_found (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right) (incoming : Incoming) (depth deadline : Nat)
    (accepts : Nat → Bool) (rows : List (Nat × Nat)) (boundary : Option Nat) (limited : Bool)
    (stopped : limited = true ∨ collectTargets deadline accepts rows boundary = none) :
    finishOriginal kind left right a b incoming depth deadline accepts rows boundary limited =
      if limited then .stateLimit else .timeout := by
  rcases stopped with rfl | interrupted
  · rfl
  · cases limited <;> simp [finishOriginal,interrupted]

theorem original_shortlex_contract (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (key : Nat → AdmittedKey (.product kind (reversedNfa left) (reversedNfa right)))
    (incoming : Incoming) (depths : Nat → Option Nat) (depth deadline : Nat)
    (rows : List (Nat × Nat)) (boundary : Option Nat) (targets : List Nat)
    (found : collectTargets deadline
      (fun id => (reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)).accept (key id))
      rows boundary = some targets)
    (cut : IndexedCut (reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br))
      reverseColumns key incoming depths depth targets) :
    ∃ word tag, finishOriginal kind left right a b incoming depth deadline
        (fun id => (reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)).accept (key id))
        rows boundary false = .found word tag ∧
      IsMinimum (witnessLanguage (.product kind left right) (a,b)) word ∧
      RustNfaBackend.replayTag (.product kind left right) (a,b) word = some tag := by
  let query := Query.product kind (reversedNfa left) (reversedNfa right)
  let machine := reverseMachine query (ar,br)
  have reversed (word : Word) : machine.accept (machine.run word.reverse) = true ↔
      word ∈ witnessLanguage (.product kind left right) (a,b) :=
    (reverse_word_exact query (ar,br) word.reverse).trans (reverse_product_witness_exact kind left right a b ar br word)
  obtain ⟨word,reconstructed,minimum⟩ := original_shortlex_from_layer machine (sinkingKey query)
    reverseColumns (reverse_columns_cover query (ar,br)) (reverse_sink query (ar,br)).2
    (reverse_sink query (ar,br)).1 (witnessLanguage (.product kind left right) (a,b))
    reversed incoming depths depth targets (completed_cut _ _ cut)
  have classified := RustNfaBackend.tag_replay_exact (.product kind left right) (a,b) word
  have hit := RustSearchFound.tag_exact (.product kind left right) (a,b)
    (RustSearchFound.queryEvaluation (.product kind left right) (a,b) word)
  rw [← classified] at hit
  cases observed : RustNfaBackend.replayTag (.product kind left right) (a,b) word with
  | none =>
    have yes := minimum.1
    change semanticBad (.product kind left right) (a,b)
      (RustSearchFound.queryEvaluation (.product kind left right) (a,b) word) = true at yes
    simp [observed,yes] at hit
  | some tag =>
    refine ⟨word,tag,?_,minimum,observed⟩
    have nonempty := cut.targetsExist
    cases targets with
    | nil => exact (nonempty rfl).elim
    | cons target tail => simp [finishOriginal,found,reconstructed,observed]


/-- A materialized shortest-path DAG. Each non-root row uses the depth of
first discovery and retains all incoming edges from the previous frontier. -/
def depthRows {S : Type} [DecidableEq S] (machine : Machine Scalar S) (letters : S → List Scalar)
    (through : Nat) : List (Nat × S) :=
  (0,machine.start) :: (List.range through).flatMap (fun d =>
    ((frontiers machine letters (d+1)).1.eraseDups).map (fun key => (d+1,key)))

def depthAt {S : Type} (table : List (Nat × S)) (id : Nat) : Option Nat :=
  table[id]?.map Prod.fst

def keyAt {S : Type} (start : S) (table : List (Nat × S)) (id : Nat) : S :=
  (table[id]?.map Prod.snd).getD start

def incomingAt {S : Type} [DecidableEq S] (machine : Machine Scalar S) (letters : S → List Scalar)
    (table : List (Nat × S)) (id : Nat) : List Edge :=
  (List.range table.length).flatMap fun parent =>
    match depthAt table parent, depthAt table id with
    | some old, some now =>
      if old+1 = now then
        ((letters (keyAt machine.start table parent)).filter
          (fun c => decide (machine.step (keyAt machine.start table parent) c = keyAt machine.start table id))).map
            (fun c => (parent,c))
      else []
    | _, _ => []

theorem depth_rows_member {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (through d : Nat) (key : S) :
    (d,key) ∈ depthRows machine letters through ↔ d ≤ through ∧ FirstDepth machine letters key d := by
  cases d with
  | zero =>
    have atRoot := (frontiers_exact machine letters 0).1 key
    simpa [depthRows,frontiers] using atRoot
  | succ d =>
    have current := (frontiers_exact machine letters (d+1)).1 key
    simp only [depthRows,List.mem_cons,Prod.mk.injEq,Nat.succ_ne_zero,false_and,false_or,List.mem_flatMap,
      List.mem_range,List.mem_map,List.mem_eraseDups]
    constructor
    · rintro ⟨before,within,target,listed,eq,keyEq⟩
      have eqDepth : d = before := by omega
      subst before target
      exact ⟨by omega,current.mp listed⟩
    · exact fun ⟨within,first⟩ => ⟨d,by omega,key,current.mpr first,rfl,rfl⟩

theorem depth_key_at {S : Type} (start : S) (table : List (Nat × S)) (id d : Nat) :
    depthAt table id = some d ↔ table[id]? = some (d,keyAt start table id) := by
  cases observed : table[id]? with
  | none => simp [depthAt,keyAt,observed]
  | some pair =>
    obtain ⟨number,key⟩ := pair
    simp [depthAt,keyAt,observed]

theorem incoming_at_exact {S : Type} [DecidableEq S] (machine : Machine Scalar S) (letters : S → List Scalar)
    (table : List (Nat × S)) (id parent : Nat) (letter : Scalar) :
    (parent,letter) ∈ incomingAt machine letters table id ↔
      (∃ d, depthAt table parent = some d ∧ depthAt table id = some (d+1)) ∧
      letter ∈ letters (keyAt machine.start table parent) ∧
      machine.step (keyAt machine.start table parent) letter = keyAt machine.start table id := by
  have byParent :
      (parent,letter) ∈ incomingAt machine letters table id ↔
        parent < table.length ∧
        (parent,letter) ∈
          (match depthAt table parent, depthAt table id with
          | some old, some now =>
            if old+1 = now then
              ((letters (keyAt machine.start table parent)).filter
                (fun c => decide (machine.step (keyAt machine.start table parent) c = keyAt machine.start table id))).map
                  (fun c => (parent,c))
            else []
          | _, _ => []) := by
    unfold incomingAt
    constructor
    · intro listed
      obtain ⟨row,inside,stored⟩ := List.mem_flatMap.mp listed
      have same : row = parent := by
        split at stored <;> simp_all
      subst row
      exact ⟨List.mem_range.mp inside,stored⟩
    · intro accepted
      exact List.mem_flatMap.mpr ⟨parent,List.mem_range.mpr accepted.1,accepted.2⟩
  rw [byParent]
  cases before : depthAt table parent with
  | none => simp
  | some d =>
    have parentExists := (List.getElem?_eq_some_iff.mp ((depth_key_at machine.start table parent d).mp before)).1
    cases current : depthAt table id with
    | none => simp
    | some n =>
      by_cases equal : d+1 = n
      · subst n
        simp [parentExists]
      · simp [equal,Ne.symm equal]

theorem indexed_layer_from_depths {S : Type} [DecidableEq S]
    (machine : Machine Scalar S) (letters : S → List Scalar) (through : Nat)
    (clocked : List (Nat × Nat)) (deadline : Nat) (boundary : Option Nat) (targets : List Nat)
    (atDepth : ∀ id, id ∈ clocked.map Prod.fst ↔ depthAt (depthRows machine letters through) id = some through)
    (early : ∀ id d, d < through → depthAt (depthRows machine letters through) id = some d →
      machine.accept (keyAt machine.start (depthRows machine letters through) id) = false)
    (observed : collectTargets deadline
      (fun id => machine.accept (keyAt machine.start (depthRows machine letters through) id))
      clocked boundary = some targets)
    (nonempty : targets ≠ []) :
    IndexedCut machine letters (keyAt machine.start (depthRows machine letters through))
      (incomingAt machine letters (depthRows machine letters through))
      (depthAt (depthRows machine letters through)) through targets := by
  let table := depthRows machine letters through
  let keys := keyAt machine.start table
  let depths := depthAt table
  let incoming := incomingAt machine letters table
  have exactKey (id d) (named : depths id = some d) : FirstDepth machine letters (keys id) d :=
    ((depth_rows_member machine letters through d (keys id)).mp
      (List.mem_of_getElem? ((depth_key_at machine.start table id d).mp named))).2
  have covered (s d) (within : d ≤ through) (first : FirstDepth machine letters s d) :
      ∃ id, depths id = some d ∧ keys id = s := by
    obtain ⟨id,inside⟩ := List.getElem?_of_mem ((depth_rows_member machine letters through d s).mpr ⟨within,first⟩)
    change table[id]? = some (d,s) at inside
    exact ⟨id,by simp [depths,depthAt,inside],by simp [keys,keyAt,inside]⟩
  have exactEdge (id parent letter) := incoming_at_exact machine letters table id parent letter
  have recorded := (targets_observed deadline _ clocked boundary observed).2.2
  refine ⟨?_,rfl,exactKey,covered,?_,?_,early,fun id => (recorded id).trans (and_congr_left' (atDepth id)),nonempty⟩
  · refine ⟨rfl,?_,?_,?_,?_⟩
    · intro node atZero
      have hit := (depth_key_at machine.start table node 0).mp atZero
      cases node with
      | zero => rfl
      | succ later =>
        change (depthRows machine letters through)[later+1]? = _ at hit
        simp only [depthRows,List.getElem?_cons_succ] at hit
        have inLater := List.mem_of_getElem? hit
        obtain ⟨d,_,member⟩ := List.mem_flatMap.mp inLater
        obtain ⟨parentKey,_,same⟩ := List.mem_map.mp member
        have impossible := (Prod.mk.inj same).1
        omega
    · intro node current label parent letter stored
      obtain ⟨⟨d,parentAt,nextAt⟩,_,_⟩ := (exactEdge node parent letter).mp stored
      have eq := Option.some.inj (nextAt.symm.trans label)
      have same : d = current := by omega
      exact same ▸ parentAt
    · intro node d numbered
      have first := exactKey node (d+1) numbered
      have within :=
        ((depth_rows_member machine letters through _ _).mp
          (List.mem_of_getElem? ((depth_key_at machine.start table node (d+1)).mp numbered))).1
      generalize labelAt : keys node = reached at first
      obtain ⟨word,path,len⟩ := first.1
      cases path with
      | root => simp at len
      | @extend parent word letter path listed =>
        have shorter : word.length = d := by simpa using len
        obtain ⟨prev,pDepth,pKey⟩ := covered parent d (by omega)
          (shortest_prefix machine letters path listed first shorter)
        exact ⟨(prev,letter),(exactEdge _ _ _).mpr ⟨⟨d,pDepth,numbered⟩,by change letter ∈ letters (keys prev); rw [pKey]; exact listed,by change machine.step (keys prev) letter = keys node; rw [pKey,labelAt]⟩⟩
    · by_contra! nonempty
      obtain ⟨⟨parent,letter⟩,listed⟩ := member_of_nonempty nonempty
      obtain ⟨⟨d,_,impossible⟩,_,_⟩ := (exactEdge 0 parent letter).mp listed
      have same : depthAt table 0 = some 0 := rfl
      rw [same] at impossible
      simp at impossible
  · intro id parent letter saved
    exact ((exactEdge id parent letter).mp saved).2
  · intro id parent d letter _ before after listed next
    exact (exactEdge id parent letter).mpr ⟨⟨d,before,after⟩,listed,next⟩


def inspectLayer {S : Type} (table : List (Nat × S)) (depth : Nat) (observe : Nat → Nat) :
    List (Nat × Nat) :=
  ((List.range table.length).filter (fun id => depthAt table id == some depth)).map
    (fun id => (id,observe id))

theorem inspect_layer_exact {S : Type} (table : List (Nat × S)) (depth : Nat)
    (observe : Nat → Nat) (id : Nat) :
    id ∈ (inspectLayer table depth observe).map Prod.fst ↔ depthAt table id = some depth := by
  have depthBound (named : depthAt table id = some depth) : id < table.length := by
    unfold depthAt at named
    have someRow := Option.map_eq_some_iff.mp named
    obtain ⟨pair,selected,_⟩ := someRow
    exact (List.getElem?_eq_some_iff.mp selected).1
  simp [inspectLayer,List.map_map,Function.comp_def]
  exact depthBound

def beforeRejects {S : Type} (machine : Machine Scalar S) (table : List (Nat × S)) (depth : Nat) : Bool :=
  (List.range table.length).all fun id =>
    match depthAt table id with
    | none => false
    | some d => if d < depth then !machine.accept (keyAt machine.start table id) else true

theorem checked_before_rejects {S : Type} (machine : Machine Scalar S)
    (table : List (Nat × S)) (depth : Nat) (rejected : beforeRejects machine table depth = true)
    (id d : Nat) (early : d < depth) (named : depthAt table id = some d) :
    machine.accept (keyAt machine.start table id) = false := by
  have bound : id < table.length :=
    (List.getElem?_eq_some_iff.mp ((depth_key_at machine.start table id d).mp named)).1
  have current := List.all_eq_true.mp rejected id (List.mem_range.mpr bound)
  simpa [named,early] using current

def replayMaterializedLayer (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (depth deadline : Nat) (observe : Nat → Nat) (boundary : Option Nat) (limited : Bool) : ReverseResult :=
  let machine := reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)
  let table := depthRows machine reverseColumns depth
  if beforeRejects machine table depth then
    finishOriginal kind left right a b (incomingAt machine reverseColumns table) depth deadline
      (fun id => machine.accept (keyAt machine.start table id))
      (inspectLayer table depth observe) boundary limited
  else .inconclusive

theorem materialized_layer_found_exact (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right) (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (depth deadline : Nat) (observe : Nat → Nat) (boundary : Option Nat) (limited : Bool)
    (word : Word) (tag : RelationTag)
    (reported : replayMaterializedLayer kind left right a b ar br depth deadline observe boundary limited =
      .found word tag) :
    IsMinimum (witnessLanguage (.product kind left right) (a,b)) word ∧
      RustNfaBackend.replayTag (.product kind left right) (a,b) word = some tag := by
  let machine := reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)
  let table := depthRows machine reverseColumns depth
  let accepts := fun id => machine.accept (keyAt machine.start table id)
  let rows := inspectLayer table depth observe
  let incoming := incomingAt machine reverseColumns table
  change (if beforeRejects machine table depth then
    finishOriginal kind left right a b incoming depth deadline accepts rows boundary limited else .inconclusive)
      = .found word tag at reported
  split at reported
  · rename_i rejected
    cases limited with
    | true => simp [finishOriginal] at reported
    | false =>
      cases found : collectTargets deadline accepts rows boundary with
      | none => simp [finishOriginal,found] at reported
      | some targets =>
        have real : targets ≠ [] := by
          intro empty
          simp [finishOriginal,found,empty] at reported
        have cut := indexed_layer_from_depths machine reverseColumns depth rows deadline boundary targets
          (inspect_layer_exact table depth observe) (checked_before_rejects machine table depth rejected)
          found real
        obtain ⟨actual,actualTag,finished,noSmaller,relation⟩ := original_shortlex_contract kind left right a b
          ar br (keyAt machine.start table) incoming (depthAt table) depth deadline rows boundary targets found cut
        have ⟨rfl,rfl⟩ := ReverseResult.found.inj (reported.symm.trans finished)
        exact ⟨noSmaller,relation⟩
  · cases reported


namespace Controls

def a : Scalar := ⟨97,by decide⟩
def b : Scalar := ⟨98,by decide⟩
def z : Scalar := ⟨122,by decide⟩

def reversedExample : Machine Scalar Nat where
  start := 0
  step key letter :=
    match key with
    | 0 => if letter = a then 1 else if letter = z then 2 else 4
    | 1 => if letter = b then 3 else 4
    | 2 => if letter = a then 3 else 4
    | _ => 4
  accept key := key == 3

def columns : Nat → List Scalar
  | 0 => [a,z]
  | 1 => [b]
  | 2 => [a]
  | _ => []

theorem both_shortest_paths_retained :
    incomingAt reversedExample columns (depthRows reversedExample columns 2) 3 =
      [(1,b),(2,a)] := by decide +kernel

theorem original_order_is_not_first_reverse_order :
    reconstruct (incomingAt reversedExample columns (depthRows reversedExample columns 2)) 2 [3] =
      some [a,z] := by decide +kernel

theorem boundary_clock_refuses_known_target :
    collectTargets 1 (fun id => id == 3) [(3,0)] (some 1) = none := rfl

end Controls

end RegexRel.RustReverseSearch
