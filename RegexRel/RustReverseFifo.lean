module

public import RegexRel.RustReverseSearch

@[expose] public section

namespace RegexRel.RustReverseFifo

open RustReverseSearch (Edge DagNode addEqualDepth retained_equal_depth)

structure QueueState (S : Type) where
  nodes : List (DagNode S)
  pending : List Nat
  hitDepth : Option Nat
  targets : List Nat
  transitions : Nat

def start (machine : Machine Scalar S) : QueueState S :=
  ⟨[⟨machine.start,0,[]⟩],[0],none,[],0⟩

def locate {S : Type} [DecidableEq S] (nodes : List (DagNode S)) (key : S) : Option Nat :=
  nodes.findIdx? (fun node => decide (node.key = key))

theorem locate_present {S : Type} [DecidableEq S] (nodes : List (DagNode S)) (key : S) (id : Nat)
    (reported : locate nodes key = some id) :
    ∃ node, nodes[id]? = some node ∧ node.key = key := by
  obtain ⟨inside,matchKey,_⟩ := List.findIdx?_eq_some_iff_getElem.mp reported
  exact ⟨nodes[id],List.getElem?_eq_getElem inside,of_decide_eq_true matchKey⟩

theorem locate_missing {S : Type} [DecidableEq S] (nodes : List (DagNode S)) (key : S) :
    locate nodes key = none ↔ ∀ node ∈ nodes, node.key ≠ key := by
  simp [locate,List.findIdx?_eq_none_iff]

inductive EdgeUpdate (S : Type) where
  | accepted (after : QueueState S)
  | stateLimit (after : QueueState S)

def register {S : Type} [DecidableEq S] (cap : Nat) (state : QueueState S)
    (depth parent : Nat) (letter : Scalar) (destination : S) : EdgeUpdate S :=
  let counted := {state with transitions := state.transitions + 1}
  match locate state.nodes destination with
  | some id =>
    let revised := state.nodes.modify id (fun node => addEqualDepth node depth (parent,letter))
    .accepted { counted with nodes := revised }
  | none =>
    if state.nodes.length < cap then
      let nodes := state.nodes ++ [⟨destination,depth,[(parent,letter)]⟩]
      let pending := state.pending ++ [state.nodes.length]
      .accepted { counted with nodes, pending }
    else .stateLimit counted

theorem register_existing {S : Type} [DecidableEq S] (cap : Nat) (state after : QueueState S)
    (depth parent id : Nat) (letter : Scalar) (key : S)
    (known : locate state.nodes key = some id)
    (observed : register cap state depth parent letter key = .accepted after) :
    ∃ old next, state.nodes[id]? = some old ∧ after.nodes[id]? = some next ∧
      old.key = key ∧ next.key = old.key ∧ next.depth = old.depth ∧
      (∀ edge, edge ∈ next.incoming ↔ edge ∈ old.incoming ∨ depth = old.depth ∧ edge = (parent,letter)) ∧
      (∀ other ≠ id, after.nodes[other]? = state.nodes[other]?) ∧
      after.nodes.length = state.nodes.length ∧ after.pending = state.pending ∧
      after.hitDepth = state.hitDepth ∧ after.targets = state.targets ∧ after.transitions = state.transitions+1 := by
  obtain ⟨old,read,same⟩ := locate_present state.nodes key id known
  simp [register,known] at observed
  subst after
  let next := addEqualDepth old depth (parent,letter)
  obtain ⟨keyEq,depthEq⟩ := RustReverseSearch.retain_preserves_key_depth old depth (parent,letter)
  refine ⟨old,next,read,?_,same,keyEq,depthEq,?_,?_,by simp,rfl,rfl,rfl,rfl⟩
  · simp [read,next]
  · exact retained_equal_depth old depth (parent,letter)
  · intro other different
    simp [Ne.symm different]

theorem register_fresh {S : Type} [DecidableEq S] (cap : Nat) (state after : QueueState S)
    (depth parent : Nat) (letter : Scalar) (key : S)
    (unknown : locate state.nodes key = none)
    (observed : register cap state depth parent letter key = .accepted after) :
    state.nodes.length < cap ∧ after.nodes[state.nodes.length]? = some ⟨key,depth,[(parent,letter)]⟩ ∧
      (∀ id < state.nodes.length, after.nodes[id]? = state.nodes[id]?) ∧
      after.nodes.length = state.nodes.length+1 ∧ after.pending = state.pending ++ [state.nodes.length] ∧
      after.hitDepth = state.hitDepth ∧ after.targets = state.targets ∧ after.transitions = state.transitions+1 := by
  by_cases room : state.nodes.length < cap
  · simp [register,unknown,room] at observed
    subst after
    exact ⟨room,by simp,fun _ inside => List.getElem?_append_left inside,by simp,rfl,rfl,rfl,rfl⟩
  · simp [register,unknown,room] at observed

theorem state_limit_only_for_fresh_key {S : Type} [DecidableEq S] (cap : Nat)
    (state after : QueueState S) (depth parent : Nat) (letter : Scalar) (key : S)
    (observed : register cap state depth parent letter key = .stateLimit after) :
    (∀ node ∈ state.nodes, node.key ≠ key) ∧ cap ≤ state.nodes.length ∧
      after = {state with transitions := state.transitions+1} := by
  cases found : locate state.nodes key with
  | some id => simp [register,found] at observed
  | none =>
    have full : ¬ state.nodes.length < cap := by
      intro room
      simp [register,found,room] at observed
    have exactAfter := EdgeUpdate.stateLimit.inj (by simpa [register,found,full] using observed)
    exact ⟨(locate_missing state.nodes key).mp found,Nat.le_of_not_gt full,exactAfter.symm⟩

/-- A pop observes the clock before checking the depth, including the first
entry beyond the witness depth. Only a miss before the first target expands. -/
inductive Poll (S : Type) where
  | exhausted (state : QueueState S)
  | timedOut (state : QueueState S)
  | finished (state : QueueState S)
  | skipped (state : QueueState S)
  | expand (id : Nat) (node : DagNode S) (state : QueueState S)
  | invalid

def poll {S : Type} (machine : Machine Scalar S) (deadline elapsed : Nat) (state : QueueState S) : Poll S :=
  match state.pending with
  | [] => if state.targets.isEmpty then .exhausted state else .finished state
  | id::rest =>
    let advanced := {state with pending := rest}
    if deadline ≤ elapsed then .timedOut advanced
    else
      match state.nodes[id]? with
      | none => .invalid
      | some node =>
        if state.hitDepth.any (fun d => decide (d < node.depth)) then .finished advanced
        else if machine.accept node.key then
          let hitDepth := state.hitDepth.or (some node.depth)
          .skipped { advanced with hitDepth, targets := state.targets ++ [id] }
        else if state.hitDepth.isSome then .skipped advanced
        else .expand id node advanced

theorem poll_timeout_before_deeper_stop {S : Type} (machine : Machine Scalar S)
    (deadline elapsed id : Nat) (state : QueueState S) (rest : List Nat)
    (pending : state.pending = id :: rest) (expired : deadline ≤ elapsed) :
    poll machine deadline elapsed state = .timedOut {state with pending := rest} := by
  simp [poll,pending,expired]

theorem after_hit_only_collect_acceptors {S : Type} (machine : Machine Scalar S)
    (deadline elapsed id depth : Nat) (state : QueueState S) (rest : List Nat) (node : DagNode S)
    (pending : state.pending = id::rest) (selected : state.nodes[id]? = some node)
    (time : elapsed < deadline) (hit : state.hitDepth = some depth) (same : node.depth = depth) :
    poll machine deadline elapsed state =
      .skipped { state with pending := rest, targets := (if machine.accept node.key then state.targets ++ [id] else state.targets) } := by
  cases flag : machine.accept node.key <;> simp [poll,pending,selected,Nat.not_le_of_gt time,hit,same,flag]


inductive Expansion (S : Type) where
  | done (state : QueueState S)
  | timedOut (state : QueueState S)
  | stateLimit (state : QueueState S)

def scanEdges {S : Type} [DecidableEq S] (machine : Machine Scalar S) (cap deadline parent : Nat)
    (node : DagNode S) : List (Scalar × Nat) → QueueState S → Expansion S
  | [], state => .done state
  | (letter,time)::rest, state =>
    if deadline ≤ time then .timedOut state
    else
      match register cap state (node.depth+1) parent letter (machine.step node.key letter) with
      | .stateLimit stopped => .stateLimit stopped
      | .accepted next => scanEdges machine cap deadline parent node rest next

theorem register_keeps_target_fields {S : Type} [DecidableEq S] (cap : Nat)
    (before after : QueueState S) (depth parent : Nat) (letter : Scalar) (key : S)
    (ran : register cap before depth parent letter key = .accepted after) :
    after.targets = before.targets ∧ after.hitDepth = before.hitDepth ∧
      after.transitions = before.transitions + 1 := by
  cases found : locate before.nodes key with
  | none =>
    obtain ⟨_,_,_,_,_,depthEq,targetsEq,transitionsEq⟩ :=
      register_fresh cap before after depth parent letter key found ran
    exact ⟨targetsEq,depthEq,transitionsEq⟩
  | some id =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,depthEq,targetsEq,transitionsEq⟩ :=
      register_existing cap before after depth parent id letter key found ran
    exact ⟨targetsEq,depthEq,transitionsEq⟩

theorem observed_scan_count {S : Type} [DecidableEq S] (machine : Machine Scalar S) (cap deadline parent : Nat)
    (node : DagNode S) (observations : List (Scalar × Nat)) (before after : QueueState S)
    (ran : scanEdges machine cap deadline parent node observations before = .done after) :
    (∀ letter time, (letter,time) ∈ observations → time < deadline) ∧
      after.transitions = before.transitions + observations.length ∧
      after.targets = before.targets ∧ after.hitDepth = before.hitDepth := by
  induction observations generalizing before with
  | nil =>
    have equal := Expansion.done.inj ran
    subst after
    simp
  | cons obs rest ih =>
    obtain ⟨letter,time⟩ := obs
    by_cases late : deadline ≤ time
    · simp [scanEdges,late] at ran
    · cases emitted : register cap before (node.depth+1) parent letter (machine.step node.key letter) with
      | stateLimit stopped => simp [scanEdges,late,emitted] at ran
      | accepted middle =>
        have observed : scanEdges machine cap deadline parent node rest middle = .done after := by
          simpa [scanEdges,late,emitted] using ran
        obtain ⟨short,counter,targets,depth⟩ := ih middle observed
        obtain ⟨sameTargets,sameDepth,advanced⟩ := register_keeps_target_fields cap before middle _ _ _ _ emitted
        refine ⟨?_,?_,targets.trans sameTargets,depth.trans sameDepth⟩
        · intro other reading present
          rcases List.mem_cons.mp present with same | tail
          · have equal := (Prod.mk.inj same).2
            omega
          · exact short other reading tail
        · simp only [List.length_cons]
          omega


def KeysUnique {S : Type} (nodes : List (DagNode S)) : Prop :=
  ∀ (a b : Nat) (na nb : DagNode S), nodes[a]? = some na → nodes[b]? = some nb → na.key = nb.key → a = b

def Retains {S : Type} (before after : QueueState S) : Prop :=
  ∀ (id : Nat) (node : DagNode S), before.nodes[id]? = some node →
    ∃ saved : DagNode S, after.nodes[id]? = some saved ∧ saved.key = node.key ∧ saved.depth = node.depth ∧
      ∀ edge ∈ node.incoming, edge ∈ saved.incoming

theorem Retains.trans {S : Type} {before middle after : QueueState S}
    (first : Retains before middle) (second : Retains middle after) : Retains before after := by
  intro id node original
  obtain ⟨saved,found,firstKey,firstDepth,originalEdges⟩ := first id node original
  obtain ⟨final,read,lastKey,lastDepth,moreEdges⟩ := second id saved found
  exact ⟨final,read,lastKey.trans firstKey,lastDepth.trans firstDepth,
    fun edge edgeIn => moreEdges edge (originalEdges edge edgeIn)⟩

theorem registration_preserves_rows {S : Type} [DecidableEq S] (cap : Nat)
    (before after : QueueState S) (depth parent : Nat) (letter : Scalar) (key : S)
    (ran : register cap before depth parent letter key = .accepted after) :
    Retains before after := by
  intro id node original
  cases found : locate before.nodes key with
  | none =>
    obtain ⟨_,_,kept,_⟩ := register_fresh cap before after depth parent letter key found ran
    exact ⟨node,(kept id (List.getElem?_eq_some_iff.mp original).1).trans original,rfl,rfl,fun _ h => h⟩
  | some target =>
    obtain ⟨old,saved,read,updated,_,sameKey,sameDepth,allEdges,kept,_⟩ :=
      register_existing cap before after depth parent target letter key found ran
    by_cases equal : target = id
    · subst target
      have same := Option.some.inj (read.symm.trans original)
      exact ⟨saved,updated,sameKey.trans (congrArg DagNode.key same),
        sameDepth.trans (congrArg DagNode.depth same),fun edge admissible =>
          (allEdges edge).mpr (Or.inl (same.symm ▸ admissible))⟩
    · exact ⟨node,(kept id (Ne.symm equal)).trans original,rfl,rfl,fun _ h => h⟩

theorem registration_preserves_unique_keys {S : Type} [DecidableEq S] (cap : Nat)
    (before after : QueueState S) (depth parent : Nat) (letter : Scalar) (key : S)
    (distinct : KeysUnique before.nodes)
    (ran : register cap before depth parent letter key = .accepted after) :
    KeysUnique after.nodes := by
  intro a b na nb readA readB equal
  have insideA := (List.getElem?_eq_some_iff.mp readA).1
  have insideB := (List.getElem?_eq_some_iff.mp readB).1
  cases located : locate before.nodes key with
  | none =>
    obtain ⟨_,created,previous,count,_⟩ := register_fresh cap before after depth parent letter key located ran
    have earlierA : a < before.nodes.length ∨ a = before.nodes.length := by omega
    have earlierB : b < before.nodes.length ∨ b = before.nodes.length := by omega
    rcases earlierA with priorA | rfl <;> rcases earlierB with priorB | rfl
    · exact distinct a b na nb ((previous a priorA).symm.trans readA)
        ((previous b priorB).symm.trans readB) equal
    · have hit := Option.some.inj (created.symm.trans readB)
      have old := List.mem_of_getElem? ((previous a priorA).symm.trans readA)
      exact ((locate_missing before.nodes key).mp located na old (by rw [equal,← hit])).elim
    · have hit := Option.some.inj (created.symm.trans readA)
      have old := List.mem_of_getElem? ((previous b priorB).symm.trans readB)
      exact ((locate_missing before.nodes key).mp located nb old (by rw [← equal,← hit])).elim
    · rfl
  | some id =>
    obtain ⟨old,saved,read,updated,_,sameKey,_,_,previous,count,_⟩ :=
      register_existing cap before after depth parent id letter key located ran
    have keyPreserved (i : Nat) (n : DagNode S) (readAfter : after.nodes[i]? = some n) :
        ∃ prior, before.nodes[i]? = some prior ∧ prior.key = n.key := by
      by_cases atId : i = id
      · subst i
        have coincides := Option.some.inj (updated.symm.trans readAfter)
        exact ⟨old,read,sameKey.symm.trans (congrArg DagNode.key coincides)⟩
      · exact ⟨n,(previous i atId).symm.trans readAfter,rfl⟩
    obtain ⟨priorA,readPriorA,keyA⟩ := keyPreserved a na readA
    obtain ⟨priorB,readPriorB,keyB⟩ := keyPreserved b nb readB
    exact distinct a b priorA priorB readPriorA readPriorB (keyA.trans (equal.trans keyB.symm))

theorem registration_retains_this_shortest_edge {S : Type} [DecidableEq S] (cap : Nat)
    (before after : QueueState S) (depth parent id : Nat) (letter : Scalar) (destination : S)
    (target : DagNode S) (read : before.nodes[id]? = some target)
    (sameKey : target.key = destination) (firstDepth : target.depth = depth)
    (distinct : KeysUnique before.nodes)
    (ran : register cap before depth parent letter destination = .accepted after) :
    ∃ saved : DagNode S, after.nodes[id]? = some saved ∧ (parent,letter) ∈ saved.incoming := by
  cases located : locate before.nodes destination with
  | none =>
    exact (((locate_missing before.nodes destination).mp located) target (List.mem_of_getElem? read) sameKey).elim
  | some found =>
    obtain ⟨old,saved,selected,updated,chosen,_,_,incoming,_⟩ :=
      register_existing cap before after depth parent found letter destination located ran
    have equal := distinct id found target old read selected (sameKey.trans chosen.symm)
    subst found
    have same := Option.some.inj (selected.symm.trans read)
    exact ⟨saved,updated,(incoming (parent,letter)).mpr (Or.inr ⟨firstDepth.symm.trans (congrArg DagNode.depth same).symm,rfl⟩)⟩

theorem scan_retains_prior_rows {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (cap deadline parent : Nat) (node : DagNode S) (obs : List (Scalar × Nat)) (before after : QueueState S)
    (ran : scanEdges machine cap deadline parent node obs before = .done after) :
    Retains before after := by
  induction obs generalizing before with
  | nil =>
    have equal := Expansion.done.inj ran
    subst after
    exact fun _ row read => ⟨row,read,rfl,rfl,fun _ h => h⟩
  | cons head tail ih =>
    obtain ⟨letter,time⟩ := head
    by_cases late : deadline ≤ time
    · simp [scanEdges,late] at ran
    · cases action : register cap before (node.depth+1) parent letter (machine.step node.key letter) with
      | stateLimit => simp [scanEdges,late,action] at ran
      | accepted next =>
        have advanced := registration_preserves_rows cap before next _ _ _ _ action
        exact advanced.trans (ih next (by simpa [scanEdges,late,action] using ran))


def HasKey {S : Type} (state : QueueState S) (key : S) : Prop :=
  ∃ (id : Nat) (node : DagNode S), state.nodes[id]? = some node ∧ node.key = key

theorem locate_has_key {S : Type} [DecidableEq S] (state : QueueState S) (key : S) :
    (locate state.nodes key).isSome = true ↔ HasKey state key := by
  cases found : locate state.nodes key with
  | none =>
    constructor
    · simp
    · rintro ⟨id,node,stored,same⟩
      exact ((locate_missing state.nodes key).mp found node (List.mem_of_getElem? stored) same).elim
  | some id =>
    obtain ⟨node,stored,same⟩ := locate_present state.nodes key id found
    exact ⟨fun _ => ⟨id,node,stored,same⟩,fun _ => rfl⟩

theorem register_exact_keys {S : Type} [DecidableEq S] (cap : Nat)
    (before after : QueueState S) (depth parent : Nat) (letter : Scalar) (destination key : S)
    (ran : register cap before depth parent letter destination = .accepted after) :
    HasKey after key ↔ HasKey before key ∨ destination = key := by
  constructor
  · rintro ⟨id,node,read,same⟩
    cases located : locate before.nodes destination with
    | none =>
      obtain ⟨_,fresh,previous,length,_⟩ := register_fresh cap before after depth parent letter destination located ran
      have size := (List.getElem?_eq_some_iff.mp read).1
      by_cases earlier : id < before.nodes.length
      · exact Or.inl ⟨id,node,(previous id earlier).symm.trans read,same⟩
      · have last : id = before.nodes.length := by omega
        subst id
        have eq := Option.some.inj (fresh.symm.trans read)
        exact Or.inr ((congrArg DagNode.key eq).trans same)
    | some target =>
      obtain ⟨old,updated,selected,routed,_,sameKey,_,_,previous,_⟩ :=
        register_existing cap before after depth parent target letter destination located ran
      by_cases atTarget : target = id
      · subst target
        have eq := Option.some.inj (routed.symm.trans read)
        exact Or.inl ⟨id,old,selected,sameKey.symm.trans ((congrArg DagNode.key eq).trans same)⟩
      · exact Or.inl ⟨id,node,(previous id (Ne.symm atTarget)).symm.trans read,same⟩
  · have retained := registration_preserves_rows cap before after depth parent letter destination ran
    have prior : HasKey before key → HasKey after key := by
      rintro ⟨id,node,read,same⟩
      obtain ⟨saved,stored,sameKey,_,_⟩ := retained id node read
      exact ⟨id,saved,stored,sameKey.trans same⟩
    rintro (existing | rfl)
    · exact prior existing
    · cases located : locate before.nodes destination with
      | none =>
        obtain ⟨_,fresh,_⟩ := register_fresh cap before after depth parent letter destination located ran
        exact ⟨before.nodes.length,⟨destination,depth,[(parent,letter)]⟩,fresh,rfl⟩
      | some id =>
        obtain ⟨node,stored,same⟩ := locate_present before.nodes destination id located
        exact prior ⟨id,node,stored,same⟩

theorem completed_expansion_keys {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (cap deadline parent : Nat) (node : DagNode S) (obs : List (Scalar × Nat)) (before after : QueueState S)
    (ran : scanEdges machine cap deadline parent node obs before = .done after) (key : S) :
    HasKey after key ↔ HasKey before key ∨ ∃ letter time, (letter,time) ∈ obs ∧ machine.step node.key letter = key := by
  induction obs generalizing before with
  | nil =>
    obtain rfl := Expansion.done.inj ran
    simp
  | cons head tail ih =>
    obtain ⟨letter,time⟩ := head
    by_cases late : deadline ≤ time
    · simp [scanEdges,late] at ran
    · cases action : register cap before (node.depth+1) parent letter (machine.step node.key letter) with
      | stateLimit => simp [scanEdges,late,action] at ran
      | accepted next =>
        have observed : scanEdges machine cap deadline parent node tail next = .done after := by
          simpa [scanEdges,late,action] using ran
        rw [ih next observed,register_exact_keys cap before next _ _ _ _ key action]
        constructor
        · rintro ((old | same) | ⟨c,clock,member,same⟩)
          · exact Or.inl old
          · exact Or.inr ⟨letter,time,List.mem_cons_self,same⟩
          · exact Or.inr ⟨c,clock,List.mem_cons_of_mem _ member,same⟩
        · rintro (old | ⟨c,clock,member,same⟩)
          · exact Or.inl (Or.inl old)
          · rcases List.mem_cons.mp member with equal | rest
            · exact Or.inl (Or.inr ((Prod.mk.inj equal).1 ▸ same))
            · exact Or.inr ⟨c,clock,rest,same⟩


/-- Every miss on a fully expanded depth consumes the actual representative
list. The clock samples affect admission of a scan, never its destination set. -/
inductive ExpandedLayer {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat) :
    List S → QueueState S → QueueState S → Prop where
  | empty (state : QueueState S) : ExpandedLayer machine letters cap deadline depth [] state state
  | visited {parent : Nat} {node : DagNode S} {obs : List (Scalar × Nat)} {tail : List S}
      {before middle after : QueueState S}
      (sameDepth : node.depth = depth)
      (observedKey : before.nodes[parent]? = some node)
      (letterCoverage : obs.map Prod.fst = letters node.key)
      (expanded : scanEdges machine cap deadline parent node obs before = .done middle)
      (later : ExpandedLayer machine letters cap deadline depth tail middle after) :
      ExpandedLayer machine letters cap deadline depth (node.key :: tail) before after

theorem expanded_layer_keys {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat)
    {keys : List S} {before after : QueueState S}
    (trace : ExpandedLayer machine letters cap deadline depth keys before after) (key : S) :
    HasKey after key ↔ HasKey before key ∨
      ∃ parent ∈ keys, ∃ letter ∈ letters parent, machine.step parent letter = key := by
  induction trace with
  | empty => simp
  | @visited parent node obs tail before middle after numbered observed coverage expanded later ih =>
    rw [ih,completed_expansion_keys machine cap deadline parent node obs before middle expanded key]
    constructor
    · rintro ((old | ⟨letter,time,listed,eq⟩) | ⟨prior,known,letter,listed,eq⟩)
      · exact Or.inl old
      · refine Or.inr ⟨node.key,List.mem_cons_self,letter,?_,eq⟩
        rw [← coverage]
        exact List.mem_map_of_mem listed
      · exact Or.inr ⟨prior,List.mem_cons_of_mem _ known,letter,listed,eq⟩
    · rintro (old | ⟨prior,member,letter,listed,eq⟩)
      · exact Or.inl (Or.inl old)
      · rcases List.mem_cons.mp member with rfl | earlier
        · rw [← coverage] at listed
          obtain ⟨⟨actual,time⟩,found,rfl⟩ := List.mem_map.mp listed
          exact Or.inl (Or.inr ⟨actual,time,found,eq⟩)
        · exact Or.inr ⟨prior,earlier,letter,listed,eq⟩

theorem expanded_layer_discovers_exact_first_depth {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat) {keys seen : List S}
    {before after : QueueState S}
    (trace : ExpandedLayer machine letters cap deadline depth keys before after)
    (store : ∀ node, HasKey before node ↔ node ∈ seen)
    (current : ∀ node, node ∈ keys ↔ RustReverseSearch.FirstDepth machine letters node depth)
    (history : ∀ node, node ∈ seen ↔ RustReverseSearch.AlreadyDiscovered machine letters node depth)
    (key : S) :
    (HasKey after key ∧ ¬HasKey before key) ↔ RustReverseSearch.FirstDepth machine letters key (depth+1) := by
  rw [← RustReverseSearch.next_layer_first_depth machine letters depth keys seen current history key,
    expanded_layer_keys machine letters cap deadline depth trace key,store]
  have candidates : key ∈ (RustReverseSearch.nextCandidates machine letters keys).map (·.2.2) ↔
      ∃ parent ∈ keys, ∃ letter ∈ letters parent, machine.step parent letter = key := by
    constructor
    · intro listed
      obtain ⟨⟨parent,letter,dest⟩,edge,rfl⟩ := List.mem_map.mp listed
      obtain ⟨source,known,visited⟩ := List.mem_flatMap.mp edge
      obtain ⟨emitted,observed,eq⟩ := List.mem_map.mp visited
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨source,known,emitted,observed,rfl⟩
    · rintro ⟨parent,known,letter,listed,rfl⟩
      exact List.mem_map.mpr ⟨(parent,letter,machine.step parent letter),List.mem_flatMap.mpr
        ⟨parent,known,List.mem_map.mpr ⟨letter,listed,rfl⟩⟩,rfl⟩
  rw [RustReverseSearch.nextLayer,List.mem_filter,candidates,decide_eq_true_eq]
  exact ⟨fun ⟨found,unseen⟩ => ⟨found.resolve_left unseen,unseen⟩,
    fun ⟨reaches,unseen⟩ => ⟨Or.inr reaches,unseen⟩⟩


theorem expansion_preserves_unique_keys {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (cap deadline parent : Nat) (node : DagNode S) (obs : List (Scalar × Nat)) (before after : QueueState S)
    (distinct : KeysUnique before.nodes)
    (ran : scanEdges machine cap deadline parent node obs before = .done after) : KeysUnique after.nodes := by
  induction obs generalizing before with
  | nil =>
    obtain rfl := Expansion.done.inj ran
    exact distinct
  | cons head tail ih =>
    obtain ⟨letter,time⟩ := head
    by_cases late : deadline ≤ time
    · simp [scanEdges,late] at ran
    · cases action : register cap before (node.depth+1) parent letter (machine.step node.key letter) with
      | stateLimit => simp [scanEdges,late,action] at ran
      | accepted next =>
        exact ih next (registration_preserves_unique_keys cap before next _ _ _ _ distinct action)
          (by simpa [scanEdges,late,action] using ran)

theorem registration_depth_inventory {S : Type} [DecidableEq S] (cap : Nat)
    (before after : QueueState S) (depth parent : Nat) (letter : Scalar) (destination : S)
    (id : Nat) (target : DagNode S) (read : after.nodes[id]? = some target)
    (ran : register cap before depth parent letter destination = .accepted after) :
    (∃ prior : DagNode S, before.nodes[id]? = some prior ∧ target.key = prior.key ∧ target.depth = prior.depth) ∨
      id = before.nodes.length ∧ target.key = destination ∧ target.depth = depth := by
  cases located : locate before.nodes destination with
  | none =>
    obtain ⟨_,created,earlier,length,_⟩ := register_fresh cap before after depth parent letter destination located ran
    have inside := (List.getElem?_eq_some_iff.mp read).1
    by_cases prior : id < before.nodes.length
    · exact Or.inl ⟨target,(earlier id prior).symm.trans read,rfl,rfl⟩
    · have same : id = before.nodes.length := by omega
      subst id
      have equal := Option.some.inj (read.symm.trans created)
      exact Or.inr ⟨rfl,congrArg DagNode.key equal,congrArg DagNode.depth equal⟩
  | some savedId =>
    obtain ⟨old,saved,previous,registered,_,sameKey,sameDepth,_,otherRows,_⟩ :=
      register_existing cap before after depth parent savedId letter destination located ran
    by_cases atId : id = savedId
    · subst savedId
      have equal := Option.some.inj (read.symm.trans registered)
      exact Or.inl ⟨old,previous,(congrArg DagNode.key equal).trans sameKey,
        (congrArg DagNode.depth equal).trans sameDepth⟩
    · exact Or.inl ⟨target,(otherRows id atId).symm.trans read,rfl,rfl⟩

theorem scan_depth_inventory {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (cap deadline parent : Nat) (node : DagNode S) (obs : List (Scalar × Nat)) (before after : QueueState S)
    (id : Nat) (target : DagNode S) (read : after.nodes[id]? = some target)
    (ran : scanEdges machine cap deadline parent node obs before = .done after) :
    (∃ prior : DagNode S, before.nodes[id]? = some prior ∧ target.key = prior.key ∧ target.depth = prior.depth) ∨
      target.depth = node.depth+1 := by
  induction obs generalizing before with
  | nil =>
    have eq := Expansion.done.inj ran
    subst before
    exact Or.inl ⟨target,read,rfl,rfl⟩
  | cons head tail ih =>
    obtain ⟨letter,time⟩ := head
    by_cases late : deadline ≤ time
    · simp [scanEdges,late] at ran
    · cases action : register cap before (node.depth+1) parent letter (machine.step node.key letter) with
      | stateLimit => simp [scanEdges,late,action] at ran
      | accepted next =>
        rcases ih next (by simpa [scanEdges,late,action] using ran) with ⟨prior,stored,key,depth⟩ | current
        · rcases registration_depth_inventory cap before next _ _ _ _ id prior stored action with
              ⟨original,reported,prevKey,prevDepth⟩ | ⟨_,_,newDepth⟩
          · exact Or.inl ⟨original,reported,key.trans prevKey,depth.trans prevDepth⟩
          · exact Or.inr (depth.trans newDepth)
        · exact Or.inr current

theorem expanded_layer_depth_inventory {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat)
    {keys : List S} {before after : QueueState S}
    (trace : ExpandedLayer machine letters cap deadline depth keys before after)
    (id : Nat) (target : DagNode S) (read : after.nodes[id]? = some target) :
    (∃ prior : DagNode S, before.nodes[id]? = some prior ∧ target.key = prior.key ∧ target.depth = prior.depth) ∨
      target.depth = depth+1 := by
  induction trace with
  | empty => exact Or.inl ⟨target,read,rfl,rfl⟩
  | @visited parent node obs tail before middle after layer observed covered expanded later ih =>
    rcases ih read with ⟨prior,stored,key,number⟩ | current
    · rcases scan_depth_inventory machine cap deadline parent node obs before middle id prior stored expanded with
          ⟨original,earlier,firstKey,firstNumber⟩ | fresh
      · exact Or.inl ⟨original,earlier,key.trans firstKey,number.trans firstNumber⟩
      · exact Or.inr (number.trans (fresh.trans (congrArg (·+1) layer)))
    · exact Or.inr current


theorem layer_retains_rows {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat)
    {keys : List S} {before after : QueueState S}
    (trace : ExpandedLayer machine letters cap deadline depth keys before after) :
    Retains before after := by
  induction trace with
  | empty => exact fun _ row read => ⟨row,read,rfl,rfl,fun _ h => h⟩
  | @visited id node obs tail before middle after sameDepth stored covered expanded later ih =>
    exact (scan_retains_prior_rows machine cap deadline id node obs before middle expanded).trans ih

theorem layer_preserves_unique_keys {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat)
    {keys : List S} {before after : QueueState S}
    (trace : ExpandedLayer machine letters cap deadline depth keys before after)
    (unique : KeysUnique before.nodes) : KeysUnique after.nodes := by
  induction trace with
  | empty => exact unique
  | @visited id node obs tail before middle after sameDepth stored covered expanded later ih =>
    exact ih (expansion_preserves_unique_keys machine cap deadline id node obs before middle unique expanded)

structure DiscoveryState {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (depth : Nat) (state : QueueState S) : Prop where
  unique : KeysUnique state.nodes
  stored : ∀ (id : Nat) (row : DagNode S), state.nodes[id]? = some row →
    row.depth ≤ depth ∧ RustReverseSearch.FirstDepth machine letters row.key row.depth
  complete : ∀ key, HasKey state key ↔ RustReverseSearch.AlreadyDiscovered machine letters key depth

theorem discovery_initial {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) : DiscoveryState machine letters 0 (start machine) := by
  have onlyRoot (id : Nat) (row : DagNode S) (read : (start machine).nodes[id]? = some row) :
      id = 0 ∧ row = ⟨machine.start,0,[]⟩ := by
    cases id with
    | zero => exact ⟨rfl,Option.some.inj read.symm⟩
    | succ id => simp [start] at read
  refine ⟨?_,?_,?_⟩
  · intro a b rowA rowB readA readB _
    exact (onlyRoot a rowA readA).1.trans (onlyRoot b rowB readB).1.symm
  · intro id row read
    rw [(onlyRoot id row read).2]
    exact ⟨Nat.le_refl _,⟨⟨[],.root,rfl⟩,fun word _ => Nat.zero_le _⟩⟩
  · intro key
    constructor
    · rintro ⟨id,row,read,same⟩
      have root := (onlyRoot id row read).2
      have keyEq : key = machine.start := same.symm.trans (congrArg DagNode.key root)
      rw [keyEq]
      exact ⟨[],.root,Nat.le_refl _⟩
    · rintro ⟨word,path,size⟩
      cases path with
      | root => exact ⟨0,⟨machine.start,0,[]⟩,rfl,rfl⟩
      | extend path accepted => simp at size

theorem discovery_after_layer {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat) {keys seen : List S}
    {before after : QueueState S}
    (state : DiscoveryState machine letters depth before)
    (trace : ExpandedLayer machine letters cap deadline depth keys before after)
    (seenExact : ∀ node, HasKey before node ↔ node ∈ seen)
    (layerExact : ∀ node, node ∈ keys ↔ RustReverseSearch.FirstDepth machine letters node depth) :
    DiscoveryState machine letters (depth+1) after := by
  have unique := layer_preserves_unique_keys machine letters cap deadline depth trace state.unique
  have retained := layer_retains_rows machine letters cap deadline depth trace
  have first (key : S) := expanded_layer_discovers_exact_first_depth machine letters cap deadline depth
    trace seenExact layerExact (fun s => (seenExact s).symm.trans (state.complete s)) key
  refine ⟨unique,?_,?_⟩
  · intro id row found
    rcases expanded_layer_depth_inventory machine letters cap deadline depth trace id row found with
      ⟨old,observed,same,number⟩ | fresh
    · have known := state.stored id old observed
      rw [same,number]
      exact ⟨by omega,known.2⟩
    · have notEarlier : ¬HasKey before row.key := by
        rintro ⟨oldId,old,read,oldKey⟩
        obtain ⟨retainedRow,newRead,sameKey,sameDepth,_⟩ := retained oldId old read
        have loc := unique id oldId row retainedRow found newRead ((sameKey.trans oldKey).symm)
        subst oldId
        have eq := Option.some.inj (found.symm.trans newRead)
        have depthEq := (congrArg DagNode.depth eq).trans sameDepth
        have known := (state.stored id old read).1
        omega
      rw [fresh]
      exact ⟨Nat.le_refl _,(first row.key).mp ⟨⟨id,row,found,rfl⟩,notEarlier⟩⟩
  · intro key
    constructor
    · intro found
      by_cases earlier : HasKey before key
      · obtain ⟨word,path,short⟩ := (state.complete key).mp earlier
        exact ⟨word,path,by omega⟩
      · obtain ⟨⟨word,path,short⟩,_⟩ := (first key).mp ⟨found,earlier⟩
        exact ⟨word,path,Nat.le_of_eq short⟩
    · rintro ⟨word,path,measured⟩
      obtain ⟨n,atMost,smallest⟩ := RustReverseSearch.first_depth_exists machine letters path
      by_cases earlier : n ≤ depth
      · obtain ⟨previous,arrived,length⟩ := smallest.1
        obtain ⟨id,row,read,eq⟩ := (state.complete key).mpr ⟨previous,arrived,by omega⟩
        obtain ⟨saved,selected,same,_,_⟩ := retained id row read
        exact ⟨id,saved,selected,same.trans eq⟩
      · have same : n = depth+1 := by omega
        exact ((first key).mpr (same ▸ smallest)).1


theorem register_records_shortest_arrival {S : Type} [DecidableEq S] (cap : Nat)
    (before after : QueueState S) (depth parent : Nat) (letter : Scalar) (destination : S)
    (id : Nat) (node : DagNode S) (unique : KeysUnique before.nodes)
    (read : after.nodes[id]? = some node) (key : node.key = destination) (sameDepth : node.depth = depth)
    (ran : register cap before depth parent letter destination = .accepted after) :
    (parent,letter) ∈ node.incoming := by
  have afterUnique := registration_preserves_unique_keys cap before after depth parent letter destination unique ran
  cases existsId : locate before.nodes destination with
  | none =>
    obtain ⟨_,created,_⟩ := register_fresh cap before after depth parent letter destination existsId ran
    have idEq := afterUnique id before.nodes.length node ⟨destination,depth,[(parent,letter)]⟩ read created key
    subst id
    obtain rfl := Option.some.inj (read.symm.trans created)
    exact List.mem_singleton_self _
  | some target =>
    obtain ⟨beforeNode,updated,_,routed,oldKey,sameKey,stayed,retained,_,_⟩ :=
      register_existing cap before after depth parent target letter destination existsId ran
    have idEq := afterUnique id target node updated read routed (key.trans (sameKey.trans oldKey).symm)
    subst id
    have equal := Option.some.inj (routed.symm.trans read)
    subst updated
    exact (retained _).mpr (Or.inr ⟨sameDepth.symm.trans stayed,rfl⟩)

theorem scan_records_shortest_arrival {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (cap deadline parent : Nat) (node : DagNode S) (obs : List (Scalar × Nat)) (before after : QueueState S)
    (id : Nat) (target : DagNode S) (read : after.nodes[id]? = some target)
    (letter : Scalar) (visited : letter ∈ obs.map Prod.fst)
    (destination : machine.step node.key letter = target.key)
    (depth : target.depth = node.depth+1) (unique : KeysUnique before.nodes)
    (ran : scanEdges machine cap deadline parent node obs before = .done after) :
    (parent,letter) ∈ target.incoming := by
  induction obs generalizing before with
  | nil => cases visited
  | cons head tail ih =>
    obtain ⟨nextLetter,time⟩ := head
    by_cases late : deadline ≤ time
    · simp [scanEdges,late] at ran
    · cases action : register cap before (node.depth+1) parent nextLetter (machine.step node.key nextLetter) with
      | stateLimit => simp [scanEdges,late,action] at ran
      | accepted next =>
        have finished : scanEdges machine cap deadline parent node tail next = .done after := by
          simpa [scanEdges,late,action] using ran
        have uniqueNext := registration_preserves_unique_keys cap before next _ _ _ _ unique action
        rcases List.mem_cons.mp visited with rfl | later
        · obtain ⟨newId,row,selected,keyEq⟩ := (register_exact_keys cap before next _ _ _ _
            (machine.step node.key letter) action).mpr (Or.inr rfl)
          obtain ⟨endRow,stored,endKey,endDepth,retained⟩ :=
            scan_retains_prior_rows machine cap deadline parent node tail next after finished newId row selected
          have uniqueAfter := expansion_preserves_unique_keys machine cap deadline parent node tail
            next after uniqueNext finished
          have idEq := uniqueAfter id newId target endRow read stored
            (destination.symm.trans (endKey.trans keyEq).symm)
          subst newId
          have equal := Option.some.inj (stored.symm.trans read)
          subst endRow
          exact retained _ (register_records_shortest_arrival cap before next _ _ _ _
            id row unique selected keyEq (endDepth.symm.trans depth) action)
        · exact ih next later uniqueNext finished

theorem layer_records_shortest_arrival {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat) {parents : List S} {before after : QueueState S}
    (trace : ExpandedLayer machine letters cap deadline depth parents before after)
    (parent id : Nat) (source target : DagNode S) (letter : Scalar)
    (sourceRead : before.nodes[parent]? = some source) (targetRead : after.nodes[id]? = some target)
    (parentIncluded : source.key ∈ parents) (allowed : letter ∈ letters source.key)
    (destination : machine.step source.key letter = target.key)
    (targetDepth : target.depth = depth+1)
    (unique : KeysUnique before.nodes) : (parent,letter) ∈ target.incoming := by
  induction trace generalizing source with
  | empty => cases parentIncluded
  | @visited selected node obs tail before middle after sameDepth nodeRead scanned expanded later ih =>
    have middleUnique := expansion_preserves_unique_keys machine cap deadline selected node obs
      before middle unique expanded
    rcases List.mem_cons.mp parentIncluded with key | inTail
    · have same := unique parent selected source node sourceRead nodeRead key
      subst selected
      obtain rfl := Option.some.inj (sourceRead.symm.trans nodeRead)
      have emitted : letter ∈ obs.map Prod.fst := by rw [scanned]; exact allowed
      obtain ⟨newId,atMiddle,seen,matched⟩ := (completed_expansion_keys machine cap deadline parent source
        obs before middle expanded target.key).mpr (Or.inr (by
          obtain ⟨⟨c,t⟩,inObs,rfl⟩ := List.mem_map.mp emitted
          exact ⟨c,t,inObs,destination⟩))
      obtain ⟨atEnd,saved,retainedKey,retainedDepth,retains⟩ :=
        layer_retains_rows machine letters cap deadline depth later newId atMiddle seen
      have endUnique := layer_preserves_unique_keys machine letters cap deadline depth later middleUnique
      have sameId := endUnique id newId target atEnd targetRead saved (retainedKey.trans matched).symm
      subst newId
      obtain rfl := Option.some.inj (targetRead.symm.trans saved)
      exact retains _ (scan_records_shortest_arrival machine cap deadline parent source obs before middle
        id atMiddle seen letter emitted (destination.trans retainedKey)
        (retainedDepth.symm.trans (targetDepth.trans (congrArg (·+1) sameDepth).symm)) unique expanded)
    · obtain ⟨midSource,midRead,keyEq,_,_⟩ :=
        scan_retains_prior_rows machine cap deadline selected node obs before middle expanded parent source sourceRead
      exact ih midSource midRead targetRead (keyEq.symm ▸ inTail) (keyEq.symm ▸ allowed)
        (by rw [keyEq]; exact destination) middleUnique


def SoundEdges {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (state : QueueState S) : Prop :=
  ∀ (id : Nat) (target : DagNode S), state.nodes[id]? = some target →
    ∀ parent letter, (parent,letter) ∈ target.incoming →
    ∃ source : DagNode S, state.nodes[parent]? = some source ∧
      source.depth+1 = target.depth ∧ letter ∈ letters source.key ∧ machine.step source.key letter = target.key

theorem registration_sound_edges {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap parent : Nat) (letter : Scalar) (source : DagNode S)
    (before after : QueueState S) (sound : SoundEdges machine letters before)
    (sourceRead : before.nodes[parent]? = some source) (allowed : letter ∈ letters source.key)
    (ran : register cap before (source.depth+1) parent letter (machine.step source.key letter) = .accepted after) :
    SoundEdges machine letters after := by
  have retained := registration_preserves_rows cap before after _ _ _ _ ran
  have keepEdge (id : Nat) (prior target : DagNode S) (read : before.nodes[id]? = some prior)
      (key : target.key = prior.key) (depth : target.depth = prior.depth)
      (parent : Nat) (letter : Scalar) (edge : (parent,letter) ∈ prior.incoming) :
      ∃ witness : DagNode S, after.nodes[parent]? = some witness ∧ witness.depth+1 = target.depth ∧
        letter ∈ letters witness.key ∧ machine.step witness.key letter = target.key := by
    obtain ⟨previous,stored,smaller,listed,dest⟩ := sound id prior read parent letter edge
    obtain ⟨final,read,sourceKey,number,_⟩ := retained parent previous stored
    exact ⟨final,read,by rw [number,depth]; exact smaller, sourceKey.symm ▸ listed,
      by rw [sourceKey,key]; exact dest⟩
  have newEdge (target : DagNode S) (key : target.key = machine.step source.key letter)
      (depth : target.depth = source.depth+1) :
      ∃ witness : DagNode S, after.nodes[parent]? = some witness ∧ witness.depth+1 = target.depth ∧
        letter ∈ letters witness.key ∧ machine.step witness.key letter = target.key := by
    obtain ⟨final,stored,sameKey,sameDepth,_⟩ := retained parent source sourceRead
    exact ⟨final,stored,by rw [sameDepth,depth],sameKey.symm ▸ allowed,by rw [sameKey,key]⟩
  intro id target observed src label edge
  cases located : locate before.nodes (machine.step source.key letter) with
  | none =>
    obtain ⟨_,created,earlier,length,_⟩ := register_fresh cap before after _ _ _ _ located ran
    have inside := (List.getElem?_eq_some_iff.mp observed).1
    by_cases prior : id < before.nodes.length
    · exact keepEdge id target target ((earlier id prior).symm.trans observed) rfl rfl src label edge
    · have same : id = before.nodes.length := by omega
      subst id
      have eq := Option.some.inj (observed.symm.trans created)
      rw [eq] at edge
      have ids := Prod.mk.inj (List.mem_singleton.mp edge)
      obtain ⟨rfl,rfl⟩ := ids
      exact newEdge target (congrArg DagNode.key eq) (congrArg DagNode.depth eq)
  | some savedId =>
    obtain ⟨prior,saved,read,changed,destination,sameKey,sameDepth,contents,earlier,_⟩ :=
      register_existing cap before after _ _ savedId _ _ located ran
    by_cases here : id = savedId
    · subst savedId
      have exactRow := Option.some.inj (observed.symm.trans changed)
      subst saved
      rcases (contents _).mp edge with old | ⟨same,accepted⟩
      · exact keepEdge id prior target read sameKey sameDepth src label old
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj accepted
        exact newEdge target (sameKey.trans destination) (sameDepth.trans same.symm)
    · exact keepEdge id target target ((earlier id here).symm.trans observed) rfl rfl src label edge

theorem scan_sound_edges {S : Type} [DecidableEq S] (machine : Machine Scalar S) (letters : S → List Scalar)
    (cap deadline parent : Nat) (source : DagNode S) (obs : List (Scalar × Nat)) (before after : QueueState S)
    (sound : SoundEdges machine letters before) (sourceRead : before.nodes[parent]? = some source)
    (allowed : ∀ c ∈ obs.map Prod.fst, c ∈ letters source.key)
    (ran : scanEdges machine cap deadline parent source obs before = .done after) :
    SoundEdges machine letters after := by
  induction obs generalizing before source with
  | nil =>
    have same := Expansion.done.inj ran
    subst after
    exact sound
  | cons head tail ih =>
    obtain ⟨c,clock⟩ := head
    by_cases late : deadline ≤ clock
    · simp [scanEdges,late] at ran
    · cases action : register cap before (source.depth+1) parent c (machine.step source.key c) with
      | stateLimit => simp [scanEdges,late,action] at ran
      | accepted next =>
        have freshSound := registration_sound_edges machine letters cap parent c source before next sound sourceRead
          (allowed c List.mem_cons_self) action
        obtain ⟨saved,stored,sameKey,sameDepth,_⟩ :=
          registration_preserves_rows cap before next _ _ _ _ action parent source sourceRead
        have remaining : scanEdges machine cap deadline parent source tail next = .done after := by
          simpa [scanEdges,late,action] using ran
        have depends (a b : DagNode S) (key : a.key = b.key) (depth : a.depth = b.depth)
            (observed : List (Scalar × Nat)) (state : QueueState S) :
            scanEdges machine cap deadline parent a observed state =
              scanEdges machine cap deadline parent b observed state := by
          induction observed generalizing state with
          | nil => rfl
          | cons sample rest eq =>
            obtain ⟨c,time⟩ := sample
            by_cases stop : deadline ≤ time
            · simp [scanEdges,stop]
            · simp only [scanEdges,stop,ite_false,key,depth]
              cases register cap state (b.depth+1) parent c (machine.step b.key c) <;> simp [eq]
        rw [depends source saved sameKey.symm sameDepth.symm] at remaining
        exact ih saved next freshSound stored
          (fun c listed => sameKey.symm ▸ allowed c (List.mem_cons_of_mem _ listed)) remaining

theorem layer_sound_edges {S : Type} [DecidableEq S] (machine : Machine Scalar S) (letters : S → List Scalar)
    (cap deadline depth : Nat) {parents : List S} {before after : QueueState S}
    (trace : ExpandedLayer machine letters cap deadline depth parents before after)
    (sound : SoundEdges machine letters before) : SoundEdges machine letters after := by
  induction trace with
  | empty => exact sound
  | @visited parent node obs tail before middle after sameDepth sourceRead coverage expanded later ih =>
    exact ih (scan_sound_edges machine letters cap deadline parent node obs before middle sound sourceRead
      (fun c listed => coverage ▸ listed) expanded)


structure CompleteDAG {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (depth : Nat) (state : QueueState S) : Prop where
  discovery : DiscoveryState machine letters depth state
  root : ∃ row : DagNode S, state.nodes[0]? = some row ∧ row.key = machine.start ∧ row.depth = 0
  sound : SoundEdges machine letters state
  covers : ∀ (parent id : Nat) (source target : DagNode S) (letter : Scalar),
    state.nodes[parent]? = some source → state.nodes[id]? = some target →
    source.depth+1 = target.depth → letter ∈ letters source.key →
    machine.step source.key letter = target.key → (parent,letter) ∈ target.incoming

theorem initial_dag {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) : CompleteDAG machine letters 0 (start machine) := by
  have root := discovery_initial machine letters
  refine ⟨root,⟨⟨machine.start,0,[]⟩,rfl,rfl,rfl⟩,?_,?_⟩
  · intro id target read parent letter incoming
    cases id with
    | zero =>
      have same : target = ⟨machine.start,0,[]⟩ := Option.some.inj read.symm
      rw [same] at incoming
      cases incoming
    | succ n => simp [start] at read
  · intro parent id source target letter sourceRead targetRead depths _ _
    have before := (root.stored parent source sourceRead).1
    have after := (root.stored id target targetRead).1
    omega

theorem complete_dag_after_layer {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat) {keys seen : List S}
    {before after : QueueState S}
    (dag : CompleteDAG machine letters depth before)
    (trace : ExpandedLayer machine letters cap deadline depth keys before after)
    (seenExact : ∀ node, HasKey before node ↔ node ∈ seen)
    (layerExact : ∀ node, node ∈ keys ↔ RustReverseSearch.FirstDepth machine letters node depth) :
    CompleteDAG machine letters (depth+1) after := by
  have kept := layer_retains_rows machine letters cap deadline depth trace
  have inventory := expanded_layer_depth_inventory machine letters cap deadline depth trace
  have discovery := discovery_after_layer machine letters cap deadline depth dag.discovery trace seenExact layerExact
  refine ⟨discovery,?_,layer_sound_edges machine letters cap deadline depth trace dag.sound,?_⟩
  · obtain ⟨root,known,key,num⟩ := dag.root
    obtain ⟨same,still,unchanged,level,_⟩ := kept 0 root known
    exact ⟨same,still,unchanged.trans key,level.trans num⟩
  · intro parent id source target letter sourceRead targetRead shape allowed destination
    have sourceWithin := (discovery.stored parent source sourceRead).1
    have targetWithin := (discovery.stored id target targetRead).1
    obtain ⟨oldSource,sourceBefore,sourceKey,sourceDepth⟩ : ∃ prior : DagNode S,
        before.nodes[parent]? = some prior ∧ source.key = prior.key ∧ source.depth = prior.depth := by
      rcases inventory parent source sourceRead with old | impossible
      · exact old
      · omega
    by_cases latest : target.depth = depth+1
    · have atLayer : oldSource.depth = depth := by omega
      have first := (dag.discovery.stored parent oldSource sourceBefore).2
      rw [atLayer] at first
      exact layer_records_shortest_arrival machine letters cap deadline depth trace parent id oldSource target
        letter sourceBefore targetRead ((layerExact _).mpr first) (by rw [← sourceKey]; exact allowed)
        (by rw [← sourceKey]; exact destination) latest dag.discovery.unique
    · obtain ⟨oldTarget,targetBefore,targetKey,targetDepth⟩ := (inventory id target targetRead).resolve_right latest
      have read := dag.covers parent id oldSource oldTarget letter sourceBefore targetBefore (by omega)
        (sourceKey ▸ allowed) (by rw [← sourceKey,← targetKey]; exact destination)
      obtain ⟨endRow,found,_,_,hasEdge⟩ := kept id oldTarget targetBefore
      obtain rfl := Option.some.inj (targetRead.symm.trans found)
      exact hasEdge (parent,letter) read


def fifoDepth {S : Type} (state : QueueState S) (id : Nat) : Option Nat :=
  state.nodes[id]?.map DagNode.depth

def fifoKey {S : Type} (machine : Machine Scalar S) (state : QueueState S) (id : Nat) : S :=
  (state.nodes[id]?.map DagNode.key).getD machine.start

def fifoIncoming {S : Type} (state : QueueState S) (id : Nat) : List Edge :=
  (state.nodes[id]?.map DagNode.incoming).getD []

theorem complete_dag_cover {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (depth : Nat) (state : QueueState S) (dag : CompleteDAG machine letters depth state)
    (key : S) (d : Nat) (within : d ≤ depth)
    (shortest : RustReverseSearch.FirstDepth machine letters key d) :
    ∃ (id : Nat) (stored : DagNode S), state.nodes[id]? = some stored ∧ stored.depth = d ∧ stored.key = key := by
  obtain ⟨word,path,length⟩ := shortest.1
  obtain ⟨id,stored,read,keyEq⟩ := (dag.discovery.complete key).mpr ⟨word,path,by omega⟩
  have expected := (dag.discovery.stored id stored read).2
  rw [keyEq] at expected
  obtain ⟨other,observed,measured⟩ := expected.1
  have a := shortest.2 other observed
  have b := expected.2 word path
  exact ⟨id,stored,read,by omega,keyEq⟩

theorem fifo_cut_from_complete_dag {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (depth : Nat) (state : QueueState S) (dag : CompleteDAG machine letters depth state)
    (previous : ∀ (id : Nat) (row : DagNode S), state.nodes[id]? = some row →
      row.depth < depth → machine.accept row.key = false)
    (completeTargets : ∀ id, id ∈ state.targets ↔
      ∃ row : DagNode S, state.nodes[id]? = some row ∧ row.depth = depth ∧ machine.accept row.key = true)
    (nonempty : state.targets ≠ []) :
    RustReverseSearch.IndexedCut machine letters (fifoKey machine state)
      (fifoIncoming state) (fifoDepth state) depth state.targets := by
  obtain ⟨root,readRoot,rootKey,rootDepth⟩ := dag.root
  have atD (id n : Nat) (number : fifoDepth state id = some n) :
      ∃ row : DagNode S, state.nodes[id]? = some row ∧ row.depth = n := Option.map_eq_some_iff.mp number
  have rule (id parent : Nat) (letter : Scalar) (edge : (parent,letter) ∈ fifoIncoming state id) :
      ∃ first last : DagNode S, state.nodes[parent]? = some first ∧ state.nodes[id]? = some last ∧
        first.depth+1 = last.depth ∧ letter ∈ letters first.key ∧ machine.step first.key letter = last.key := by
    cases observed : state.nodes[id]? with
    | none => simp [fifoIncoming,observed] at edge
    | some target =>
      have stored : (parent,letter) ∈ target.incoming := by simpa [fifoIncoming,observed] using edge
      obtain ⟨source,prior,one,listed,exact⟩ := dag.sound id target observed parent letter stored
      exact ⟨source,target,prior,rfl,one,listed,exact⟩
  have exactFirst (id d : Nat) (read : fifoDepth state id = some d) :
      RustReverseSearch.FirstDepth machine letters (fifoKey machine state id) d := by
    obtain ⟨row,readRow,typed⟩ := atD id d read
    simpa [fifoKey,readRow,typed] using (dag.discovery.stored id row readRow).2
  have known (s d) (within : d ≤ depth) (arrived : RustReverseSearch.FirstDepth machine letters s d) :
      ∃ id, fifoDepth state id = some d ∧ fifoKey machine state id = s := by
    obtain ⟨id,row,read,number,key⟩ := complete_dag_cover machine letters depth state dag s d within arrived
    exact ⟨id,by simp [fifoDepth,read,number],by simp [fifoKey,read,key]⟩
  refine ⟨?_,by simp [fifoKey,readRoot,rootKey],exactFirst,known,?_,?_,?_,?_,nonempty⟩
  · refine ⟨by simp [fifoDepth,readRoot,rootDepth],?_,?_,?_,?_⟩
    · intro node zero
      obtain ⟨row,located,number⟩ := atD node 0 zero
      have prior := (dag.discovery.stored node row located).2
      obtain ⟨word,path,none⟩ := prior.1
      have nil : word = [] := List.length_eq_zero_iff.mp (none.trans number)
      subst word
      have rootEq := ((RustReverseSearch.restricted_exact machine letters [] row.key).mp path).1
      exact dag.discovery.unique node 0 row root located readRoot (rootEq.trans rootKey.symm)
    · intro node current number parent letter edge
      obtain ⟨source,target,prior,found,shape,_,_⟩ := rule node parent letter edge
      have now : target.depth = current+1 := by simpa [fifoDepth,found] using number
      have old : source.depth = current := by omega
      simp [fifoDepth,prior,old]
    · intro node current number
      obtain ⟨target,found,num⟩ := atD node (current+1) number
      obtain ⟨within,first⟩ := dag.discovery.stored node target found
      rw [num] at first within
      generalize keyEq : target.key = s at first
      obtain ⟨word,path,length⟩ := first.1
      cases path with
      | root => simp at length
      | @extend parent word letter path allowed =>
        have short : word.length = current := by simpa using length
        obtain ⟨id,source,prior,previous,key⟩ := complete_dag_cover machine letters depth state dag
          parent current (by omega) (RustReverseSearch.shortest_prefix machine letters path allowed first short)
        have edge := dag.covers id node source target letter prior found (by omega)
          (by simpa [key] using allowed) (by rw [key,keyEq])
        exact ⟨(id,letter),by simpa [fifoIncoming,found] using edge⟩
    · by_contra! notEmpty
      obtain ⟨⟨parent,letter⟩,found⟩ := (show ∃ edge, edge ∈ fifoIncoming state 0 from by
        cases listEq : fifoIncoming state 0 with
        | nil => exact (notEmpty listEq).elim
        | cons first rest => exact ⟨first,by simp⟩)
      obtain ⟨first,last,_,read,shape,_,_⟩ := rule 0 parent letter found
      have same := Option.some.inj (read.symm.trans readRoot)
      have depthEq := (congrArg DagNode.depth same).trans rootDepth
      omega
  · intro id parent letter incoming
    obtain ⟨first,last,before,after,_,admitted,transition⟩ := rule id parent letter incoming
    simpa [fifoKey,before,after] using And.intro admitted transition
  · intro id parent d letter _ old newest admitted step
    obtain ⟨before,readBefore,previous⟩ := atD parent d old
    obtain ⟨after,readAfter,current⟩ := atD id (d+1) newest
    have output := dag.covers parent id before after letter readBefore readAfter (by omega)
      (by simpa [fifoKey,readBefore] using admitted) (by simpa [fifoKey,readBefore,readAfter] using step)
    simpa [fifoIncoming,readAfter] using output
  · intro id d early named
    obtain ⟨row,found,label⟩ := atD id d named
    simpa [fifoKey,found] using previous id row found (label ▸ early)
  · intro id
    rw [completeTargets]
    constructor
    · rintro ⟨row,read,number,hit⟩
      simp [fifoDepth,fifoKey,read,number,hit]
    · rintro ⟨named,positive⟩
      obtain ⟨row,read,number⟩ := atD id depth named
      exact ⟨row,read,number,by simpa [fifoKey,read] using positive⟩


def keysAtDepth {S : Type} (state : QueueState S) (depth : Nat) : List S :=
  (state.nodes.filter (fun node => node.depth == depth)).map DagNode.key

theorem keys_at_depth_exact {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (depth : Nat) (state : QueueState S) (dag : CompleteDAG machine letters depth state) (key : S) :
    key ∈ keysAtDepth state depth ↔ RustReverseSearch.FirstDepth machine letters key depth := by
  simp only [keysAtDepth,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨row,⟨member,number⟩,rfl⟩
    obtain ⟨id,read⟩ := List.getElem?_of_mem member
    exact number ▸ (dag.discovery.stored id row read).2
  · intro first
    obtain ⟨id,row,read,number,keyEq⟩ :=
      complete_dag_cover machine letters depth state dag key depth (Nat.le_refl _) first
    exact ⟨row,⟨List.mem_of_getElem? read,number⟩,keyEq⟩

theorem membership_from_keys {S : Type} (state : QueueState S) (key : S) :
    HasKey state key ↔ key ∈ state.nodes.map DagNode.key := by
  constructor
  · rintro ⟨id,row,read,rfl⟩
    exact List.mem_map_of_mem (List.mem_of_getElem? read)
  · intro member
    obtain ⟨row,listed,equal⟩ := List.mem_map.mp member
    obtain ⟨id,read⟩ := List.getElem?_of_mem listed
    exact ⟨id,row,read,equal⟩

def DepthRejects {S : Type} (machine : Machine Scalar S) (state : QueueState S) (depth : Nat) : Prop :=
  ∀ (id : Nat) (row : DagNode S),
    state.nodes[id]? = some row → row.depth = depth → machine.accept row.key = false

/-- A prefix records every layer that the FIFO expanded before seeing a
target. The next depth is the first one whose target inspection is pending. -/
inductive LayerPrefix {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline : Nat) : Nat → QueueState S → Prop where
  | initial : LayerPrefix machine letters cap deadline 0 (start machine)
  | advanced {depth : Nat} {before after : QueueState S}
      (prior : LayerPrefix machine letters cap deadline depth before)
      (rejects : DepthRejects machine before depth)
      (expanded : ExpandedLayer machine letters cap deadline depth (keysAtDepth before depth) before after) :
      LayerPrefix machine letters cap deadline (depth+1) after

theorem prefix_constructs_dag {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat) (state : QueueState S)
    (prefixRun : LayerPrefix machine letters cap deadline depth state) :
    CompleteDAG machine letters depth state ∧
      ∀ (id : Nat) (row : DagNode S), state.nodes[id]? = some row →
        row.depth < depth → machine.accept row.key = false := by
  induction prefixRun with
  | initial =>
    exact ⟨initial_dag machine letters,fun _ _ _ impossible => (Nat.not_lt_zero _ impossible).elim⟩
  | @advanced depth before after prior rejects expanded ih =>
    obtain ⟨dag,earlier⟩ := ih
    refine ⟨complete_dag_after_layer machine letters cap deadline depth dag expanded
      (membership_from_keys before) (keys_at_depth_exact machine letters depth before dag),?_⟩
    intro id row read beforeStop
    rcases expanded_layer_depth_inventory machine letters cap deadline depth expanded id row read with
      ⟨old,oldRead,key,number⟩ | latest
    · rw [key]
      by_cases same : old.depth = depth
      · exact rejects id old oldRead same
      · exact earlier id old oldRead (by omega)
    · omega


theorem fifo_completion_yields_cut {S : Type} [DecidableEq S]
    (machine : Machine Scalar S) (letters : S → List Scalar) (cap deadline depth : Nat)
    (state : QueueState S) (rows : List (Nat × Nat)) (boundary : Option Nat) (targets : List Nat)
    (trace : LayerPrefix machine letters cap deadline depth state)
    (rowCoverage : ∀ id, id ∈ rows.map Prod.fst ↔ fifoDepth state id = some depth)
    (found : RustReverseSearch.collectTargets deadline (fun id => machine.accept (fifoKey machine state id))
      rows boundary = some targets)
    (nonempty : targets ≠ []) :
    RustReverseSearch.IndexedCut machine letters (fifoKey machine state) (fifoIncoming state)
      (fifoDepth state) depth targets := by
  obtain ⟨dag,beforeRejects⟩ := prefix_constructs_dag machine letters cap deadline depth state trace
  let received := {state with targets}
  have records := (RustReverseSearch.targets_observed deadline _ rows boundary found).2.2
  have accepts (id : Nat) : id ∈ received.targets ↔
      ∃ row : DagNode S, received.nodes[id]? = some row ∧ row.depth = depth ∧ machine.accept row.key = true := by
    change id ∈ targets ↔ ∃ row : DagNode S, state.nodes[id]? = some row ∧ row.depth = depth ∧
      machine.accept row.key = true
    rw [records id,rowCoverage id]
    cases selected : state.nodes[id]? with
    | none => simp [fifoDepth,selected]
    | some node => simp [fifoDepth,fifoKey,selected]
  have receivedDag : CompleteDAG machine letters depth received :=
    ⟨⟨dag.discovery.unique,dag.discovery.stored,dag.discovery.complete⟩,dag.root,dag.sound,dag.covers⟩
  exact fifo_cut_from_complete_dag machine letters depth received receivedDag beforeRejects accepts nonempty

open RustReverseSearch (AdmittedKey reversedNfa reverseMachine reverseColumns ReverseResult)
open RustNfaArena (Nfa)
open RustSearchMachine (Side ProductQuery)
open RustSearchFound (RelationTag witnessLanguage)
open WordOrder (IsMinimum)

theorem checked_fifo_original_witness (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right) (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (cap deadline depth : Nat)
    (state : QueueState (AdmittedKey (.product kind (reversedNfa left) (reversedNfa right))))
    (rows : List (Nat × Nat)) (boundary : Option Nat) (targets : List Nat)
    (trace : LayerPrefix (reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br))
      reverseColumns cap deadline depth state)
    (rowCoverage : ∀ id, id ∈ rows.map Prod.fst ↔ fifoDepth state id = some depth)
    (observed : RustReverseSearch.collectTargets deadline
      (fun id => (reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)).accept
        (fifoKey (reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)) state id))
      rows boundary = some targets)
    (nonempty : targets ≠ []) :
    ∃ word tag, RustReverseSearch.finishOriginal kind left right a b (fifoIncoming state) depth deadline
      (fun id => (reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)).accept
        (fifoKey (reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)) state id))
      rows boundary false = .found word tag ∧
      IsMinimum (witnessLanguage (.product kind left right) (a,b)) word ∧
      RustNfaBackend.replayTag (.product kind left right) (a,b) word = some tag := by
  let machine := reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)
  have cut := fifo_completion_yields_cut machine reverseColumns cap deadline depth state rows boundary
    targets trace rowCoverage observed nonempty
  exact RustReverseSearch.original_shortlex_contract kind left right a b ar br (fifoKey machine state)
    (fifoIncoming state) (fifoDepth state) depth deadline rows boundary targets observed cut


def checkRows {S : Type} (state : QueueState S) (depth : Nat) (rows : List (Nat × Nat)) : Bool :=
  let candidates := rows.map Prod.fst
  candidates.all (fun id => fifoDepth state id == some depth) &&
    (List.range state.nodes.length).all (fun id => fifoDepth state id != some depth || candidates.contains id)

theorem checked_rows_iff {S : Type} (state : QueueState S) (depth : Nat) (rows : List (Nat × Nat)) :
    checkRows state depth rows = true ↔
      ∀ id, id ∈ rows.map Prod.fst ↔ fifoDepth state id = some depth := by
  constructor
  · intro both id
    obtain ⟨sound,complete⟩ := Bool.and_eq_true_iff.mp both
    constructor
    · intro read
      exact beq_iff_eq.mp (List.all_eq_true.mp sound id read)
    · intro label
      have allocated := (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp label).choose_spec.1).1
      simpa [label] using (List.all_eq_true.mp complete id (List.mem_range.mpr allocated))
  · intro correct
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr (fun id listed => beq_iff_eq.mpr ((correct id).mp listed)),?_⟩
    apply List.all_eq_true.mpr
    intro id _
    by_cases named : fifoDepth state id = some depth
    · simpa [named] using (correct id).mpr named
    · simp [named]

def finishFifoLayer (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (ar : Side (reversedNfa left)) (br : Side (reversedNfa right)) (depth deadline : Nat)
    (state : QueueState (AdmittedKey (.product kind (reversedNfa left) (reversedNfa right))))
    (rows : List (Nat × Nat)) (boundary : Option Nat) (limited : Bool) : ReverseResult :=
  if checkRows state depth rows then
    let machine := reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)
    RustReverseSearch.finishOriginal kind left right a b (fifoIncoming state) depth deadline
      (fun id => machine.accept (fifoKey machine state id)) rows boundary limited
  else .inconclusive

theorem executable_fifo_found_exact (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (ar : Side (reversedNfa left)) (br : Side (reversedNfa right)) (cap depth deadline : Nat)
    (state : QueueState (AdmittedKey (.product kind (reversedNfa left) (reversedNfa right))))
    (rows : List (Nat × Nat)) (boundary : Option Nat) (limited : Bool)
    (prefixRun : LayerPrefix (reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br))
      reverseColumns cap deadline depth state)
    (word : List Scalar) (tag : RelationTag)
    (reported : finishFifoLayer kind left right a b ar br depth deadline state rows boundary limited = .found word tag) :
    IsMinimum (witnessLanguage (.product kind left right) (a,b)) word ∧
      RustNfaBackend.replayTag (.product kind left right) (a,b) word = some tag := by
  let machine := reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)
  let accepts := fun id => machine.accept (fifoKey machine state id)
  unfold finishFifoLayer at reported
  split at reported
  · rename_i allRows
    change RustReverseSearch.finishOriginal kind left right a b (fifoIncoming state) depth deadline
      accepts rows boundary limited = .found word tag at reported
    cases limited with
    | true => simp [RustReverseSearch.finishOriginal] at reported
    | false =>
      cases result : RustReverseSearch.collectTargets deadline accepts rows boundary with
      | none => simp [RustReverseSearch.finishOriginal,result] at reported
      | some targets =>
        have nonempty : targets ≠ [] := by
          intro empty
          simp [RustReverseSearch.finishOriginal,result,empty] at reported
        obtain ⟨actual,relation,same,smallest,classification⟩ :=
          checked_fifo_original_witness kind left right a b ar br cap deadline depth state rows boundary
            targets prefixRun ((checked_rows_iff _ _ _).mp allRows) result nonempty
        obtain ⟨rfl,rfl⟩ := ReverseResult.found.inj (reported.symm.trans same)
        exact ⟨smallest,classification⟩
  · cases reported

end RegexRel.RustReverseFifo
