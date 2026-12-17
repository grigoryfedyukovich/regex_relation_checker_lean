module

public import RegexRel.RustDfaCanonical
public import RegexRel.RustSearchMachine
public import RegexRel.RustNfaBackend
public import RegexRel.WordOrder

@[expose] public section

namespace RegexRel.RustMinimizedBackend

open RustSearchMachine (ProductQuery)
open RustMooreRefinement (edgeSet rangeMachine)
open RustResidualAlgebra (Reg)
open RustDeterminize (Edge)

structure Rows (n : Nat) where
  edges : Fin (n+1) → List Edge
  accepting : Fin (n+1) → Bool
  start : Fin (n+1)
  zeroEdges : edges 0 = []
  zeroRejects : accepting 0 = false
  stopsPositive : ∀ q e, e ∈ edges q → 0 < e.range.stop

def Rows.machine {n : Nat} (dfa : Rows n) : Machine Scalar (Fin (n+1)) :=
  rangeMachine dfa.edges dfa.accepting dfa.start

def productMachine {S T : Type} (kind : ProductQuery) (left : Machine Scalar S)
    (right : Machine Scalar T) : Machine Scalar (S × T) where
  start := (left.start,right.start)
  step key c := (left.step key.1 c,right.step key.2 c)
  accept key := kind.bad (left.accept key.1) (right.accept key.2)

theorem product_run {S T : Type} (kind : ProductQuery) (left : Machine Scalar S)
    (right : Machine Scalar T) (key : S × T) (word : List Scalar) :
    (productMachine kind left right).runFrom key word =
      (left.runFrom key.1 word,right.runFrom key.2 word) := by
  induction word generalizing key with
  | nil => cases key; rfl
  | cons c rest next => exact next ((productMachine kind left right).step key c)

theorem product_accepts {S T : Type} (kind : ProductQuery) (left : Machine Scalar S)
    (right : Machine Scalar T) (word : List Scalar) :
    (productMachine kind left right).accepts word =
      kind.bad (left.accepts word) (right.accepts word) := by
  unfold Machine.accepts Machine.run
  rw [product_run]
  rfl

/-- Successors are recomputed from the active row or pair of rows, using the
source's shared range partition and early omission of inactive regions. -/
def rowLabels {n : Nat} (dfa : Rows n) (q : Fin (n+1)) : List (List Interval) :=
  (dfa.edges q).map edgeSet

def singleLetters {n : Nat} (dfa : Rows n) (key : Fin (n+1)) : List Scalar :=
  RustDerivativeSearch.symbolic (rowLabels dfa key)

def productLetters {n m : Nat} (left : Rows n) (right : Rows m)
    (key : Fin (n+1) × Fin (m+1)) : List Scalar :=
  RustDerivativeSearch.symbolic (rowLabels left key.1 ++ rowLabels right key.2)

/-- The property needed from node-local alphabet construction. It records
the no-larger representative used to transport the first witness. -/
def Covers {S : Type} (M : Machine Scalar S) (dead : S) (letters : S → List Scalar) : Prop :=
  ∀ key c, (∃ r ∈ letters key, r.val ≤ c.val ∧ M.step key r = M.step key c) ∨ M.step key c = dead

private theorem edge_label_exact (e : Edge) (positive : 0 < e.range.stop) (c : Scalar) :
    Reg.label (edgeSet e) c = true ↔ e.range.Hits c := by
  simp only [Reg.label,edgeSet,List.any_cons,List.any_nil,Bool.or_false,
    Interval.contains_iff,RustDeterminize.Cell.Hits]
  omega

private theorem own_row_columns {n : Nat} (dfa : Rows n) (q : Fin (n+1))
    (labels : List (List Interval)) (includes : ∀ s ∈ rowLabels dfa q, s ∈ labels)
    (a b : Scalar) (same : ∀ s ∈ labels, Reg.label s b = Reg.label s a) :
    dfa.machine.step q b = dfa.machine.step q a := by
  have hits : ∀ e ∈ dfa.edges q, decide (e.range.Hits b) = decide (e.range.Hits a) := by
    intro e listed
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [← edge_label_exact e (dfa.stopsPositive q e listed) a,
        ← edge_label_exact e (dfa.stopsPositive q e listed) b,
        same (edgeSet e) (includes _ (List.mem_map.mpr ⟨e,listed,rfl⟩))]
  have equal (es : List Edge)
      (sameHits : ∀ e ∈ es, decide (e.range.Hits b) = decide (e.range.Hits a)) :
      es.find? (fun e => decide (e.range.Hits b)) = es.find? (fun e => decide (e.range.Hits a)) := by
    induction es with
    | nil => rfl
    | cons e remaining ih =>
      simp only [List.find?_cons,sameHits e List.mem_cons_self,
        ih (fun e listed => sameHits e (List.mem_cons_of_mem _ listed))]
  simp only [Rows.machine,rangeMachine,RustDeterminize.lookup,equal _ hits]
  rfl

private theorem own_row_inactive {n : Nat} (dfa : Rows n) (q : Fin (n+1))
    (labels : List (List Interval)) (includes : ∀ s ∈ rowLabels dfa q, s ∈ labels)
    (c : Scalar) (inactive : ¬ ∃ s ∈ labels, Reg.label s c = true) :
    dfa.machine.step q c = 0 := by
  have noEdge : (dfa.edges q).find? (fun e => decide (e.range.Hits c)) = none := by
    apply List.find?_eq_none.mpr
    intro e listed hit
    exact inactive ⟨edgeSet e,includes _ (List.mem_map.mpr ⟨e,listed,rfl⟩),
      (edge_label_exact e (dfa.stopsPositive q e listed) c).mpr (of_decide_eq_true hit)⟩
  simp [Rows.machine,rangeMachine,RustDeterminize.lookup,noEdge]

theorem single_columns {n : Nat} (dfa : Rows n) : Covers dfa.machine 0 (singleLetters dfa) := by
  intro q c
  by_cases live : ∃ label ∈ rowLabels dfa q, Reg.label label c = true
  · obtain ⟨r,found,smaller,uniform⟩ := RustDerivativeSearch.representative_sound (rowLabels dfa q) c live
    exact Or.inl ⟨r,found,smaller,own_row_columns dfa q _ (fun _ h => h) c r uniform⟩
  · exact Or.inr (own_row_inactive dfa q _ (fun _ h => h) c live)

theorem product_columns {n m : Nat} (kind : ProductQuery) (left : Rows n) (right : Rows m) :
    Covers (productMachine kind left.machine right.machine) (0,0) (productLetters left right) := by
  intro key c
  let labels := rowLabels left key.1 ++ rowLabels right key.2
  have leftSet (s) (listed : s ∈ rowLabels left key.1) : s ∈ labels := List.mem_append_left _ listed
  have rightSet (s) (listed : s ∈ rowLabels right key.2) : s ∈ labels := List.mem_append_right _ listed
  by_cases live : ∃ label ∈ labels, Reg.label label c = true
  · obtain ⟨r,found,smaller,uniform⟩ := RustDerivativeSearch.representative_sound labels c live
    exact Or.inl ⟨r,found,smaller,Prod.ext
      (own_row_columns left key.1 labels leftSet c r uniform)
      (own_row_columns right key.2 labels rightSet c r uniform)⟩
  · exact Or.inr (Prod.ext (own_row_inactive left key.1 labels leftSet c live)
      (own_row_inactive right key.2 labels rightSet c live))

theorem reserved_zero_absorbs {n : Nat} (dfa : Rows n) (c : Scalar) :
    dfa.machine.step 0 c = 0 := by
  simp [Rows.machine,rangeMachine,dfa.zeroEdges,RustDeterminize.lookup]

theorem product_zero_rejects {n m : Nat} (kind : ProductQuery) (left : Rows n) (right : Rows m) :
    (productMachine kind left.machine right.machine).accept (0,0) = false := by
  cases kind <;> simp [productMachine,Rows.machine,rangeMachine,left.zeroRejects,right.zeroRejects,
    ProductQuery.bad]

theorem product_zero_absorbs {n m : Nat} (kind : ProductQuery) (left : Rows n) (right : Rows m) (c : Scalar) :
    (productMachine kind left.machine right.machine).step (0,0) c = (0,0) :=
  Prod.ext (reserved_zero_absorbs left c) (reserved_zero_absorbs right c)

def UsesColumns {S : Type} (M : Machine Scalar S) (letters : S → List Scalar) :
    S → List Scalar → Prop
  | _, [] => True
  | key, c :: rest => c ∈ letters key ∧ UsesColumns M letters (M.step key c) rest

theorem representative_witness {S : Type} (M : Machine Scalar S) (dead : S)
    (letters : S → List Scalar) (covers : Covers M dead letters)
    (rejects : M.accept dead = false) (absorbs : ∀ x, M.step dead x = dead)
    (state : S) (word : List Scalar) (hit : M.accept (M.runFrom state word) = true) :
    ∃ representative, UsesColumns M letters state representative ∧
      M.runFrom state representative = M.runFrom state word ∧ WordOrder.ShortlexLE representative word := by
  induction word generalizing state with
  | nil => exact ⟨[],trivial,rfl,WordOrder.refl []⟩
  | cons c rest ih =>
    rw [Machine.runFrom_cons] at hit
    rcases covers state c with ⟨r,listed,smaller,same⟩ | skip
    · obtain ⟨tail,used,ends,minimal⟩ := ih (M.step state c) hit
      refine ⟨r :: tail,⟨listed,same.symm ▸ used⟩,?_,?_⟩
      · rw [Machine.runFrom_cons,Machine.runFrom_cons,same,ends]
      · exact WordOrder.append ((WordOrder.singleton_iff r c).mpr smaller) minimal
    · rw [skip,RustDfaCanonical.sink_run M dead absorbs,rejects] at hit
      cases hit

theorem product_successors_keep_least_witness {n m : Nat} (kind : ProductQuery)
    (left : Rows n) (right : Rows m) (word : List Scalar)
    (hit : kind.bad (left.machine.accepts word) (right.machine.accepts word) = true) :
    ∃ w, UsesColumns (productMachine kind left.machine right.machine) (productLetters left right)
        (left.start,right.start) w ∧
      kind.bad (left.machine.accepts w) (right.machine.accepts w) = true ∧ WordOrder.ShortlexLE w word := by
  let M := productMachine kind left.machine right.machine
  have observed : M.accept (M.runFrom M.start word) = true := by
    rw [show M.accept (M.runFrom M.start word) = M.accepts word from rfl,
      product_accepts kind left.machine right.machine]
    exact hit
  obtain ⟨w,uses,ending,earlier⟩ := representative_witness M (0,0) (productLetters left right)
    (product_columns kind left right) (product_zero_rejects kind left right)
    (product_zero_absorbs kind left right) M.start word observed
  refine ⟨w,uses,?_,earlier⟩
  rw [← product_accepts kind left.machine right.machine]
  change M.accept (M.runFrom M.start w) = true
  rwa [ending]

def targetLanguage {S : Type} (M : Machine Scalar S) : Language Scalar :=
  {word | M.accepts word = true}

theorem original_witness_order {S T : Type} (source : Machine Scalar S)
    (minimized : Machine Scalar T) (language : ∀ word, minimized.accepts word = source.accepts word)
    (word : List Scalar) :
    WordOrder.IsMinimum (targetLanguage minimized) word ↔ WordOrder.IsMinimum (targetLanguage source) word := by
  have same : targetLanguage minimized = targetLanguage source := by
    ext input
    change (minimized.accepts input = true) ↔ (source.accepts input = true)
    rw [language]
  rw [same]

theorem product_language_transport {S T U V : Type} (kind : ProductQuery)
    (left : Machine Scalar S) (right : Machine Scalar T)
    (leftMin : Machine Scalar U) (rightMin : Machine Scalar V)
    (sameLeft : ∀ word, leftMin.accepts word = left.accepts word)
    (sameRight : ∀ word, rightMin.accepts word = right.accepts word) (word : List Scalar) :
    (productMachine kind leftMin rightMin).accepts word =
      (productMachine kind left right).accepts word := by
  simp only [product_accepts,sameLeft,sameRight]

structure Node (S : Type) where
  key : S
  parent : Option (Nat × Scalar)

structure Arena (S : Type) where
  nodes : List (Node S)
  visited : List S
  transitions : Nat

def initialArena {S : Type} (start : S) : Arena S := ⟨[⟨start,none⟩],[start],0⟩

structure SearchLimits where
  cap : Nat
  deadline : Nat
  atHead : Nat → Nat
  atEdge : Nat → Nat → Nat

inductive Stop where
  | found (word : List Scalar)
  | exhausted
  | timeout
  | stateLimit
  | fuel
  | invalidParent

structure Report (S : Type) where
  reason : Stop
  arena : Arena S

def rebuild {S : Type} (arena : Arena S) : Nat → Nat → Option (List Scalar)
  | 0, _ => none
  | fuel+1, id => do
    let node ← arena.nodes[id]?
    match node.parent with
    | none => some []
    | some (parent,c) => (rebuild arena fuel parent).map (· ++ [c])

/-- Each representative is charged before visited-set and capacity tests.
Rust increments the visited set on a fresh key before its capacity check. -/
def scan {S : Type} [DecidableEq S] (M : Machine Scalar S) (limits : SearchLimits)
    (parent : Nat) (key : S) : List Scalar → Nat → Arena S → Except (Report S) (Arena S)
  | [], _, arena => .ok arena
  | c :: rest, i, arena =>
    if limits.deadline ≤ limits.atEdge parent i then .error ⟨.timeout,arena⟩
    else
      let key' := M.step key c
      let counted := {arena with transitions := arena.transitions + 1}
      if key' ∈ arena.visited then scan M limits parent key rest (i+1) counted
      else
        let marked := {counted with visited := arena.visited ++ [key']}
        if limits.cap ≤ arena.nodes.length then .error ⟨.stateLimit,marked⟩
        else scan M limits parent key rest (i+1)
          {marked with nodes := arena.nodes ++ [⟨key',some (parent,c)⟩]}

def drive {S : Type} [DecidableEq S] (M : Machine Scalar S) (letters : S → List Scalar)
    (limits : SearchLimits) : Nat → Nat → Arena S → Report S
  | 0, _, arena => ⟨.fuel,arena⟩
  | fuel+1, next, arena =>
    match arena.nodes[next]? with
    | none => ⟨.exhausted,arena⟩
    | some node =>
      if limits.deadline ≤ limits.atHead next then ⟨.timeout,arena⟩
      else if M.accept node.key then
        match rebuild arena (next+1) next with
        | some word => ⟨.found word,arena⟩
        | none => ⟨.invalidParent,arena⟩
      else
        match scan M limits next node.key (letters node.key) 0 arena with
        | .error stopped => stopped
        | .ok expanded => drive M letters limits fuel (next+1) expanded

def runSearch {S : Type} [DecidableEq S] (M : Machine Scalar S) (letters : S → List Scalar)
    (limits : SearchLimits) (fuel : Nat) : Report S :=
  drive M letters limits fuel 0 (initialArena M.start)

theorem scan_refuses_new_state_at_cap {S : Type} [DecidableEq S] (M : Machine Scalar S)
    (limits : SearchLimits) (arena : Arena S) (head i : Nat) (key : S)
    (letter : Scalar) (suffix : List Scalar)
    (onTime : limits.atEdge head i < limits.deadline)
    (fresh : M.step key letter ∉ arena.visited) (full : limits.cap ≤ arena.nodes.length) :
    scan M limits head key (letter :: suffix) i arena = .error
      ⟨.stateLimit,⟨arena.nodes,arena.visited ++ [M.step key letter],arena.transitions+1⟩⟩ := by
  simp [scan,not_le.mpr onTime,fresh,full]

theorem scan_checks_deadline_before_charging {S : Type} [DecidableEq S] (M : Machine Scalar S)
    (limits : SearchLimits) (arena : Arena S) (head i : Nat) (key : S)
    (letter : Scalar) (suffix : List Scalar) (late : limits.deadline ≤ limits.atEdge head i) :
    scan M limits head key (letter :: suffix) i arena = .error ⟨.timeout,arena⟩ := by
  simp [scan,late]

theorem scan_failures {S : Type} [DecidableEq S] (M : Machine Scalar S)
    (limits : SearchLimits) (parent : Nat) (key : S) (remaining : List Scalar)
    (i : Nat) (a : Arena S) (stopped : Report S)
    (ran : scan M limits parent key remaining i a = .error stopped) :
    stopped.reason = .timeout ∨ stopped.reason = .stateLimit := by
  induction remaining generalizing i a with
  | nil => cases ran
  | cons c rest later =>
    rw [scan] at ran
    split at ran
    · obtain rfl := Except.error.inj ran
      exact Or.inl rfl
    · dsimp only at ran
      split at ran
      · exact later _ _ ran
      · split at ran
        · obtain rfl := Except.error.inj ran
          exact Or.inr rfl
        · exact later _ _ ran

def Parents {S : Type} (M : Machine Scalar S) (arena : Arena S) : Prop :=
  ∀ id node, arena.nodes[id]? = some node →
    (node.parent = none ∧ id = 0 ∧ node.key = M.start) ∨
    ∃ parent letter predecessor, node.parent = some (parent,letter) ∧ parent < id ∧
      arena.nodes[parent]? = some predecessor ∧ node.key = M.step predecessor.key letter

def Synchronized {S : Type} (arena : Arena S) : Prop :=
  arena.visited = arena.nodes.map Node.key

def Extends {S : Type} (a b : Arena S) : Prop := ∃ extra, b.nodes = a.nodes ++ extra

theorem extends_read {S : Type} {a b : Arena S} (extension : Extends a b) {i : Nat} {n : Node S}
    (read : a.nodes[i]? = some n) : b.nodes[i]? = some n := by
  obtain ⟨extra,ordered⟩ := extension
  rw [ordered,List.getElem?_append_left (RustDerivativeSearch.Fifo.get_index_lt read),read]

theorem extends_trans {S : Type} {a b c : Arena S} (first : Extends a b) (second : Extends b c) :
    Extends a c := by
  obtain ⟨tail,prev⟩ := first
  obtain ⟨extra,later⟩ := second
  exact ⟨tail ++ extra,by rw [later,prev,List.append_assoc]⟩

theorem initial_parents {S : Type} (M : Machine Scalar S) : Parents M (initialArena M.start) := by
  intro id node found
  have zero : id = 0 := by
    have bounded := RustDerivativeSearch.Fifo.get_index_lt found
    simpa [initialArena] using bounded
  subst id
  obtain rfl := Option.some.inj found
  exact Or.inl ⟨rfl,rfl,rfl⟩

private theorem append_parent {S : Type} (M : Machine Scalar S) (a : Arena S)
    (parent : Nat) (origin : Node S) (read : a.nodes[parent]? = some origin)
    (old : Parents M a) (letter : Scalar) (b : Arena S)
    (added : b.nodes = a.nodes ++ [⟨M.step origin.key letter,some (parent,letter)⟩]) :
    Parents M b := by
  have extension : Extends a b := ⟨_,added⟩
  intro id node found
  by_cases early : id < a.nodes.length
  · rw [added,List.getElem?_append_left early] at found
    rcases old id node found with root | ⟨prev,c,source,edge,before,record,step⟩
    · exact Or.inl root
    · exact Or.inr ⟨prev,c,source,edge,before,extends_read extension record,step⟩
  · have late : id = a.nodes.length := by
      have within := RustDerivativeSearch.Fifo.get_index_lt found
      simp only [added,List.length_append,List.length_singleton] at within
      omega
    subst id
    rw [added,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at found
    obtain rfl := Option.some.inj found
    exact Or.inr ⟨parent,letter,origin,rfl,RustDerivativeSearch.Fifo.get_index_lt read,
      extends_read extension read,rfl⟩

theorem scan_preserves_parents {S : Type} [DecidableEq S] (M : Machine Scalar S)
    (limits : SearchLimits) (parent : Nat) (origin : Node S) (letters : List Scalar)
    (i : Nat) (a b : Arena S) (read : a.nodes[parent]? = some origin)
    (parents : Parents M a) (sync : Synchronized a)
    (ran : scan M limits parent origin.key letters i a = .ok b) :
    Extends a b ∧ Parents M b ∧ Synchronized b ∧
      ∀ c ∈ letters, M.step origin.key c ∈ b.visited := by
  induction letters generalizing i a with
  | nil =>
    obtain rfl := Except.ok.inj ran
    exact ⟨⟨[],by simp⟩,parents,sync,by simp⟩
  | cons c rest ih =>
    rw [scan] at ran
    by_cases late : limits.deadline ≤ limits.atEdge parent i
    · simp [late] at ran
    · rw [ite_eq_right late] at ran
      dsimp only at ran
      by_cases seen : M.step origin.key c ∈ a.visited
      · rw [ite_eq_left seen] at ran
        let charged := {a with transitions := a.transitions + 1}
        obtain ⟨extension,keeps,exactKeys,restVisited⟩ := ih (i+1) charged read parents sync ran
        refine ⟨extension,keeps,exactKeys,?_⟩
        intro r listed
        rcases List.mem_cons.mp listed with same | tail
        · subst r
          obtain ⟨added,shape⟩ := extension
          rw [exactKeys,shape,List.map_append]
          rw [sync] at seen
          exact List.mem_append_left _ seen
        · exact restVisited r tail
      · rw [ite_eq_right seen] at ran
        by_cases full : limits.cap ≤ a.nodes.length
        · simp [full] at ran
        · rw [ite_eq_right full] at ran
          let expanded : Arena S :=
            ⟨a.nodes ++ [⟨M.step origin.key c,some (parent,c)⟩],
              a.visited ++ [M.step origin.key c],a.transitions + 1⟩
          have extension : Extends a expanded := ⟨_,rfl⟩
          have correct := append_parent M a parent origin read parents c expanded rfl
          have synced : Synchronized expanded := by
            unfold Synchronized at sync ⊢
            simp [expanded,sync]
          obtain ⟨finalExtends,keeps,exactKeys,restVisited⟩ :=
            ih (i+1) expanded (extends_read extension read) correct synced ran
          refine ⟨extends_trans extension finalExtends,keeps,exactKeys,?_⟩
          intro r listed
          rcases List.mem_cons.mp listed with same | tail
          · subst r
            obtain ⟨added,shape⟩ := finalExtends
            rw [exactKeys,shape,List.map_append]
            exact List.mem_append_left _ (by simp [expanded])
          · exact restVisited r tail

theorem rebuild_tracks_run {S : Type} (M : Machine Scalar S) (arena : Arena S) (parents : Parents M arena)
    (fuel id : Nat) (enough : id < fuel) (n : Node S) (read : arena.nodes[id]? = some n) :
    ∃ word, rebuild arena fuel id = some word ∧ M.run word = n.key := by
  induction fuel generalizing id n with
  | zero => omega
  | succ gas ih =>
    rcases parents id n read with ⟨root,_,started⟩ | ⟨before,c,prev,edge,earlier,stored,step⟩
    · exact ⟨[],by simp [rebuild,read,root],started.symm⟩
    · obtain ⟨initialWord,computed,initial⟩ := ih before (by omega) prev stored
      refine ⟨initialWord ++ [c],by simp [rebuild,read,edge,computed],?_⟩
      change M.runFrom M.start (initialWord ++ [c]) = n.key
      rw [Machine.runFrom_append,step]
      exact congrArg (M.step · c) initial

theorem observed_found_sound {S : Type} [DecidableEq S] (M : Machine Scalar S)
    (letters : S → List Scalar) (limits : SearchLimits) (fuel next : Nat) (a : Arena S)
    (parents : Parents M a) (sync : Synchronized a) (word : List Scalar)
    (found : (drive M letters limits fuel next a).reason = .found word) :
    M.accepts word = true := by
  induction fuel generalizing a next with
  | zero => cases found
  | succ gas ih =>
    rw [drive] at found
    cases read : a.nodes[next]? with
    | none => simp [read] at found
    | some n =>
      rw [read] at found
      dsimp only at found
      by_cases late : limits.deadline ≤ limits.atHead next
      · simp [late] at found
      · rw [ite_eq_right late] at found
        cases bad : M.accept n.key with
        | true =>
          obtain ⟨w,rebuilt,reached⟩ := rebuild_tracks_run M a parents (next+1) next (by omega) n read
          simp [bad,rebuilt] at found
          subst word
          simpa [Machine.accepts,reached] using bad
        | false =>
          simp only [bad,Bool.false_eq_true,ite_false] at found
          cases scanRan : scan M limits next n.key (letters n.key) 0 a with
          | ok after =>
            obtain ⟨_,p,s,_⟩ := scan_preserves_parents M limits next n (letters n.key) 0 a after
              read parents sync scanRan
            exact ih (next+1) after p s (by simpa only [scanRan] using found)
          | error stopped =>
            have noHit : stopped.reason = .found word := by simpa only [scanRan] using found
            rcases scan_failures M limits next n.key (letters n.key) 0 a stopped scanRan with t | c
            · cases t.symm.trans noHit
            · cases c.symm.trans noHit

def Inspected {S : Type} (M : Machine Scalar S) (letters : S → List Scalar)
    (arena : Arena S) (next : Nat) : Prop :=
  ∀ id entry, id < next → arena.nodes[id]? = some entry →
    M.accept entry.key = false ∧ ∀ c ∈ letters entry.key, M.step entry.key c ∈ arena.visited

theorem inspected_push {S : Type} (M : Machine Scalar S) (letters : S → List Scalar)
    (a b : Arena S) (next : Nat) (entry : Node S) (read : a.nodes[next]? = some entry)
    (past : Inspected M letters a next) (oldSync : Synchronized a) (newSync : Synchronized b)
    (extension : Extends a b) (rejected : M.accept entry.key = false)
    (expanded : ∀ c ∈ letters entry.key, M.step entry.key c ∈ b.visited) :
    Inspected M letters b (next+1) := by
  intro id node earlier stored
  by_cases precedes : id < next
  · obtain ⟨extra,shape⟩ := extension
    have within := precedes.trans (RustDerivativeSearch.Fifo.get_index_lt read)
    rw [shape,List.getElem?_append_left within] at stored
    obtain ⟨noHit,known⟩ := past id node precedes stored
    refine ⟨noHit,?_⟩
    intro c listed
    rw [newSync,shape,List.map_append]
    exact List.mem_append_left _ (oldSync ▸ known c listed)
  · have current : id = next := by omega
    subst id
    obtain rfl := Option.some.inj ((extends_read extension read).symm.trans stored)
    exact ⟨rejected,expanded⟩

theorem observed_exhaustion {S : Type} [DecidableEq S] (M : Machine Scalar S)
    (letters : S → List Scalar) (limits : SearchLimits) (fuel next : Nat) (a : Arena S)
    (parents : Parents M a) (sync : Synchronized a) (inspected : Inspected M letters a next)
    (finished : (drive M letters limits fuel next a).reason = .exhausted) :
    ∃ b, Extends a b ∧ Synchronized b ∧ Inspected M letters b b.nodes.length := by
  induction fuel generalizing next a with
  | zero => cases finished
  | succ gas ih =>
    rw [drive] at finished
    cases read : a.nodes[next]? with
    | none =>
      refine ⟨a,⟨[],by simp⟩,sync,?_⟩
      intro id entry within stored
      exact inspected id entry (within.trans_le (List.getElem?_eq_none_iff.mp read)) stored
    | some n =>
      rw [read] at finished
      dsimp only at finished
      by_cases late : limits.deadline ≤ limits.atHead next
      · simp [late] at finished
      · rw [ite_eq_right late] at finished
        cases bad : M.accept n.key with
        | true =>
          obtain ⟨w,rebuilt,_⟩ := rebuild_tracks_run M a parents (next+1) next (by omega) n read
          simp [bad,rebuilt] at finished
        | false =>
          simp only [bad,Bool.false_eq_true,ite_false] at finished
          cases scanRan : scan M limits next n.key (letters n.key) 0 a with
          | ok after =>
            obtain ⟨extension,p,s,expanded⟩ := scan_preserves_parents M limits next n (letters n.key) 0 a after
              read parents sync scanRan
            have checked := inspected_push M letters a after next n read inspected sync s extension bad expanded
            obtain ⟨b,extB,syncB,passed⟩ := ih (next+1) after p s checked
              (by simpa only [scanRan] using finished)
            exact ⟨b,extends_trans extension extB,syncB,passed⟩
          | error stopped =>
            have noHit : stopped.reason = .exhausted := by simpa only [scanRan] using finished
            rcases scan_failures M limits next n.key (letters n.key) 0 a stopped scanRan with t | c
            · cases t.symm.trans noHit
            · cases c.symm.trans noHit

theorem inspected_words_rejected {S : Type} (M : Machine Scalar S) (letters : S → List Scalar) (a : Arena S)
    (sync : Synchronized a) (complete : Inspected M letters a a.nodes.length) (key : S)
    (visited : key ∈ a.visited) (word : List Scalar) (fits : UsesColumns M letters key word) :
    M.accept (M.runFrom key word) = false := by
  induction word generalizing key with
  | nil =>
    obtain ⟨n,inArena,rfl⟩ := List.mem_map.mp (sync ▸ visited)
    obtain ⟨id,read⟩ := List.getElem?_of_mem inArena
    exact (complete id n (RustDerivativeSearch.Fifo.get_index_lt read) read).1
  | cons c rest ih =>
    obtain ⟨head,tail⟩ := fits
    obtain ⟨n,inArena,rfl⟩ := List.mem_map.mp (sync ▸ visited)
    obtain ⟨id,read⟩ := List.getElem?_of_mem inArena
    exact ih (M.step n.key c) ((complete id n (RustDerivativeSearch.Fifo.get_index_lt read) read).2 c head) tail

theorem exhausted_no_witness {S : Type} [DecidableEq S] (M : Machine Scalar S)
    (letters : S → List Scalar) (dead : S) (covers : Covers M dead letters)
    (rejects : M.accept dead = false) (absorbs : ∀ c, M.step dead c = dead)
    (limits : SearchLimits) (fuel : Nat) (finished : (runSearch M letters limits fuel).reason = .exhausted) :
    ∀ word, M.accepts word = false := by
  obtain ⟨a,extension,sync,complete⟩ := observed_exhaustion M letters limits fuel 0
    (initialArena M.start) (initial_parents M) rfl (fun _ _ h => False.elim (Nat.not_lt_zero _ h)) finished
  have starting : M.start ∈ a.visited := by
    have stored : a.nodes[0]? = some ⟨M.start,none⟩ := extends_read extension rfl
    rw [sync]
    exact List.mem_map_of_mem (List.mem_of_getElem? stored)
  intro word
  cases result : M.accepts word with
  | false => rfl
  | true =>
    obtain ⟨w,uses,ending,_⟩ := representative_witness M dead letters covers rejects absorbs
      M.start word result
    have rejected := inspected_words_rejected M letters a sync complete M.start starting w uses
    rw [ending] at rejected
    exact result.symm.trans rejected

abbrev Shortlex := @WordOrder.ShortlexLE Scalar _

def WordAt {S : Type} (a : Arena S) (id : Nat) (word : List Scalar) : Prop :=
  rebuild a (id+1) id = some word

theorem rebuild_extends {S : Type} {a b : Arena S} (extension : Extends a b)
    (fuel id : Nat) (word : List Scalar) (read : rebuild a fuel id = some word) :
    rebuild b fuel id = some word := by
  induction fuel generalizing id word with
  | zero => cases read
  | succ gas ih =>
    cases stored : a.nodes[id]? with
    | none => simp [rebuild,stored] at read
    | some n =>
      have after := extends_read extension stored
      cases incoming : n.parent with
      | none => simpa [rebuild,stored,after,incoming] using read
      | some p =>
        obtain ⟨parent,c⟩ := p
        have observed : (rebuild a gas parent).map (· ++ [c]) = some word := by
          simpa [rebuild,stored,incoming] using read
        obtain ⟨prior,old,rfl⟩ := Option.map_eq_some_iff.mp observed
        simp [rebuild,after,incoming,ih parent prior old]

theorem rebuild_more_fuel {S : Type} (a : Arena S) (gas fuel id : Nat) (within : gas ≤ fuel)
    (word : List Scalar) (ran : rebuild a gas id = some word) :
    rebuild a fuel id = some word := by
  induction gas generalizing fuel id word with
  | zero => cases ran
  | succ gas ih =>
    cases fuel with
    | zero => omega
    | succ extra =>
      cases stored : a.nodes[id]? with
      | none => simp [rebuild,stored] at ran
      | some n =>
        cases incoming : n.parent with
        | none => simpa [rebuild,stored,incoming] using ran
        | some p =>
          obtain ⟨parent,c⟩ := p
          have observed : (rebuild a gas parent).map (· ++ [c]) = some word := by
            simpa [rebuild,stored,incoming] using ran
          obtain ⟨prior,old,rfl⟩ := Option.map_eq_some_iff.mp observed
          simp [rebuild,stored,incoming,ih extra parent (by omega) prior old]

theorem child_word_at {S : Type} (a : Arena S) (id parent : Nat) (n : Node S)
    (read : a.nodes[id]? = some n) (prior : parent < id) (c : Scalar)
    (edge : n.parent = some (parent,c)) (word : List Scalar) (before : WordAt a parent word) :
    WordAt a id (word ++ [c]) := by
  have runs := rebuild_more_fuel a (parent+1) id parent (by omega) word before
  simp [WordAt,rebuild,read,edge,runs]

theorem word_at_runs {S : Type} (M : Machine Scalar S) (a : Arena S) (valid : Parents M a)
    (id : Nat) (n : Node S) (read : a.nodes[id]? = some n) (word : List Scalar) (written : WordAt a id word) :
    M.run word = n.key := by
  obtain ⟨w,computed,ran⟩ := rebuild_tracks_run M a valid (id+1) id (by omega) n read
  have same := Option.some.inj (computed.symm.trans written)
  exact same ▸ ran

def WordOrderOf {S : Type} (a : Arena S) : Prop :=
  ∀ i j w v, i ≤ j → WordAt a i w → WordAt a j v → Shortlex w v

def Generated {S : Type} (a : Arena S) (head : Nat) (pending : List Scalar) : Prop :=
  ∀ (id : Nat) (n : Node S) (parent : Nat) (c : Scalar), a.nodes[id]? = some n → n.parent = some (parent,c) →
    parent < head ∨ parent = head ∧ ∀ r ∈ pending, c.val ≤ r.val

private theorem lex_extend {w v : List Scalar} (before : List.Lex (· < ·) w v)
    (same : w.length = v.length) (a b : Scalar) :
    List.Lex (· < ·) (w ++ [a]) (v ++ [b]) := by
  induction before with
  | nil => simp at same
  | rel less => exact .rel less
  | cons earlier ih => exact .cons (ih (by simpa using same))

theorem ordered_children {w v : List Scalar} (order : Shortlex w v) (different : w ≠ v) (a b : Scalar) :
    Shortlex (w ++ [a]) (v ++ [b]) := by
  rcases order with shorter | ⟨same,lex⟩
  · exact Or.inl (by simpa using Nat.add_lt_add_right shorter 1)
  · exact Or.inr ⟨by simp [same],le_of_lt (lex_extend (lt_of_le_of_ne lex different) same a b)⟩

private theorem different_id_different_word {S : Type} (M : Machine Scalar S) (a : Arena S)
    (valid : Parents M a) (sync : Synchronized a) (unique : a.visited.Nodup)
    (i j : Nat) (left right : Node S) (different : i ≠ j) (readLeft : a.nodes[i]? = some left)
    (readRight : a.nodes[j]? = some right) (w v : List Scalar) (first : WordAt a i w)
    (second : WordAt a j v) : w ≠ v := by
  intro same
  subst v
  have equal := (word_at_runs M a valid i left readLeft w first).symm.trans
    (word_at_runs M a valid j right readRight w second)
  have fitting : i < a.visited.length := by
    rw [sync,List.length_map]
    exact RustDerivativeSearch.Fifo.get_index_lt readLeft
  have reads : a.visited[i]? = a.visited[j]? := by
    rw [sync,List.getElem?_map,List.getElem?_map,readLeft,readRight]
    exact congrArg some equal
  exact different (unique.eq_of_getElem?_eq fitting reads)

theorem old_words_before_child {S : Type} (M : Machine Scalar S) (a : Arena S)
    (parents : Parents M a) (sync : Synchronized a) (unique : a.visited.Nodup)
    (ordered : WordOrderOf a) (head : Nat) (origin : Node S) (headRead : a.nodes[head]? = some origin)
    (stem : List Scalar) (headWord : WordAt a head stem) (c : Scalar) (pending : List Scalar)
    (generated : Generated a head (c :: pending)) :
    ∀ id n, a.nodes[id]? = some n → ∀ w, WordAt a id w → Shortlex w (stem ++ [c]) := by
  intro id n stored w written
  rcases parents id n stored with ⟨root,_,_⟩ | ⟨parent,r,source,incoming,earlier,prior,step⟩
  · have finished : WordAt a id [] := by simp [WordAt,rebuild,stored,root]
    obtain rfl := Option.some.inj (written.symm.trans finished)
    exact WordOrder.nil_le _
  · obtain ⟨initial,initialRead,_⟩ := rebuild_tracks_run M a parents (parent+1) parent
      (by omega) source prior
    have earlierWord := child_word_at a id parent n stored earlier r incoming initial initialRead
    obtain rfl := Option.some.inj (written.symm.trans earlierWord)
    rcases generated id n parent r stored incoming with before | ⟨current,letters⟩
    · exact ordered_children (ordered parent head initial stem before.le initialRead headWord)
        (different_id_different_word M a parents sync unique parent head source origin before.ne
          prior headRead initial stem initialRead headWord) r c
    · subst parent
      obtain rfl := Option.some.inj (initialRead.symm.trans headWord)
      exact WordOrder.append (WordOrder.refl _) ((WordOrder.singleton_iff r c).mpr (letters c List.mem_cons_self))

theorem word_at_allocated {S : Type} (a : Arena S) (id : Nat) (word : List Scalar)
    (seen : WordAt a id word) : id < a.nodes.length := by
  cases found : a.nodes[id]? with
  | none => simp [WordAt,rebuild,found] at seen
  | some n => exact RustDerivativeSearch.Fifo.get_index_lt found

private theorem word_at_retained_reverse {S : Type} (M : Machine Scalar S) (a b : Arena S)
    (parents : Parents M a) (extension : Extends a b) (id : Nat) (word : List Scalar)
    (early : id < a.nodes.length) (written : WordAt b id word) : WordAt a id word := by
  have stored : a.nodes[id]? = some a.nodes[id] := List.getElem?_eq_getElem early
  obtain ⟨old,built,_⟩ := rebuild_tracks_run M a parents (id+1) id (by omega) _ stored
  have still := rebuild_extends extension (id+1) id old built
  exact Option.some.inj (still.symm.trans written) ▸ built

private theorem append_word_order {S : Type} (M : Machine Scalar S) (a b : Arena S) (head : Nat)
    (origin : Node S) (headRead : a.nodes[head]? = some origin) (stem : List Scalar)
    (word : WordAt a head stem) (c : Scalar) (valid : Parents M a)
    (oldOrder : WordOrderOf a)
    (lower : ∀ id n, a.nodes[id]? = some n → ∀ w, WordAt a id w → Shortlex w (stem ++ [c]))
    (shape : b.nodes = a.nodes ++ [⟨M.step origin.key c,some (head,c)⟩]) : WordOrderOf b := by
  have extension : Extends a b := ⟨_,shape⟩
  have newRead : b.nodes[a.nodes.length]? = some ⟨M.step origin.key c,some (head,c)⟩ := by
    rw [shape,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have newWord := child_word_at b a.nodes.length head _ newRead
    (RustDerivativeSearch.Fifo.get_index_lt headRead) c rfl stem
    (rebuild_extends extension _ _ _ word)
  intro i j w v ordered lw rv
  by_cases early : j < a.nodes.length
  · exact oldOrder i j w v ordered
      (word_at_retained_reverse M a b valid extension i w (ordered.trans_lt early) lw)
      (word_at_retained_reverse M a b valid extension j v early rv)
  · have within := word_at_allocated b j v rv
    rw [shape,List.length_append,List.length_singleton] at within
    have newest : j = a.nodes.length := by omega
    subst j
    obtain rfl := Option.some.inj (rv.symm.trans newWord)
    by_cases iEarly : i < a.nodes.length
    · exact lower i a.nodes[i] (List.getElem?_eq_getElem iEarly) w
        (word_at_retained_reverse M a b valid extension i w iEarly lw)
    · have iLast : i = a.nodes.length := by omega
      subst i
      obtain rfl := Option.some.inj (lw.symm.trans newWord)
      exact WordOrder.refl _

def ReachedBy {S : Type} (a : Arena S) (key : S) (bound : List Scalar) : Prop :=
  ∃ id n word, a.nodes[id]? = some n ∧ n.key = key ∧ WordAt a id word ∧ Shortlex word bound

theorem reached_by_retained {S : Type} {a b : Arena S} (extension : Extends a b) {key : S}
    {bound : List Scalar} (before : ReachedBy a key bound) : ReachedBy b key bound := by
  obtain ⟨id,n,w,stored,reaches,computed,ordered⟩ := before
  exact ⟨id,n,w,extends_read extension stored,reaches,rebuild_extends extension _ _ _ computed,ordered⟩

structure OrderState {S : Type} (M : Machine Scalar S) (a : Arena S)
    (head : Nat) (pending : List Scalar) : Prop where
  parents : Parents M a
  sync : Synchronized a
  unique : a.visited.Nodup
  words : WordOrderOf a
  generated : Generated a head pending

theorem scan_word_order {S : Type} [DecidableEq S] (M : Machine Scalar S)
    (limits : SearchLimits) (head : Nat) (origin : Node S) (stem : List Scalar)
    (pending : List Scalar) (i : Nat) (a b : Arena S)
    (read : a.nodes[head]? = some origin) (word : WordAt a head stem)
    (state : OrderState M a head pending) (sorted : pending.Pairwise (fun u v => u.val ≤ v.val))
    (ran : scan M limits head origin.key pending i a = .ok b) :
    Extends a b ∧ OrderState M b head [] ∧
      ∀ c ∈ pending, ReachedBy b (M.step origin.key c) (stem ++ [c]) := by
  induction pending generalizing i a with
  | nil =>
    obtain rfl := Except.ok.inj ran
    exact ⟨⟨[],by simp⟩,state,by simp⟩
  | cons c rest ih =>
    rw [scan] at ran
    by_cases late : limits.deadline ≤ limits.atEdge head i
    · simp [late] at ran
    · rw [ite_eq_right late] at ran
      dsimp only at ran
      have lower := old_words_before_child M a state.parents state.sync state.unique state.words
        head origin read stem word c rest state.generated
      have generation : Generated a head rest := by
        intro id node parent r read edge
        exact (state.generated id node parent r read edge).imp_right
          (fun ⟨old,sizes⟩ => ⟨old,fun x listed => sizes x (List.mem_cons_of_mem _ listed)⟩)
      have laterFirst := List.pairwise_cons.mp sorted
      by_cases seen : M.step origin.key c ∈ a.visited
      · rw [ite_eq_left seen] at ran
        let charged := {a with transitions := a.transitions + 1}
        have sameNodes : Extends a charged := ⟨[],by simp [charged]⟩
        have originalNodes : Extends charged a := ⟨[],by simp [charged]⟩
        have chargedOrder : WordOrderOf charged := fun l r x y order readL readR =>
          state.words l r x y order (rebuild_extends originalNodes _ _ _ readL)
            (rebuild_extends originalNodes _ _ _ readR)
        obtain ⟨extension,result,covered⟩ := ih (i+1) charged read (rebuild_extends sameNodes _ _ _ word)
          ⟨state.parents,state.sync,state.unique,chargedOrder,generation⟩ laterFirst.2 ran
        refine ⟨extension,result,?_⟩
        intro r listed
        rcases List.mem_cons.mp listed with same | tail
        · subst r
          rw [state.sync] at seen
          obtain ⟨n,member,reached⟩ := List.mem_map.mp seen
          obtain ⟨id,recorded⟩ := List.getElem?_of_mem member
          obtain ⟨prior,built,_⟩ := rebuild_tracks_run M a state.parents (id+1) id (by omega) n recorded
          exact reached_by_retained (extends_trans sameNodes extension)
            ⟨id,n,prior,recorded,reached,built,lower id n recorded prior built⟩
        · exact covered r tail
      · rw [ite_eq_right seen] at ran
        by_cases full : limits.cap ≤ a.nodes.length
        · simp [full] at ran
        · rw [ite_eq_right full] at ran
          let added : Node S := ⟨M.step origin.key c,some (head,c)⟩
          let after : Arena S := ⟨a.nodes ++ [added],a.visited ++ [added.key],a.transitions+1⟩
          have extension : Extends a after := ⟨_,rfl⟩
          have valid := append_parent M a head origin read state.parents c after rfl
          have exactKeys : Synchronized after := by
            have same := state.sync
            unfold Synchronized at same ⊢
            simp [after,same]
          have unique : after.visited.Nodup := by
            rw [show after.visited = a.visited ++ [added.key] from rfl,List.nodup_append]
            refine ⟨state.unique,by simp,?_⟩
            simp [added]
            intro key listed same
            exact seen (same ▸ listed)
          have ordered := append_word_order M a after head origin read stem word c state.parents state.words lower rfl
          have produced : Generated after head rest := by
            intro id node parent r stored incoming
            by_cases early : id < a.nodes.length
            · have old : a.nodes[id]? = some node := by
                simpa only [after,List.getElem?_append_left early] using stored
              exact generation id node parent r old incoming
            · have within := RustDerivativeSearch.Fifo.get_index_lt stored
              change id < (a.nodes ++ [added]).length at within
              rw [List.length_append,List.length_singleton] at within
              have last : id = a.nodes.length := by omega
              subst id
              have inserted : after.nodes[a.nodes.length]? = some added := by
                simp [after]
              obtain rfl := Option.some.inj (stored.symm.trans inserted)
              change some (head,c) = some (parent,r) at incoming
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj incoming)
              exact Or.inr ⟨rfl,laterFirst.1⟩
          have checked := OrderState.mk valid exactKeys unique ordered produced
          have headAfter := extends_read extension read
          have stemAfter : WordAt after head stem := rebuild_extends extension _ _ _ word
          obtain ⟨final,result,covered⟩ := ih (i+1) after headAfter stemAfter checked laterFirst.2 ran
          refine ⟨extends_trans extension final,result,?_⟩
          intro r listed
          rcases List.mem_cons.mp listed with same | tail
          · subst r
            have inserted : after.nodes[a.nodes.length]? = some added := by
              simp [after]
            have extended := child_word_at after a.nodes.length head added inserted
              (RustDerivativeSearch.Fifo.get_index_lt read) c rfl stem stemAfter
            exact reached_by_retained final ⟨_,added,stem ++ [c],inserted,rfl,extended,WordOrder.refl _⟩
          · exact covered r tail

def WitnessCoverage {S : Type} (M : Machine Scalar S) (letters : S → List Scalar)
    (a : Arena S) (next : Nat) : Prop :=
  ∀ id n w, id < next → a.nodes[id]? = some n → WordAt a id w →
    M.accept n.key = false ∧ ∀ c ∈ letters n.key, ReachedBy a (M.step n.key c) (w ++ [c])

theorem witness_coverage_step {S : Type} (M : Machine Scalar S) (letters : S → List Scalar)
    (a b : Arena S) (next : Nat) (origin : Node S) (stem : List Scalar)
    (parents : Parents M a) (read : a.nodes[next]? = some origin) (word : WordAt a next stem)
    (past : WitnessCoverage M letters a next) (extension : Extends a b) (miss : M.accept origin.key = false)
    (outgoing : ∀ c ∈ letters origin.key, ReachedBy b (M.step origin.key c) (stem ++ [c])) :
    WitnessCoverage M letters b (next+1) := by
  intro id n w earlier stored written
  have oldRange : id < a.nodes.length := by
    have := RustDerivativeSearch.Fifo.get_index_lt read
    omega
  have prior : a.nodes[id]? = some n := by
    obtain ⟨added,shape⟩ := extension
    simpa only [shape,List.getElem?_append_left oldRange] using stored
  have priorWord := word_at_retained_reverse M a b parents extension id w oldRange written
  by_cases before : id < next
  · obtain ⟨rejects,edges⟩ := past id n w before prior priorWord
    exact ⟨rejects,fun c listed => reached_by_retained extension (edges c listed)⟩
  · have same : id = next := by omega
    subst id
    obtain rfl := Option.some.inj (prior.symm.trans read)
    obtain rfl := Option.some.inj (priorWord.symm.trans word)
    exact ⟨miss,outgoing⟩

theorem uses_columns_append {S : Type} (M : Machine Scalar S) (letters : S → List Scalar)
    (start : S) (first second : List Scalar) :
    UsesColumns M letters start (first ++ second) ↔
      UsesColumns M letters start first ∧ UsesColumns M letters (M.runFrom start first) second := by
  induction first generalizing start with
  | nil => simp [UsesColumns]
  | cons a rest ih =>
    simp only [List.cons_append,UsesColumns,Machine.runFrom_cons,ih,and_assoc]

theorem earlier_words_have_representatives {S : Type} (M : Machine Scalar S)
    (letters : S → List Scalar) (a : Arena S) (head : Nat) (found : List Scalar)
    (order : WordOrderOf a) (coverage : WitnessCoverage M letters a head)
    (root : a.nodes[0]? = some ⟨M.start,none⟩) (actual : WordAt a head found)
    (candidate : List Scalar) (restricted : UsesColumns M letters M.start candidate)
    (earlier : Shortlex candidate found) : ReachedBy a (M.run candidate) candidate := by
  induction candidate using List.reverseRecOn with
  | nil =>
    exact ⟨0,⟨M.start,none⟩,[],root,rfl,by simp [WordAt,rebuild,root],WordOrder.refl _⟩
  | append_singleton stem c ih =>
    obtain ⟨prefixUses,letterUses⟩ := (uses_columns_append M letters M.start stem [c]).mp restricted
    have shorter : stem.length < found.length := by
      have enough := WordOrder.length_le earlier
      simp only [List.length_append,List.length_singleton] at enough
      omega
    obtain ⟨id,n,w,read,matched,built,atMost⟩ := ih prefixUses (Or.inl shorter)
    have before : id < head := by
      by_contra late
      have wide := WordOrder.length_le (order head id found w (Nat.le_of_not_gt late) actual built)
      have thin := WordOrder.length_le atMost
      omega
    have letter : c ∈ letters n.key := by
      rw [matched]
      exact letterUses.1
    obtain ⟨target,next,path,stored,reaches,written,ordered⟩ := (coverage id n w before read built).2 c letter
    have advance : M.run (stem ++ [c]) = M.step n.key c := by
      change M.runFrom M.start (stem ++ [c]) = M.step n.key c
      rw [Machine.runFrom_append]
      exact congrArg (M.step · c) matched.symm
    exact ⟨target,next,path,stored,reaches.trans advance.symm,written,
      WordOrder.trans ordered (WordOrder.append atMost (WordOrder.refl [c]))⟩

theorem witness_at_cut_is_minimum {S : Type} (M : Machine Scalar S) (letters : S → List Scalar)
    (dead : S) (covers : Covers M dead letters) (rejects : M.accept dead = false)
    (absorbs : ∀ c, M.step dead c = dead) (a : Arena S) (head : Nat) (found : List Scalar)
    (n : Node S) (read : a.nodes[head]? = some n) (parents : Parents M a)
    (order : WordOrderOf a) (coverage : WitnessCoverage M letters a head)
    (root : a.nodes[0]? = some ⟨M.start,none⟩)
    (built : WordAt a head found) (hit : M.accept n.key = true) :
    WordOrder.IsMinimum (targetLanguage M) found := by
  have nodeKey := word_at_runs M a parents head n read found built
  refine ⟨by change M.accept (M.run found) = true; rwa [nodeKey],?_⟩
  intro competing accepted
  by_contra notPrior
  have earlier := (WordOrder.total competing found).resolve_right notPrior
  obtain ⟨w,usable,ending,notLater⟩ := representative_witness M dead letters covers rejects absorbs
    M.start competing accepted
  obtain ⟨id,entry,path,stored,key,written,smaller⟩ :=
    earlier_words_have_representatives M letters a head found order coverage root built w usable
      (WordOrder.trans notLater earlier)
  have before : id < head := by
    by_contra late
    exact notPrior (WordOrder.trans (order head id found path (Nat.le_of_not_gt late) built written)
      (WordOrder.trans smaller notLater))
  have miss := (coverage id entry path before stored written).1
  change M.accept (M.runFrom M.start competing) = true at accepted
  rw [key,show M.run w = M.runFrom M.start w from rfl,ending,accepted] at miss
  cases miss

theorem observed_found_minimum {S : Type} [DecidableEq S] (M : Machine Scalar S)
    (letters : S → List Scalar) (dead : S) (covers : Covers M dead letters)
    (rejects : M.accept dead = false) (absorbs : ∀ c, M.step dead c = dead)
    (sorted : ∀ q, (letters q).Pairwise (fun u v => u.val ≤ v.val))
    (limits : SearchLimits) (fuel next : Nat) (a : Arena S) (word : List Scalar)
    (state : OrderState M a next []) (root : a.nodes[0]? = some ⟨M.start,none⟩)
    (beforeHead : ∀ (id : Nat) (n : Node S) (parent : Nat) (c : Scalar),
      a.nodes[id]? = some n → n.parent = some (parent,c) → parent < next)
    (coverage : WitnessCoverage M letters a next)
    (found : (drive M letters limits fuel next a).reason = .found word) :
    WordOrder.IsMinimum (targetLanguage M) word := by
  induction fuel generalizing a next with
  | zero => cases found
  | succ gas ih =>
    rw [drive] at found
    cases read : a.nodes[next]? with
    | none => simp [read] at found
    | some n =>
      rw [read] at found
      dsimp only at found
      by_cases late : limits.deadline ≤ limits.atHead next
      · simp [late] at found
      · rw [ite_eq_right late] at found
        obtain ⟨stored,computed,_⟩ := rebuild_tracks_run M a state.parents (next+1) next (by omega) n read
        cases bad : M.accept n.key with
        | true =>
          simp [bad,computed] at found
          subst word
          exact witness_at_cut_is_minimum M letters dead covers rejects absorbs a next stored n read
            state.parents state.words coverage root computed bad
        | false =>
          simp only [bad,Bool.false_eq_true,ite_false] at found
          cases scanRan : scan M limits next n.key (letters n.key) 0 a with
          | ok after =>
            have active : OrderState M a next (letters n.key) := {
              state with generated := fun id node parent c hre hpa => Or.inl (beforeHead id node parent c hre hpa) }
            obtain ⟨extension,checked,edges⟩ := scan_word_order M limits next n stored
              (letters n.key) 0 a after read computed active (sorted n.key) scanRan
            have nextBefore (id : Nat) (node : Node S) (parent : Nat) (c : Scalar)
                (hre : after.nodes[id]? = some node) (hpa : node.parent = some (parent,c)) : parent < next+1 := by
              rcases checked.generated id node parent c hre hpa with before | ⟨atHead,_⟩ <;> omega
            have nextState : OrderState M after (next+1) [] := {
              checked with generated := fun id node parent c hre hpa => Or.inl (nextBefore id node parent c hre hpa) }
            have nextCoverage := witness_coverage_step M letters a after next n stored
              state.parents read computed coverage extension bad edges
            exact ih (next+1) after nextState (extends_read extension root) nextBefore nextCoverage
              (by simpa only [scanRan] using found)
          | error stopped =>
            have noHit : stopped.reason = .found word := by simpa only [scanRan] using found
            rcases scan_failures M limits next n.key (letters n.key) 0 a stopped scanRan with t | c
            · cases t.symm.trans noHit
            · cases c.symm.trans noHit

theorem search_found_minimum {S : Type} [DecidableEq S] (M : Machine Scalar S)
    (letters : S → List Scalar) (dead : S) (covers : Covers M dead letters)
    (rejects : M.accept dead = false) (absorbs : ∀ c, M.step dead c = dead)
    (sorted : ∀ q, (letters q).Pairwise (fun u v => u.val ≤ v.val))
    (limits : SearchLimits) (fuel : Nat) (word : List Scalar)
    (found : (runSearch M letters limits fuel).reason = .found word) :
    WordOrder.IsMinimum (targetLanguage M) word := by
  have root : (initialArena M.start).nodes[0]? = some ⟨M.start,none⟩ := rfl
  have ordered : WordOrderOf (initialArena M.start) := by
    intro i j w v _ left right
    have one := word_at_allocated _ i w left
    have two := word_at_allocated _ j v right
    simp [initialArena] at one two
    subst i j
    obtain same := Option.some.inj (left.symm.trans right)
    subst v
    exact WordOrder.refl _
  have noParent (id : Nat) (n : Node S) (parent : Nat) (c : Scalar)
      (read : (initialArena M.start).nodes[id]? = some n) (incoming : n.parent = some (parent,c)) :
      parent < 0 := by
    have fitting := RustDerivativeSearch.Fifo.get_index_lt read
    simp [initialArena] at fitting
    subst id
    obtain rfl := Option.some.inj (root.symm.trans read)
    cases incoming
  exact observed_found_minimum M letters dead covers rejects absorbs sorted limits fuel 0
    (initialArena M.start) word
    ⟨initial_parents M,rfl,by simp [initialArena],ordered,fun i n p c read edge =>
      Or.inl (noParent i n p c read edge)⟩ root noParent
    (fun _ _ _ impossible => False.elim (Nat.not_lt_zero _ impossible)) found

structure SearchContract {S : Type} (M : Machine Scalar S) (result : Report S) : Prop where
  witness : ∀ word, result.reason = .found word → WordOrder.IsMinimum (targetLanguage M) word
  exhausted : result.reason = .exhausted → ∀ word, M.accepts word = false

theorem single_search_contract {n : Nat} (dfa : Rows n) (limits : SearchLimits) (fuel : Nat) :
    SearchContract dfa.machine (runSearch dfa.machine (singleLetters dfa) limits fuel) := by
  have reject : dfa.machine.accept 0 = false := dfa.zeroRejects
  exact ⟨search_found_minimum dfa.machine (singleLetters dfa) 0 (single_columns dfa) reject
      (reserved_zero_absorbs dfa) (fun q => RustDerivativeSearch.symbolic_sorted (rowLabels dfa q)) limits fuel,
    exhausted_no_witness dfa.machine (singleLetters dfa) 0 (single_columns dfa) reject
      (reserved_zero_absorbs dfa) limits fuel⟩

theorem product_search_contract {n m : Nat} (kind : ProductQuery) (left : Rows n) (right : Rows m)
    (limits : SearchLimits) (fuel : Nat) :
    SearchContract (productMachine kind left.machine right.machine)
      (runSearch (productMachine kind left.machine right.machine) (productLetters left right) limits fuel) := by
  let M := productMachine kind left.machine right.machine
  exact ⟨search_found_minimum M (productLetters left right) (0,0)
      (product_columns kind left right) (product_zero_rejects kind left right)
      (product_zero_absorbs kind left right) (fun k =>
        RustDerivativeSearch.symbolic_sorted (rowLabels left k.1 ++ rowLabels right k.2)) limits fuel,
    exhausted_no_witness M (productLetters left right) (0,0) (product_columns kind left right)
      (product_zero_rejects kind left right) (product_zero_absorbs kind left right) limits fuel⟩

theorem scan_with_resources {S : Type} [DecidableEq S] [Fintype S] (M : Machine Scalar S)
    (limits : SearchLimits) (head : Nat) (key : S) (pending : List Scalar) (pos : Nat) (a : Arena S)
    (capacity : Fintype.card S ≤ limits.cap) (time : ∀ i, limits.atEdge head i < limits.deadline)
    (sync : Synchronized a) (unique : a.visited.Nodup) :
    ∃ b, scan M limits head key pending pos a = .ok b ∧ Synchronized b ∧ b.visited.Nodup := by
  induction pending generalizing pos a with
  | nil => exact ⟨a,rfl,sync,unique⟩
  | cons c rest ih =>
    have early := not_le.mpr (time pos)
    by_cases seen : M.step key c ∈ a.visited
    · obtain ⟨b,advanced,synced,nodup⟩ := ih (pos+1) {a with transitions := a.transitions+1} sync unique
      exact ⟨b,by simpa [scan,early,seen] using advanced,synced,nodup⟩
    · have room : (a.visited ++ [M.step key c]).Nodup := by
        refine List.nodup_append.mpr ⟨unique,by simp,?_⟩
        simp
        intro v listed same
        exact seen (same ▸ listed)
      have length := room.length_le_card
      have measured : a.visited.length = a.nodes.length := by rw [sync,List.length_map]
      simp only [List.length_append,List.length_singleton,measured] at length
      have enough : ¬ limits.cap ≤ a.nodes.length := by omega
      let advanced : Arena S :=
        ⟨a.nodes ++ [⟨M.step key c,some (head,c)⟩],a.visited ++ [M.step key c],a.transitions+1⟩
      have exactKeys : Synchronized advanced := by
        unfold Synchronized at sync ⊢
        simp [advanced,sync]
      obtain ⟨b,ran,kept,nodup⟩ := ih (pos+1) advanced exactKeys room
      exact ⟨b,by simpa [scan,early,seen,enough,advanced] using ran,kept,nodup⟩

theorem run_with_resources {S : Type} [DecidableEq S] [Fintype S] (M : Machine Scalar S)
    (letters : S → List Scalar) (limits : SearchLimits) (capacity : Fintype.card S ≤ limits.cap)
    (onHead : ∀ id, limits.atHead id < limits.deadline)
    (onEdge : ∀ id edge, limits.atEdge id edge < limits.deadline)
    (fuel : Nat) (enough : Fintype.card S < fuel) :
    (∃ word, (runSearch M letters limits fuel).reason = .found word) ∨
      (runSearch M letters limits fuel).reason = .exhausted := by
  have go (steps : Nat) : ∀ (next : Nat) (a : Arena S), Fintype.card S < next + steps →
      next ≤ a.nodes.length → Parents M a → Synchronized a → a.visited.Nodup →
      (∃ word, (drive M letters limits steps next a).reason = .found word) ∨
        (drive M letters limits steps next a).reason = .exhausted := by
    induction steps with
    | zero =>
      intro next a limit pending _ same unique
      have bounded := unique.length_le_card
      rw [same,List.length_map] at bounded
      omega
    | succ more ih =>
      intro next a limit pending valid synced unique
      cases read : a.nodes[next]? with
      | none => exact Or.inr (by simp [drive,read])
      | some n =>
        have early := not_le.mpr (onHead next)
        cases hits : M.accept n.key with
        | true =>
          obtain ⟨word,rebuilt,_⟩ := rebuild_tracks_run M a valid (next+1) next (by omega) n read
          exact Or.inl ⟨word,by simp [drive,read,early,hits,rebuilt]⟩
        | false =>
          obtain ⟨b,ran,_,nodup⟩ := scan_with_resources M limits next n.key (letters n.key) 0 a
            capacity (onEdge next) synced unique
          obtain ⟨extension,parents,sync,_⟩ := scan_preserves_parents M limits next n (letters n.key) 0 a b
            read valid synced ran
          have readable := RustDerivativeSearch.Fifo.get_index_lt (extends_read extension read)
          exact by simpa [drive,read,early,hits,ran] using ih (next+1) b (by omega) readable parents sync nodup
  exact go fuel 0 (initialArena M.start) (by simpa using enough) (by simp [initialArena])
    (initial_parents M) rfl (by simp [initialArena])

theorem remapped_lookup (edges : List Edge) (rank : Nat → Nat) (zero : rank 0 = 0) (c : Scalar) :
    RustDeterminize.lookup (edges.map (fun e => {e with target := rank e.target})) c =
      rank (RustDeterminize.lookup edges c) := by
  induction edges with
  | nil => simpa [RustDeterminize.lookup] using zero.symm
  | cons e rest ih =>
    have lookup_cons (a : Edge) (tail : List Edge) :
        RustDeterminize.lookup (a :: tail) c =
          if a.range.Hits c then a.target else RustDeterminize.lookup tail c := by
      by_cases hit : a.range.Hits c <;> simp [RustDeterminize.lookup,hit]
    rw [List.map_cons,lookup_cons,lookup_cons]
    by_cases hit : e.range.Hits c <;> simp [hit,ih]

open RustMooreRefinement (CompleteColumns AcceptanceClasses KeepsAgreement
  representativeForClass firstRow first_row_matches representative_for_present_class
  canonical_quotient_keeps_dead_zero stable_step)

def maximumClass {n : Nat} (partition : Fin (n+1) → Nat) : Nat := Finset.univ.sup partition

theorem class_fits {n : Nat} (p : Fin (n+1) → Nat) (q : Fin (n+1)) :
    p q < maximumClass p + 1 :=
  Nat.lt_succ_of_le (Finset.le_sup (s := Finset.univ) (f := p) (Finset.mem_univ q))

def classTarget {n : Nat} (p : Fin (n+1) → Nat) (key : Nat) : Nat :=
  if valid : key < n+1 then p ⟨key,valid⟩ else p 0

theorem class_target_fits {n : Nat} (p : Fin (n+1) → Nat) (key : Nat) :
    classTarget p key < maximumClass p + 1 := by
  unfold classTarget
  split <;> exact class_fits _ _

def className {n : Nat} (p : Fin (n+1) → Nat) (q : Fin (n+1)) : Fin (maximumClass p + 1) :=
  ⟨p q,class_fits p q⟩

def copyEdges {n : Nat} (dfa : Rows n) (p : Fin (n+1) → Nat) (key : Nat) : List Edge :=
  (representativeForClass p key).elim [] fun q => (dfa.edges q).map
    (fun e => {e with target := classTarget p e.target})

def copyAccepting {n : Nat} (dfa : Rows n) (p : Fin (n+1) → Nat) (key : Nat) : Bool :=
  ((representativeForClass p key).map dfa.accepting).getD false

def copyQuotient {n : Nat} (dfa : Rows n) (p : Fin (n+1) → Nat) (letters : List Scalar)
    (fixed : RustMooreRefinement.round dfa.machine letters p = p) : Rows (maximumClass p) where
  edges i := copyEdges dfa p i.val
  accepting i := copyAccepting dfa p i.val
  start := className p dfa.start
  zeroEdges := by
    have ⟨_,zero,_,_⟩ := canonical_quotient_keeps_dead_zero dfa.machine letters p fixed
      dfa.zeroRejects (reserved_zero_absorbs dfa)
    simp [copyEdges,zero,dfa.zeroEdges]
  zeroRejects := by
    have ⟨_,zero,_,_⟩ := canonical_quotient_keeps_dead_zero dfa.machine letters p fixed
      dfa.zeroRejects (reserved_zero_absorbs dfa)
    simp [copyAccepting,zero,dfa.zeroRejects]
  stopsPositive i e member := by
    unfold copyEdges at member
    cases got : representativeForClass p i.val with
    | none => simp [got] at member
    | some q =>
      simp only [got,Option.elim_some] at member
      obtain ⟨old,found,rfl⟩ := List.mem_map.mp member
      exact dfa.stopsPositive q old found

theorem copy_rust_quotient_preserves {n : Nat} (dfa : Rows n) (letters : List Scalar)
    (p : Fin (n+1) → Nat) (columns : CompleteColumns dfa.machine letters)
    (outputs : AcceptanceClasses dfa.machine p)
    (fixed : RustMooreRefinement.round dfa.machine letters p = p) (word : List Scalar) :
    (copyQuotient dfa p letters fixed).machine.accepts word = dfa.machine.accepts word := by
  let out := copyQuotient dfa p letters fixed
  have ⟨zero,_,_,_⟩ := canonical_quotient_keeps_dead_zero dfa.machine letters p fixed
    dfa.zeroRejects (reserved_zero_absorbs dfa)
  have zeroTarget : classTarget p 0 = 0 := by simp [classTarget,zero]
  have class_step (q : Fin (n+1)) (c : Scalar) :
      p (dfa.machine.step q c) = classTarget p (RustDeterminize.lookup (dfa.edges q) c) := by
    simp only [Rows.machine,rangeMachine,classTarget]
    split <;> rfl
  let map : Machine.Hom dfa.machine out.machine := {
    map := className p
    start := rfl
    step := fun q c => by
      have chosen := representative_for_present_class p q
      have changeLookup : RustDeterminize.lookup (out.edges (className p q)) c =
          classTarget p (RustDeterminize.lookup (dfa.edges (firstRow p q)) c) := by
        change RustDeterminize.lookup (copyEdges dfa p (p q)) c = _
        simp only [copyEdges,chosen,Option.elim_some]
        exact remapped_lookup _ (classTarget p) zeroTarget c
      apply Fin.ext
      change p (dfa.machine.step q c) =
        (if h : RustDeterminize.lookup (out.edges (className p q)) c < maximumClass p+1
          then (⟨_,h⟩ : Fin (maximumClass p+1)) else 0).val
      rw [changeLookup,dite_eq_left (class_target_fits _ _)]
      change p (dfa.machine.step q c) = classTarget p (RustDeterminize.lookup (dfa.edges (firstRow p q)) c)
      rw [← class_step]
      exact (stable_step columns fixed _ _ (first_row_matches p q) c).symm
    accept := fun q => by
      change dfa.accepting q = copyAccepting dfa p (p q)
      simp only [copyAccepting,representative_for_present_class,Option.map_some,Option.getD_some]
      exact (outputs _ _ (first_row_matches p q)).symm }
  exact (map.accepts word).symm

abbrev MooreTiming := RustMooreRefinement.Timing

def minimizationLetters {n : Nat} (dfa : Rows n) : List Scalar :=
  RustDerivativeSearch.symbolic (RustMooreRefinement.allEdgeSets dfa.edges)

def minimize {n : Nat} (dfa : Rows n) (timing : MooreTiming) (fuel : Nat) :
    Except RustMooreRefinement.Stop ((size : Nat) × Rows size) :=
  match RustMooreRefinement.runMoore dfa.machine (minimizationLetters dfa) timing
      fuel 0 (RustMooreRefinement.initialPartition dfa.machine) with
  | .error reason => .error reason
  | .ok p =>
    if fixed : RustMooreRefinement.round dfa.machine (minimizationLetters dfa) p = p then
      .ok ⟨maximumClass p,copyQuotient dfa p (minimizationLetters dfa) fixed⟩
    else .error .fuel

theorem minimization_language {n : Nat} (dfa : Rows n) (timing : MooreTiming) (fuel : Nat)
    (result : (size : Nat) × Rows size) (ran : minimize dfa timing fuel = .ok result) :
    ∀ word, result.2.machine.accepts word = dfa.machine.accepts word := by
  unfold minimize at ran
  cases refineResult : RustMooreRefinement.runMoore dfa.machine (minimizationLetters dfa) timing
      fuel 0 (RustMooreRefinement.initialPartition dfa.machine) with
  | error reason => simp [refineResult] at ran
  | ok partition =>
    obtain ⟨outputs,_,fixed⟩ := RustMooreRefinement.run_sound dfa.machine (minimizationLetters dfa)
      timing fuel 0 _ partition (RustMooreRefinement.initial_outputs _) (RustMooreRefinement.initial_agree _) refineResult
    simp [refineResult,fixed] at ran
    subst result
    exact copy_rust_quotient_preserves dfa (minimizationLetters dfa) partition
      (RustMooreRefinement.actual_range_columns dfa.edges dfa.accepting dfa.start dfa.stopsPositive) outputs fixed

open RustDeterminize (Table TableSpec Labels Row)

structure TableRanges {S : Type} (table : Table S) : Prop where
  zero : table.rows[0]? = some RustDeterminize.emptyRow
  positive : ∀ row ∈ table.rows, ∀ edge ∈ row.edges, 0 < edge.range.stop

theorem active_cell_stop_positive (labels : List (List Interval)) (cell : RustDeterminize.Cell)
    (member : cell ∈ RustDeterminize.cells labels) : 0 < cell.stop := by
  have sorted : (RustDeterminize.Boundaries labels).Pairwise (· < ·) :=
    (Finset.sortedLT_sort _).pairwise
  have included := ((RustDeterminize.cell_source labels cell).mp member).1
  exact (Nat.zero_le _).trans_lt (RustAlphabetPartition.windows_sound _ sorted _ included).nonempty

theorem drive_preserves_ranges {S : Type} [DecidableEq S] (nfa : FinNFA Scalar S)
    (labels : Labels nfa) (limits : RustDeterminize.Limits) (fuel : Nat) (old final : Table S)
    (valid : TableSpec nfa limits.cap old) (ranges : TableRanges old)
    (ran : RustDeterminize.drive nfa labels.outgoing limits fuel old = .ok final) :
    TableRanges final := by
  induction fuel generalizing old final with
  | zero =>
    rw [RustDeterminize.drive] at ran
    cases atHead : old.keys[old.rows.length]? with
    | none =>
      simp [atHead] at ran
      exact ran ▸ ranges
    | some state =>
      by_cases late : limits.deadline ≤ limits.atHead old.rows.length <;> simp [atHead,late] at ran
  | succ gas ih =>
    rw [RustDeterminize.drive] at ran
    cases atHead : old.keys[old.rows.length]? with
    | none =>
      simp [atHead] at ran
      exact ran ▸ ranges
    | some state =>
      by_cases late : limits.deadline ≤ limits.atHead old.rows.length
      · simp [atHead,late] at ran
      · simp only [atHead,ite_eq_right late] at ran
        cases result : RustDeterminize.scan nfa limits old.rows.length state
            (RustDeterminize.cells (labels.outgoing state)) 0 old.keys with
        | error issue => simp [result] at ran
        | ok new =>
          obtain ⟨keys,edges⟩ := new
          have stored := RustDeterminize.scan_correct nfa limits _ state _ 0 _ keys edges
            valid.unique valid.dead valid.size result
          let newRow : Row S := ⟨state,nfa.acceptSet state,edges⟩
          let after : Table S := ⟨old.start,keys,old.rows ++ [newRow]⟩
          have wellFormed := RustDeterminize.extend_row nfa labels limits.cap old valid state atHead keys edges stored
          have positive : TableRanges after := by
            refine ⟨?_,?_⟩
            · have firstRowPresent := RustDerivativeSearch.Fifo.get_index_lt ranges.zero
              change (old.rows ++ [newRow])[0]? = some RustDeterminize.emptyRow
              rw [List.getElem?_append_left firstRowPresent]
              exact ranges.zero
            · intro row inTable edge onRow
              rcases List.mem_append.mp inTable with previous | added
              · exact ranges.positive row previous edge onRow
              · have exactlyRow : row = newRow := List.mem_singleton.mp added
                subst row
                exact active_cell_stop_positive _ edge.range (stored.steps edge onRow).1
          exact ih after final wellFormed positive (by simpa only [result] using ran)

def finiteTableRows {S : Type} {n : Nat} (t : Table S) (size : t.rows.length = n+1)
    (range : TableRanges t) (startBound : t.start < n+1) : Rows n where
  edges q := (t.rows[q.val]'(size.symm ▸ q.isLt)).edges
  accepting q := (t.rows[q.val]'(size.symm ▸ q.isLt)).accepting
  start := ⟨t.start,startBound⟩
  zeroEdges := by
    have atZero : t.rows[0]? = some (t.rows[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have same := Option.some.inj (atZero.symm.trans range.zero)
    exact congrArg Row.edges same
  zeroRejects := by
    have atZero : t.rows[0]? = some (t.rows[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have same := Option.some.inj (atZero.symm.trans range.zero)
    exact congrArg Row.accepting same
  stopsPositive q e h := range.positive _ (List.getElem_mem (size.symm ▸ q.isLt)) e h

theorem finite_table_image {S : Type} [DecidableEq S] {n : Nat} (nfa : FinNFA Scalar S)
    (t : Table S) (cap : Nat) (spec : TableSpec nfa cap t)
    (size : t.rows.length = n+1) (complete : t.rows.length = t.keys.length)
    (range : TableRanges t) (startBound : t.start < n+1) (word : List Scalar) :
    (finiteTableRows t size range startBound).machine.accepts word =
      (RustDeterminize.toMachine t).accepts word := by
  let numeric := finiteTableRows t size range startBound
  let view : Machine.Hom numeric.machine (RustDeterminize.toMachine t) := {
    map := Fin.val
    start := rfl
    step := fun q c => by
      have atRow : t.rows[q.val]? = some t.rows[q.val] := List.getElem?_eq_getElem (size.symm ▸ q.isLt)
      have target := (spec.row q.val _ atRow).2.2 c
      have within : RustDeterminize.lookup t.rows[q.val].edges c < n+1 :=
        (RustDerivativeSearch.Fifo.get_index_lt target).trans_le (le_of_eq (complete.symm.trans size))
      simp only [numeric,Rows.machine,rangeMachine,finiteTableRows,RustDeterminize.toMachine,atRow,
        Option.map_some,Option.getD_some,dite_eq_left within]
    accept := fun q => by
      have atRow : t.rows[q.val]? = some t.rows[q.val] := List.getElem?_eq_getElem (size.symm ▸ q.isLt)
      simp [numeric,Rows.machine,rangeMachine,finiteTableRows,RustDeterminize.toMachine,atRow] }
  exact view.accepts word

theorem initial_ranges {S : Type} [DecidableEq S] (nfa : FinNFA Scalar S) :
    TableRanges (RustDeterminize.initial nfa) := by
  constructor
  · by_cases empty : nfa.start = ∅ <;> simp [RustDeterminize.initial,empty]
  · intro row listed edge member
    have same : row = RustDeterminize.emptyRow := by
      by_cases empty : nfa.start = ∅ <;> simpa [RustDeterminize.initial,empty] using listed
    subst row
    simp [RustDeterminize.emptyRow] at member

theorem determinize_materializes {S : Type} [DecidableEq S] (nfa : FinNFA Scalar S)
    (labels : Labels nfa) (limits : RustDeterminize.Limits) (fuel : Nat) (t : Table S)
    (runs : RustDeterminize.determinize nfa labels.outgoing limits fuel = .ok t) :
    ∃ (n : Nat) (dfa : Rows n), n+1 = t.rows.length ∧ ∀ word, dfa.machine.accepts word = nfa.toMachine.accepts word := by
  have prior := RustDeterminize.initial_correct nfa limits.cap
  have range := initial_ranges nfa
  obtain ⟨spec,complete⟩ := RustDeterminize.drive_correct nfa labels limits fuel _ t prior runs
  have ranges := drive_preserves_ranges nfa labels limits fuel _ t prior range runs
  have nonempty : 0 < t.rows.length := RustDerivativeSearch.Fifo.get_index_lt ranges.zero
  let n := t.rows.length - 1
  have size : t.rows.length = n+1 := by omega
  have startBound := RustDerivativeSearch.Fifo.get_index_lt spec.start
  rw [← complete,size] at startBound
  refine ⟨n,finiteTableRows t size ranges startBound,size.symm,?_⟩
  intro word
  exact (finite_table_image nfa t limits.cap spec size complete ranges startBound word).trans
    (RustDeterminize.table_accepts nfa t limits.cap spec complete word)


def checkedTable {S : Type} [DecidableEq S] (nfa : FinNFA Scalar S)
    (labels : Labels nfa) (limits : RustDeterminize.Limits) (fuel : Nat) (t : Table S)
    (runs : RustDeterminize.determinize nfa labels.outgoing limits fuel = .ok t) : (size : Nat) × Rows size :=
  let prior := RustDeterminize.initial_correct nfa limits.cap
  let ranges := drive_preserves_ranges nfa labels limits fuel _ t prior (initial_ranges nfa) runs
  let n := t.rows.length - 1
  let size : t.rows.length = n+1 := by
    have nonempty := RustDerivativeSearch.Fifo.get_index_lt ranges.zero
    omega
  let startBound : t.start < n+1 := by
    obtain ⟨spec,complete⟩ := RustDeterminize.drive_correct nfa labels limits fuel _ t prior runs
    exact (RustDerivativeSearch.Fifo.get_index_lt spec.start).trans_le (le_of_eq (complete.symm.trans size))
  ⟨n,finiteTableRows t size ranges startBound⟩

theorem checked_table_language {S : Type} [DecidableEq S] (nfa : FinNFA Scalar S)
    (labels : Labels nfa) (limits : RustDeterminize.Limits) (fuel : Nat) (t : Table S)
    (runs : RustDeterminize.determinize nfa labels.outgoing limits fuel = .ok t) (w : List Scalar) :
    (checkedTable nfa labels limits fuel t runs).2.machine.accepts w = nfa.toMachine.accepts w := by
  obtain ⟨spec,complete⟩ := RustDeterminize.drive_correct nfa labels limits fuel _ t
    (RustDeterminize.initial_correct nfa limits.cap) runs
  have ranges := drive_preserves_ranges nfa labels limits fuel _ t
    (RustDeterminize.initial_correct nfa limits.cap) (initial_ranges nfa) runs
  have size : t.rows.length = (t.rows.length - 1)+1 := by
    have := RustDerivativeSearch.Fifo.get_index_lt ranges.zero
    omega
  dsimp only [checkedTable]
  exact (finite_table_image nfa t limits.cap spec size complete ranges _ w).trans
    (RustDeterminize.table_accepts nfa t limits.cap spec complete w)

def runDeterminize {S : Type} [DecidableEq S] (nfa : FinNFA Scalar S)
    (labels : Labels nfa) (limits : RustDeterminize.Limits) (fuel : Nat) :
    Except RustDeterminize.Stop ((size : Nat) × Rows size) :=
  match observed : RustDeterminize.determinize nfa labels.outgoing limits fuel with
  | .error issue => .error issue
  | .ok table => .ok (checkedTable nfa labels limits fuel table observed)

theorem executed_determinize_language {S : Type} [DecidableEq S] (nfa : FinNFA Scalar S)
    (labels : Labels nfa) (limits : RustDeterminize.Limits) (fuel : Nat) (dfa : (size : Nat) × Rows size)
    (observed : runDeterminize nfa labels limits fuel = .ok dfa) (w : List Scalar) :
    dfa.2.machine.accepts w = nfa.toMachine.accepts w := by
  unfold runDeterminize at observed
  split at observed
  · cases observed
  next table ran =>
    obtain rfl := Except.ok.inj observed
    exact checked_table_language nfa labels limits fuel table ran w

def sharedLetters {n m : Nat} (left : Rows n) (right : Rows m) : List Scalar :=
  RustDerivativeSearch.symbolic
    (RustMooreRefinement.allEdgeSets left.edges ++ RustMooreRefinement.allEdgeSets right.edges)

def equivalentShortcut {n m : Nat} (left : Rows n) (right : Rows m) : Bool :=
  let letters := sharedLetters left right
  let gas := max (n+1) (m+1)
  match RustDfaCanonical.canonicalForm left.machine letters gas,
      RustDfaCanonical.canonicalForm right.machine letters gas with
  | some a,some b => decide (a = b)
  | _,_ => false

theorem canonical_shortcut_sound {n m : Nat} (left : Rows n) (right : Rows m)
    (same : equivalentShortcut left right = true) : ∀ w, left.machine.accepts w = right.machine.accepts w := by
  let letters := sharedLetters left right
  let gas := max (n+1) (m+1)
  have shared : RustDfaCanonical.SharedAlphabet left.machine right.machine letters :=
    RustDfaCanonical.shared_range_alphabet left.edges right.edges left.accepting right.accepting
      left.start right.start left.stopsPositive right.stopsPositive
      left.zeroEdges right.zeroEdges left.zeroRejects right.zeroRejects
  unfold equivalentShortcut at same
  change (match RustDfaCanonical.canonicalForm left.machine letters gas,
    RustDfaCanonical.canonicalForm right.machine letters gas with
    | some a,some b => decide (a = b)
    | _,_ => false) = true at same
  split at same
  next a b ha hb =>
    obtain rfl := of_decide_eq_true same
    exact RustDfaCanonical.canonical_equality_implies_language left.machine right.machine letters
      shared gas gas a ha hb
  all_goals cases same

def binaryStop {n m : Nat} (kind : ProductQuery) (left : Rows n) (right : Rows m)
    (limits : SearchLimits) (fuel : Nat) : Stop :=
  if kind = .equivalence ∧ equivalentShortcut left right then .exhausted
  else (runSearch (productMachine kind left.machine right.machine) (productLetters left right) limits fuel).reason

def ValidStop {S : Type} (M : Machine Scalar S) (result : Stop) : Prop :=
  (∀ word, result = .found word → WordOrder.IsMinimum (targetLanguage M) word) ∧
  (result = .exhausted → ∀ word, M.accepts word = false)

theorem binary_stop_contract {n m : Nat} (kind : ProductQuery) (left : Rows n) (right : Rows m)
    (limits : SearchLimits) (fuel : Nat) :
    ValidStop (productMachine kind left.machine right.machine) (binaryStop kind left right limits fuel) := by
  unfold binaryStop
  split
  next takeShortcut =>
    obtain ⟨rfl,checked⟩ := takeShortcut
    have equal := canonical_shortcut_sound left right checked
    refine ⟨fun word impossible => Stop.noConfusion impossible,fun _ word => ?_⟩
    simp [product_accepts,ProductQuery.bad,equal word]
  next notShort =>
    have result := product_search_contract kind left right limits fuel
    exact ⟨result.witness,result.exhausted⟩

theorem valid_stop_transport {S T : Type} (dest : Machine Scalar S) (source : Machine Scalar T)
    (language : ∀ w, dest.accepts w = source.accepts w) (status : Stop)
    (valid : ValidStop dest status) : ValidStop source status := by
  refine ⟨fun word h => (original_witness_order source dest language word).mp (valid.1 word h),?_⟩
  intro done w
  rw [← language]
  exact valid.2 done w

structure SearchClock where
  subsetHead : Nat → Nat
  subsetCell : Nat → Nat → Nat
  mooreRound : Nat → Nat
  mooreRow : Nat → Nat → Nat

structure BackendLimits where
  cap : Nat
  deadline : Nat
  left : SearchClock
  right : SearchClock
  searchHead : Nat → Nat
  searchEdge : Nat → Nat → Nat

def BackendLimits.determinize (limits : BackendLimits) (clock : SearchClock) : RustDeterminize.Limits :=
  ⟨limits.cap,limits.deadline,clock.subsetHead,clock.subsetCell⟩

def BackendLimits.refine (limits : BackendLimits) (clock : SearchClock) : MooreTiming :=
  ⟨limits.deadline,clock.mooreRound,clock.mooreRow⟩

def BackendLimits.search (limits : BackendLimits) : SearchLimits :=
  ⟨limits.cap,limits.deadline,limits.searchHead,limits.searchEdge⟩

inductive PreparationStop where
  | leftSubset (issue : RustDeterminize.Stop)
  | rightSubset (issue : RustDeterminize.Stop)
  | leftMoore (issue : RustMooreRefinement.Stop)
  | rightMoore (issue : RustMooreRefinement.Stop)

def mooreFuel (rows : Nat) : Nat := rows * rows + 2

def analyzeBinary {S T : Type} [DecidableEq S] [DecidableEq T] (kind : ProductQuery)
    (left : FinNFA Scalar S) (right : FinNFA Scalar T) (leftLabels : Labels left) (rightLabels : Labels right)
    (limits : BackendLimits) (fuelLeft fuelRight searchFuel : Nat) : Except PreparationStop Stop :=
  match runDeterminize left leftLabels (limits.determinize limits.left) fuelLeft with
  | .error e => .error (.leftSubset e)
  | .ok l =>
    match runDeterminize right rightLabels (limits.determinize limits.right) fuelRight with
    | .error e => .error (.rightSubset e)
    | .ok r =>
      match minimize l.2 (limits.refine limits.left) (mooreFuel (l.1+1)) with
      | .error e => .error (.leftMoore e)
      | .ok lm =>
        match minimize r.2 (limits.refine limits.right) (mooreFuel (r.1+1)) with
        | .error e => .error (.rightMoore e)
        | .ok rm => .ok (binaryStop kind lm.2 rm.2 limits.search searchFuel)

def analyzeEmpty {S : Type} [DecidableEq S] (nfa : FinNFA Scalar S) (labels : Labels nfa)
    (limits : BackendLimits) (detFuel searchFuel : Nat) : Except PreparationStop Stop :=
  match runDeterminize nfa labels (limits.determinize limits.left) detFuel with
  | .error e => .error (.leftSubset e)
  | .ok dfa =>
    match minimize dfa.2 (limits.refine limits.left) (mooreFuel (dfa.1+1)) with
    | .error e => .error (.leftMoore e)
    | .ok result => .ok (runSearch result.2.machine (singleLetters result.2) limits.search searchFuel).reason

theorem backend_contract {S T : Type} [DecidableEq S] [DecidableEq T] (kind : ProductQuery)
    (left : FinNFA Scalar S) (right : FinNFA Scalar T)
    (leftLabels : Labels left) (rightLabels : Labels right) (limits : BackendLimits)
    (fuelLeft fuelRight searchFuel : Nat) (status : Stop)
    (ran : analyzeBinary kind left right leftLabels rightLabels limits fuelLeft fuelRight searchFuel = .ok status) :
    ValidStop (productMachine kind left.toMachine right.toMachine) status := by
  unfold analyzeBinary at ran
  split at ran
  · cases ran
  next a l =>
    split at ran
    · cases ran
    next b r =>
      split at ran
      · cases ran
      next leftMin lm =>
        split at ran
        · cases ran
        next rightMin rm =>
          obtain rfl := Except.ok.inj ran
          have leftLanguage (w : List Scalar) : leftMin.2.machine.accepts w = left.toMachine.accepts w :=
            (minimization_language a.2 _ _ leftMin lm w).trans
              (executed_determinize_language left leftLabels _ _ a l w)
          have rightLanguage (w : List Scalar) : rightMin.2.machine.accepts w = right.toMachine.accepts w :=
            (minimization_language b.2 _ _ rightMin rm w).trans
              (executed_determinize_language right rightLabels _ _ b r w)
          exact valid_stop_transport _ _
            (product_language_transport kind _ _ _ _ leftLanguage rightLanguage) _
            (binary_stop_contract kind leftMin.2 rightMin.2 limits.search searchFuel)

theorem empty_backend_contract {S : Type} [DecidableEq S] (nfa : FinNFA Scalar S)
    (labels : Labels nfa) (limits : BackendLimits) (detFuel searchFuel : Nat) (status : Stop)
    (ran : analyzeEmpty nfa labels limits detFuel searchFuel = .ok status) :
    ValidStop nfa.toMachine status := by
  unfold analyzeEmpty at ran
  split at ran
  · cases ran
  next d subset =>
    split at ran
    · cases ran
    next m refine =>
      obtain rfl := Except.ok.inj ran
      have result := single_search_contract m.2 limits.search searchFuel
      exact valid_stop_transport _ _ (fun w =>
        (minimization_language d.2 _ _ m refine w).trans
          (executed_determinize_language nfa labels _ _ d subset w)) _ ⟨result.witness,result.exhausted⟩

open RustNfaArena (Nfa NfaWF Resources interpret)
open RustAntichainInclusion (preparedMachine)
open RustPreparedNfa (packedStart_correct deltaOf_correct)

theorem prepared_nfa_language {rs : Resources} {nfa : Nfa} (valid : NfaWF rs nfa)
    (word : List Scalar) :
    (preparedMachine nfa).toMachine.accepts word = true ↔ word ∈ (interpret nfa valid).toMathlib.accepts := by
  let graph := (interpret nfa valid).toMathlib
  let machine := (preparedMachine nfa).toMachine
  have stepUnion (states : Finset (Fin nfa.states.length)) (c : Scalar) :
      (machine.step states c : Set (Fin nfa.states.length)) = graph.stepSet (↑states) c := by
    ext key
    change key ∈ (preparedMachine nfa).post states c ↔ key ∈ graph.stepSet (↑states) c
    rw [FinNFA.post,Finset.mem_biUnion,εNFA.mem_stepSet_iff]
    exact ⟨fun ⟨q,member,step⟩ => ⟨q,member,(deltaOf_correct valid c q key).mp step⟩,
      fun ⟨q,member,step⟩ => ⟨q,member,(deltaOf_correct valid c q key).mpr step⟩⟩
  have runs (w : List Scalar) : (machine.run w : Set (Fin nfa.states.length)) = graph.eval w := by
    induction w using List.reverseRecOn with
    | nil => ext key; exact packedStart_correct valid key
    | append_singleton initial c ih =>
      change (machine.runFrom machine.start (initial ++ [c]) : Set (Fin nfa.states.length)) = _
      rw [Machine.runFrom_append,εNFA.eval_append_singleton]
      change (machine.step (machine.run initial) c : Set (Fin nfa.states.length)) = _
      rw [stepUnion,ih]
  change (preparedMachine nfa).acceptSet (machine.run word) = true ↔ word ∈ graph.accepts
  have accepted : (preparedMachine nfa).acceptSet (machine.run word) = true ↔
      ∃ q ∈ machine.run word, (preparedMachine nfa).accept q = true := by
    unfold FinNFA.acceptSet
    exact ⟨@of_decide_eq_true _ Finset.decidableExistsAndFinsetCoe,
      @decide_eq_true _ Finset.decidableExistsAndFinsetCoe⟩
  rw [accepted]
  change (∃ key, key ∈ machine.run word ∧ (preparedMachine nfa).accept key = true) ↔
    ∃ key ∈ graph.accept, key ∈ graph.eval word
  have accepting (q : Fin nfa.states.length) :
      (preparedMachine nfa).accept q = true ↔ q ∈ graph.accept := by
    simp [preparedMachine,graph,interpret,FinENFA.toMathlib]
  constructor
  · rintro ⟨key,selected,yes⟩
    exact ⟨key,(accepting key).mp yes,(Set.ext_iff.mp (runs word) key).mp selected⟩
  · rintro ⟨key,yes,selected⟩
    exact ⟨key,(Set.ext_iff.mp (runs word) key).mpr selected,(accepting key).mpr yes⟩

def OriginalTarget : ProductQuery → Language Scalar → Language Scalar → Language Scalar
  | .overlap,left,right => {w | w ∈ left ∧ w ∈ right}
  | .inclusion,left,right => {w | w ∈ left ∧ w ∉ right}
  | .equivalence,left,right => {w | (w ∈ left ∧ w ∉ right) ∨ (w ∉ left ∧ w ∈ right)}

theorem backend_source_contract {rs rt : Resources} {left right : Nfa}
    (leftValid : NfaWF rs left) (rightValid : NfaWF rt right) (kind : ProductQuery)
    (limits : BackendLimits) (fuelLeft fuelRight searchFuel : Nat) (status : Stop)
    (ran : analyzeBinary kind (preparedMachine left) (preparedMachine right)
      (RustDeterminize.sourceLabelsFor leftValid) (RustDeterminize.sourceLabelsFor rightValid)
      limits fuelLeft fuelRight searchFuel = .ok status) :
    let language := OriginalTarget kind (interpret left leftValid).toMathlib.accepts
      (interpret right rightValid).toMathlib.accepts
    (∀ word, status = .found word → WordOrder.IsMinimum language word) ∧
    (status = .exhausted → ∀ word, word ∉ language) := by
  let M := productMachine kind (preparedMachine left).toMachine (preparedMachine right).toMachine
  have checked := backend_contract kind _ _ _ _ limits fuelLeft fuelRight searchFuel status ran
  have language : targetLanguage M =
      OriginalTarget kind (interpret left leftValid).toMathlib.accepts
        (interpret right rightValid).toMathlib.accepts := by
    ext word
    have first := prepared_nfa_language leftValid word
    have second := prepared_nfa_language rightValid word
    cases kind with
    | overlap =>
      change M.accepts word = true ↔
        word ∈ (interpret left leftValid).toMathlib.accepts ∧ word ∈ (interpret right rightValid).toMathlib.accepts
      simp only [M,product_accepts,ProductQuery.bad,Bool.and_eq_true,first,second]
    | inclusion =>
      change M.accepts word = true ↔
        word ∈ (interpret left leftValid).toMathlib.accepts ∧ word ∉ (interpret right rightValid).toMathlib.accepts
      simp only [M,product_accepts,ProductQuery.bad,← first,← second]
      cases (preparedMachine left).toMachine.accepts word <;>
        cases (preparedMachine right).toMachine.accepts word <;> decide
    | equivalence =>
      change M.accepts word = true ↔
        (word ∈ (interpret left leftValid).toMathlib.accepts ∧ word ∉ (interpret right rightValid).toMathlib.accepts) ∨
        (word ∉ (interpret left leftValid).toMathlib.accepts ∧ word ∈ (interpret right rightValid).toMathlib.accepts)
      simp only [M,product_accepts,ProductQuery.bad,← first,← second]
      cases (preparedMachine left).toMachine.accepts word <;>
        cases (preparedMachine right).toMachine.accepts word <;> decide
  rw [← language]
  exact ⟨checked.1,fun finished w present => by
    have declines := checked.2 finished w
    change M.accepts w = true at present
    rw [present] at declines
    cases declines⟩

theorem empty_source_contract {rs : Resources} {nfa : Nfa} (valid : NfaWF rs nfa)
    (limits : BackendLimits) (detFuel searchFuel : Nat) (status : Stop)
    (ran : analyzeEmpty (preparedMachine nfa) (RustDeterminize.sourceLabelsFor valid) limits detFuel
      searchFuel = .ok status) :
    (∀ word, status = .found word → WordOrder.IsMinimum (interpret nfa valid).toMathlib.accepts word) ∧
    (status = .exhausted → ∀ word, word ∉ (interpret nfa valid).toMathlib.accepts) := by
  have checked := empty_backend_contract _ _ limits detFuel searchFuel status ran
  have language : targetLanguage (preparedMachine nfa).toMachine = (interpret nfa valid).toMathlib.accepts := by
    ext w
    exact prepared_nfa_language valid w
  rw [← language]
  exact ⟨checked.1,fun finished w present => by
    have declines := checked.2 finished w
    change (preparedMachine nfa).toMachine.accepts w = true at present
    rw [present] at declines
    cases declines⟩

/-- The minimized backend uses the inherited full-match routine on the
original NFA. The DFA construction budget belongs to relation queries. -/
theorem delegated_match_contract {rs : Resources} {nfa : Nfa} (valid : NfaWF rs nfa)
    (cap : Nat) (adequate : nfa.states.length ≤ cap) (input : List Scalar) :
    ∃ answer, RustNfaStep.«matches» nfa cap input = some answer ∧
      (answer = true ↔ input ∈ (interpret nfa valid).toMathlib.accepts) :=
  RustNfaStep.matches_correct valid cap adequate input

theorem compiled_backend_language (kind : ProductQuery) (resources : Resources) (left right : RustAstAdapter.Expr)
    (leftOK : RustNfaCompile.SourceAdmissible resources.wordMax left)
    (rightOK : RustNfaCompile.SourceAdmissible resources.wordMax right)
    (leftSpace : RustNfaCompile.BuildEnvelope resources [] left)
    (rightSpace : RustNfaCompile.BuildEnvelope resources [] right) :
    ∃ a b, RustNfaBackend.compile resources left = some a ∧
      RustNfaBackend.compile resources right = some b ∧
      ∀ limits fuelLeft fuelRight searchFuel status,
        analyzeBinary kind (preparedMachine a.nfa) (preparedMachine b.nfa)
          (RustDeterminize.sourceLabelsFor a.side.wellFormed) (RustDeterminize.sourceLabelsFor b.side.wellFormed)
          limits fuelLeft fuelRight searchFuel = .ok status →
        (∀ w, status = .found w → WordOrder.IsMinimum (OriginalTarget kind left.denote right.denote) w) ∧
        (status = .exhausted → ∀ w, w ∉ OriginalTarget kind left.denote right.denote) := by
  obtain ⟨a,ra,leftLanguage⟩ := RustNfaBackend.compile_admitted resources left leftOK leftSpace
  obtain ⟨b,rb,rightLanguage⟩ := RustNfaBackend.compile_admitted resources right rightOK rightSpace
  refine ⟨a,b,ra,rb,?_⟩
  intro limits fuelLeft fuelRight searchFuel status observed
  have result := backend_source_contract a.side.wellFormed b.side.wellFormed kind limits
    fuelLeft fuelRight searchFuel status observed
  have leftExact : (interpret a.nfa a.side.wellFormed).toMathlib.accepts = left.denote := by
    ext w
    exact leftLanguage w
  have rightExact : (interpret b.nfa b.side.wellFormed).toMathlib.accepts = right.denote := by
    ext w
    exact rightLanguage w
  dsimp only at result
  rwa [leftExact,rightExact] at result

def Definitive (status : Stop) : Prop := (∃ word, status = .found word) ∨ status = .exhausted

theorem binary_resources {n m : Nat} (kind : ProductQuery) (left : Rows n) (right : Rows m)
    (limits : SearchLimits) (fuel : Nat)
    (capacity : (n+1)*(m+1) ≤ limits.cap) (available : (n+1)*(m+1) < fuel)
    (headReady : ∀ id, limits.atHead id < limits.deadline)
    (edgeReady : ∀ id step, limits.atEdge id step < limits.deadline) :
    Definitive (binaryStop kind left right limits fuel) := by
  unfold binaryStop
  split
  · exact Or.inr rfl
  · exact run_with_resources (productMachine kind left.machine right.machine)
      (productLetters left right) limits (by simpa using capacity) headReady edgeReady fuel
      (by simpa using available)

theorem minimize_resources {n : Nat} (dfa : Rows n) (timing : MooreTiming)
    (time : ∀ i, RustMooreRefinement.timedOut timing i (n+1) = false) :
    ∃ result, minimize dfa timing (mooreFuel (n+1)) = .ok result := by
  obtain ⟨p,ran⟩ := RustMooreRefinement.sufficient_moore_rounds dfa.machine (minimizationLetters dfa) timing time
  obtain ⟨_,_,fixed⟩ := RustMooreRefinement.run_sound dfa.machine (minimizationLetters dfa) timing
    (mooreFuel (n+1)) 0 _ p (RustMooreRefinement.initial_outputs _) (RustMooreRefinement.initial_agree _) ran
  exact ⟨⟨maximumClass p,copyQuotient dfa p (minimizationLetters dfa) fixed⟩,by simp [minimize,mooreFuel,ran,fixed]⟩

theorem determinize_resources {S : Type} [DecidableEq S] [Fintype S] (nfa : FinNFA Scalar S)
    (labels : Labels nfa) (limits : RustDeterminize.Limits) (fuel : Nat)
    (space : Fintype.card (Finset S) ≤ limits.cap) (enough : Fintype.card (Finset S) ≤ fuel)
    (time : RustDeterminize.EnoughTime (σ := S) limits) :
    ∃ result, runDeterminize nfa labels limits fuel = .ok result := by
  obtain ⟨table,ran⟩ := RustDeterminize.determinize_has_resources nfa labels limits fuel space enough time
  refine ⟨checkedTable nfa labels limits fuel table ran,?_⟩
  unfold runDeterminize
  split
  · rename_i issue computed
    rw [ran] at computed
    cases computed
  next result computed =>
    obtain rfl := Except.ok.inj (computed.symm.trans ran)
    rfl

theorem binary_pipeline_resources {S T : Type} [DecidableEq S] [DecidableEq T] [Fintype S] [Fintype T]
    (kind : ProductQuery) (left : FinNFA Scalar S) (right : FinNFA Scalar T)
    (leftLabels : Labels left) (rightLabels : Labels right) (limits : BackendLimits)
    (fuelLeft fuelRight fuelSearch : Nat)
    (leftSpace : Fintype.card (Finset S) ≤ limits.cap)
    (rightSpace : Fintype.card (Finset T) ≤ limits.cap)
    (leftFuel : Fintype.card (Finset S) ≤ fuelLeft)
    (rightFuel : Fintype.card (Finset T) ≤ fuelRight)
    (leftTime : RustDeterminize.EnoughTime (σ := S) (limits.determinize limits.left))
    (rightTime : RustDeterminize.EnoughTime (σ := T) (limits.determinize limits.right))
    (leftMoore : ∀ i n, RustMooreRefinement.timedOut (limits.refine limits.left) i n = false)
    (rightMoore : ∀ i n, RustMooreRefinement.timedOut (limits.refine limits.right) i n = false)
    (searchHead : ∀ id, limits.searchHead id < limits.deadline)
    (searchEdge : ∀ id edge, limits.searchEdge id edge < limits.deadline)
    (searchBudget : ∀ l r lm rm,
      runDeterminize left leftLabels (limits.determinize limits.left) fuelLeft = .ok l →
      runDeterminize right rightLabels (limits.determinize limits.right) fuelRight = .ok r →
      minimize l.2 (limits.refine limits.left) (mooreFuel (l.1+1)) = .ok lm →
      minimize r.2 (limits.refine limits.right) (mooreFuel (r.1+1)) = .ok rm →
      (lm.1+1)*(rm.1+1) ≤ limits.cap ∧ (lm.1+1)*(rm.1+1) < fuelSearch) :
    ∃ status, analyzeBinary kind left right leftLabels rightLabels limits fuelLeft fuelRight fuelSearch = .ok status ∧
      Definitive status := by
  obtain ⟨l,loadedL⟩ := determinize_resources left leftLabels (limits.determinize limits.left) fuelLeft
    leftSpace leftFuel leftTime
  obtain ⟨r,loadedR⟩ := determinize_resources right rightLabels (limits.determinize limits.right) fuelRight
    rightSpace rightFuel rightTime
  obtain ⟨lm,refinedL⟩ := minimize_resources l.2 (limits.refine limits.left) (fun i => leftMoore i _)
  obtain ⟨rm,refinedR⟩ := minimize_resources r.2 (limits.refine limits.right) (fun i => rightMoore i _)
  have ⟨space,fuel⟩ := searchBudget l r lm rm loadedL loadedR refinedL refinedR
  exact ⟨_,by simp [analyzeBinary,loadedL,loadedR,refinedL,refinedR],
    binary_resources kind lm.2 rm.2 limits.search fuelSearch space fuel searchHead searchEdge⟩

end RegexRel.RustMinimizedBackend
