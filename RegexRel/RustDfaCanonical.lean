module

public import RegexRel.ReachableMinimization
public import RegexRel.RustMooreRefinement

@[expose] public section

namespace RegexRel.RustDfaCanonical

variable {A S T : Type}

/-- Both machines use the same source representative list. Outside its live
regions every row reaches the corresponding rejecting sink. -/
structure SharedAlphabet (left : Machine A S) (right : Machine A T)
    (letters : List A) where
  leftDead : S
  rightDead : T
  leftReject : left.accept leftDead = false
  rightReject : right.accept rightDead = false
  leftSink : ∀ c, left.step leftDead c = leftDead
  rightSink : ∀ c, right.step rightDead c = rightDead
  columns : ∀ c,
    (∃ r ∈ letters, (∀ s, left.step s c = left.step s r) ∧
      (∀ t, right.step t c = right.step t r)) ∨
    ((∀ s, left.step s c = leftDead) ∧ (∀ t, right.step t c = rightDead))

def Over (letters : List A) (word : List A) : Prop := ∀ c ∈ word, c ∈ letters

theorem sink_run (M : Machine A S) (sink : S) (absorbs : ∀ c, M.step sink c = sink)
    (word : List A) : M.runFrom sink word = sink := by
  induction word with
  | nil => rfl
  | cons c rest ih => simpa only [Machine.runFrom_cons,absorbs c] using ih

theorem representative_words_suffice (left : Machine A S) (right : Machine A T)
    (letters : List A) (shared : SharedAlphabet left right letters) (s : S) (t : T)
    (restricted : ∀ word, Over letters word →
      left.accept (left.runFrom s word) = right.accept (right.runFrom t word)) :
    ∀ word, left.accept (left.runFrom s word) = right.accept (right.runFrom t word) := by
  intro word
  induction word generalizing s t with
  | nil => exact restricted [] (by simp [Over])
  | cons c rest ih =>
    rcases shared.columns c with ⟨r,live,leftStep,rightStep⟩ | ⟨leftSink,rightSink⟩
    · simp only [Machine.runFrom_cons,leftStep s,rightStep t]
      apply ih
      intro w hw
      exact restricted (r :: w) (fun char member => (List.mem_cons.mp member).elim
        (fun equal => equal.symm ▸ live) (hw char))
    · simp [leftSink,rightSink,Machine.runFrom_cons,
        sink_run left _ shared.leftSink,sink_run right _ shared.rightSink,
        shared.leftReject,shared.rightReject]

def LiveReach (M : Machine A S) (letters : List A) (state : S) : Prop :=
  ∃ word, Over letters word ∧ M.run word = state

theorem live_reach_closed (M : Machine A S) (letters : List A) {state : S}
    (reached : LiveReach M letters state) (c : A) (active : c ∈ letters) :
    LiveReach M letters (M.step state c) := by
  obtain ⟨first,over,rfl⟩ := reached
  refine ⟨first ++ [c],?_,?_⟩
  · intro char member
    exact (List.mem_append.mp member).elim (over char)
      (fun last => (List.mem_singleton.mp last).symm ▸ active)
  · exact Machine.runFrom_append M M.start first [c]

def MinimalOn (M : Machine A S) (letters : List A) : Prop :=
  ∀ s t, LiveReach M letters s → LiveReach M letters t →
    (∀ words, Over letters words → M.accept (M.runFrom s words) = M.accept (M.runFrom t words)) →
    s = t

theorem minimal_completed_recognizer (M : Machine A S) (letters : List A)
    (self : SharedAlphabet M M letters)
    (minimal : ∀ s t, Moore.AgreeFrom M s t → s = t) :
    MinimalOn M letters :=
  fun s t _ _ restricted => minimal s t (representative_words_suffice M M letters self s t restricted)

/-- Reading the same representative word picks a corresponding pair of
source states. This relation uses the exact live-reachable domain. -/
def Corresponds (left : Machine A S) (right : Machine A T) (letters : List A) (s : S) (t : T) : Prop :=
  ∃ word, Over letters word ∧ left.run word = s ∧ right.run word = t

theorem corresponding_outputs (left : Machine A S) (right : Machine A T) (letters : List A)
    (language : ∀ word, Over letters word → left.accepts word = right.accepts word)
    (s : S) (t : T) (matched : Corresponds left right letters s t) :
    left.accept s = right.accept t := by
  obtain ⟨word,over,leftTrace,rightTrace⟩ := matched
  have same := language word over
  unfold Machine.accepts at same
  rwa [leftTrace,rightTrace] at same

theorem corresponding_steps (left : Machine A S) (right : Machine A T) (letters : List A)
    (s : S) (t : T) (matched : Corresponds left right letters s t)
    (c : A) (active : c ∈ letters) :
    Corresponds left right letters (left.step s c) (right.step t c) := by
  obtain ⟨word,over,ls,rs⟩ := matched
  refine ⟨word ++ [c],?_,?_,?_⟩
  · intro x h
    exact (List.mem_append.mp h).elim (over x) (fun h => (List.mem_singleton.mp h).symm ▸ active)
  · change left.runFrom left.start (word ++ [c]) = _
    rw [Machine.runFrom_append]
    exact congrArg (left.step · c) ls
  · change right.runFrom right.start (word ++ [c]) = _
    rw [Machine.runFrom_append]
    exact congrArg (right.step · c) rs

theorem corresponding_right_unique (left : Machine A S) (right : Machine A T) (letters : List A)
    (rightMinimal : MinimalOn right letters)
    (language : ∀ word, Over letters word → left.accepts word = right.accepts word)
    {s : S} {first second : T}
    (a : Corresponds left right letters s first) (b : Corresponds left right letters s second) :
    first = second := by
  obtain ⟨u,hu,lu,ru⟩ := a
  obtain ⟨v,hv,lv,rv⟩ := b
  apply rightMinimal first second ⟨u,hu,ru⟩ ⟨v,hv,rv⟩
  intro w hw
  have uw : Over letters (u ++ w) := fun x hx => (List.mem_append.mp hx).elim (hu x) (hw x)
  have vw : Over letters (v ++ w) := fun x hx => (List.mem_append.mp hx).elim (hv x) (hw x)
  have joinedRight : right.accepts (u ++ w) = right.accept (right.runFrom first w) := by
    unfold Machine.accepts Machine.run
    rw [Machine.runFrom_append,show right.runFrom right.start u = first from ru]
  have otherRight : right.accepts (v ++ w) = right.accept (right.runFrom second w) := by
    unfold Machine.accepts Machine.run
    rw [Machine.runFrom_append,show right.runFrom right.start v = second from rv]
  have sameLeft : left.accepts (u ++ w) = left.accepts (v ++ w) := by
    unfold Machine.accepts Machine.run
    rw [Machine.runFrom_append,Machine.runFrom_append,
      show left.runFrom left.start u = s from lu,show left.runFrom left.start v = s from lv]
  exact joinedRight.symm.trans ((language (u ++ w) uw).symm.trans
    (sameLeft.trans ((language (v ++ w) vw).trans otherRight)))

theorem corresponding_left_unique (left : Machine A S) (right : Machine A T) (letters : List A)
    (leftMinimal : MinimalOn left letters)
    (language : ∀ word, Over letters word → left.accepts word = right.accepts word)
    {first second : S} {t : T}
    (a : Corresponds left right letters first t) (b : Corresponds left right letters second t) :
    first = second :=
  corresponding_right_unique right left letters leftMinimal (fun word over => (language word over).symm)
    (by obtain ⟨word,over,ls,rs⟩ := a; exact ⟨word,over,rs,ls⟩)
    (by obtain ⟨word,over,ls,rs⟩ := b; exact ⟨word,over,rs,ls⟩)

section NumericBFS

variable [DecidableEq S]

def addIfNew (order : List S) (key : S) : List S :=
  if key ∈ order then order else order ++ [key]

theorem add_if_new_prefix (order : List S) (key : S) : order <+: addIfNew order key := by
  unfold addIfNew
  split
  · exact ⟨[],by simp⟩
  · exact ⟨[key],rfl⟩

theorem add_if_new_members (order : List S) (key q : S) :
    q ∈ addIfNew order key ↔ q ∈ order ∨ q = key := by
  by_cases known : key ∈ order
  · simp only [addIfNew,ite_eq_left known]
    exact ⟨Or.inl,fun h => h.elim id (fun same => same.symm ▸ known)⟩
  · simp [addIfNew,known]

theorem add_if_new_unique (order : List S) (key : S) (unique : order.Nodup) :
    (addIfNew order key).Nodup := by
  by_cases present : key ∈ order
  · simpa [addIfNew,present] using unique
  · simp only [addIfNew,ite_eq_right present]
    exact List.nodup_append.mpr ⟨unique,List.nodup_singleton _,
      fun a ha b hb same => present ((List.mem_singleton.mp hb) ▸ same ▸ ha)⟩

def discover (M : Machine A S) (parent : S) : List A → List S → List S
  | [], order => order
  | c :: tail, order => discover M parent tail (addIfNew order (M.step parent c))

theorem discover_prefix (M : Machine A S) (parent : S) (alphabet : List A) (order : List S) :
    order <+: discover M parent alphabet order := by
  induction alphabet generalizing order with
  | nil => exact ⟨[],by simp [discover]⟩
  | cons c tail ih => exact (add_if_new_prefix order _).trans (ih _)

theorem discover_exact (M : Machine A S) (parent : S) (alphabet : List A) (order : List S) (q : S) :
    q ∈ discover M parent alphabet order ↔ q ∈ order ∨ ∃ c ∈ alphabet, M.step parent c = q := by
  induction alphabet generalizing order with
  | nil => simp [discover]
  | cons c tail ih =>
    rw [discover,ih,add_if_new_members]
    constructor
    · rintro ((known | fresh) | ⟨l,lr,equal⟩)
      · exact Or.inl known
      · exact Or.inr ⟨c,List.mem_cons_self,fresh.symm⟩
      · exact Or.inr ⟨l,List.mem_cons_of_mem _ lr,equal⟩
    · rintro (known | ⟨l,lr,equal⟩)
      · exact Or.inl (Or.inl known)
      · rcases List.mem_cons.mp lr with rfl | more
        · exact Or.inl (Or.inr equal.symm)
        · exact Or.inr ⟨l,more,equal⟩

theorem discover_unique (M : Machine A S) (parent : S) (alphabet : List A) (order : List S)
    (nodup : order.Nodup) : (discover M parent alphabet order).Nodup := by
  induction alphabet generalizing order with
  | nil => exact nodup
  | cons c rest ih => exact ih _ (add_if_new_unique order _ nodup)

/-- The queue cursor is the number of scanned rows. Appending a newly found
numeric state makes it the final pending row. -/
def bfs (M : Machine A S) (letters : List A) : Nat → Nat → List S → Option (List S)
  | 0,id,order => if order[id]?.isNone then some order else none
  | gas+1,id,order =>
    match order[id]? with
    | none => some order
    | some parent => bfs M letters gas (id+1) (discover M parent letters order)

def canonicalOrder (M : Machine A S) (letters : List A) (fuel : Nat) : Option (List S) :=
  bfs M letters fuel 0 [M.start]

structure Progress (M : Machine A S) (letters : List A) (id : Nat) (order : List S) : Prop where
  root : order[0]? = some M.start
  bounded : id ≤ order.length
  uniqueness : order.Nodup
  origin : ∀ q ∈ order, LiveReach M letters q
  visited : ∀ i q, i < id → order[i]? = some q → ∀ c ∈ letters, M.step q c ∈ order

omit [DecidableEq S] in
private theorem prefix_read {order grown : List S} (extended : order <+: grown)
    {id : Nat} {q : S} (found : order[id]? = some q) : grown[id]? = some q := by
  obtain ⟨tail,rfl⟩ := extended
  rw [List.getElem?_append_left (RustDerivativeSearch.Fifo.get_index_lt found),found]

theorem advance_progress (M : Machine A S) (letters : List A) (id : Nat) (order : List S)
    (state : Progress M letters id order) (parent : S) (pending : order[id]? = some parent) :
    Progress M letters (id+1) (discover M parent letters order) := by
  have parentKnown := List.mem_of_getElem? pending
  have inside := RustDerivativeSearch.Fifo.get_index_lt pending
  have extended := discover_prefix M parent letters order
  refine ⟨prefix_read extended state.root,(Nat.succ_le_of_lt inside).trans extended.length_le,
    discover_unique M parent letters order state.uniqueness,?_,?_⟩
  · intro q h
    rcases (discover_exact M parent letters order q).mp h with earlier | ⟨c,live,rfl⟩
    · exact state.origin q earlier
    · exact live_reach_closed M letters (state.origin _ parentKnown) c live
  · intro i q hi h c live
    have old : i < order.length := by omega
    have indexed : order[i]? = some order[i] := List.getElem?_eq_getElem old
    have same := Option.some.inj ((prefix_read extended indexed).symm.trans h)
    subst q
    by_cases visited : i < id
    · exact (discover_exact M parent letters order _).mpr
        (Or.inl (state.visited i _ visited indexed c live))
    · have equal : i = id := by omega
      subst i
      have parentExact := Option.some.inj (indexed.symm.trans pending)
      exact (discover_exact M parent letters order _).mpr (Or.inr ⟨c,live,by rw [parentExact]⟩)

structure CompleteOrder (M : Machine A S) (letters : List A) (order : List S) : Prop where
  root : order[0]? = some M.start
  uniqueness : order.Nodup
  origin : ∀ q ∈ order, LiveReach M letters q
  closed : ∀ q ∈ order, ∀ c ∈ letters, M.step q c ∈ order

omit [DecidableEq S] in
private theorem stopped_order_complete (M : Machine A S) (letters : List A) (id : Nat)
    (order : List S) (state : Progress M letters id order) (closed : order[id]? = none) :
    CompleteOrder M letters order := by
  refine ⟨state.root,state.uniqueness,state.origin,?_⟩
  intro q h c live
  obtain ⟨idx,inside,same⟩ := List.mem_iff_getElem.mp h
  have read : order[idx]? = some q := List.getElem?_eq_some_iff.mpr ⟨inside,same⟩
  exact state.visited idx q (inside.trans_le (List.getElem?_eq_none_iff.mp closed)) read c live

theorem bfs_returns_complete (M : Machine A S) (letters : List A) (fuel id : Nat)
    (order final : List S) (state : Progress M letters id order)
    (observed : bfs M letters fuel id order = some final) : CompleteOrder M letters final := by
  induction fuel generalizing order id with
  | zero =>
    rw [bfs] at observed
    cases read : order[id]? with
    | some found => simp [read] at observed
    | none =>
      have equal : order = final := by simpa [read] using observed
      subst final
      exact stopped_order_complete M letters id order state read
  | succ gas ih =>
    rw [bfs] at observed
    cases read : order[id]? with
    | none =>
      rw [read] at observed
      obtain rfl := Option.some.inj observed
      exact stopped_order_complete M letters id order state read
    | some pending =>
      rw [read] at observed
      exact ih (id+1) _ (advance_progress M letters id order state pending read) observed

theorem canonical_order_complete (M : Machine A S) (letters : List A) (fuel : Nat)
    (order : List S) (observed : canonicalOrder M letters fuel = some order) :
    CompleteOrder M letters order := by
  apply bfs_returns_complete M letters fuel 0 [M.start] order _ observed
  exact ⟨rfl,by simp,by simp,
    fun q h => ⟨[],by simp [Over],(List.mem_singleton.mp h).symm⟩,
    fun i _ impossible => False.elim (Nat.not_lt_zero i impossible)⟩

def number {K : Type} [DecidableEq K] (order : List K) (key : K) : Nat :=
  (order.findIdx? (fun candidate => decide (candidate = key))).getD 0

theorem number_reads_key {K : Type} [DecidableEq K] (order : List K) (key : K)
    (present : key ∈ order) : order[number order key]? = some key := by
  have found := List.findIdx?_eq_some_of_exists
    (p := fun candidate => decide (candidate = key)) ⟨key,present,decide_eq_true rfl⟩
  obtain ⟨inside,yes,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  unfold number
  rw [found,Option.getD_some]
  exact List.getElem?_eq_some_iff.mpr ⟨inside,of_decide_eq_true yes⟩

theorem number_of_first {K : Type} [DecidableEq K] (order : List K) (key : K)
    (first : order[0]? = some key) : number order key = 0 := by
  cases order with
  | nil => simp at first
  | cons a rest =>
    change some a = some key at first
    have same := Option.some.inj first
    subst key
    simp [number,List.findIdx?_cons]

abbrev CanonicalArrays := List Bool × List (List Nat)

def encode (M : Machine A S) (letters : List A) (order : List S) : CanonicalArrays :=
  (order.map M.accept,order.map fun state => letters.map fun letter => number order (M.step state letter))

def canonicalForm (M : Machine A S) (letters : List A) (fuel : Nat) : Option CanonicalArrays :=
  (canonicalOrder M letters fuel).map (encode M letters)

def encodedMachine [DecidableEq A] (letters : List A) (arrays : CanonicalArrays) : Machine A Nat where
  start := 0
  accept id := (arrays.1[id]?).getD false
  step id c := (((arrays.2[id]?).getD [])[number letters c]?).getD 0

theorem encoded_step [DecidableEq A] (M : Machine A S) (letters : List A)
    (order : List S) (s : S) (present : s ∈ order) (c : A) (active : c ∈ letters) :
    (encodedMachine letters (encode M letters order)).step (number order s) c =
      number order (M.step s c) := by
  simp only [encodedMachine,encode,List.getElem?_map,number_reads_key order s present,
    Option.map_some,Option.getD_some,number_reads_key letters c active]

theorem encoded_accept [DecidableEq A] (M : Machine A S) (letters : List A)
    (order : List S) (s : S) (present : s ∈ order) :
    (encodedMachine letters (encode M letters order)).accept (number order s) = M.accept s := by
  simp [encodedMachine,encode,List.getElem?_map,number_reads_key order s present]

theorem encoded_live_run [DecidableEq A] (M : Machine A S) (letters : List A)
    (order : List S) (complete : CompleteOrder M letters order) (s : S) (present : s ∈ order)
    (word : List A) (over : Over letters word) :
    (encodedMachine letters (encode M letters order)).runFrom (number order s) word =
      number order (M.runFrom s word) ∧ M.runFrom s word ∈ order := by
  induction word generalizing s with
  | nil => exact ⟨rfl,present⟩
  | cons c rest ih =>
    have active := over c List.mem_cons_self
    simp only [Machine.runFrom_cons,encoded_step M letters order s present c active]
    exact ih _ (complete.closed s present c active) (fun l h => over l (List.mem_cons_of_mem _ h))

theorem encoded_accepts_live [DecidableEq A] (M : Machine A S) (letters : List A)
    (order : List S) (complete : CompleteOrder M letters order)
    (word : List A) (over : Over letters word) :
    (encodedMachine letters (encode M letters order)).accepts word = M.accepts word := by
  have present := List.mem_of_getElem? complete.root
  obtain ⟨same,reached⟩ := encoded_live_run M letters order complete M.start present word over
  rw [number_of_first order M.start complete.root] at same
  change (encodedMachine letters (encode M letters order)).accept
    ((encodedMachine letters (encode M letters order)).runFrom 0 word) = M.accept (M.runFrom M.start word)
  rw [same,encoded_accept M letters order _ reached]

theorem canonical_equality_implies_language [DecidableEq A] [DecidableEq T]
    (left : Machine A S) (right : Machine A T) (letters : List A)
    (shared : SharedAlphabet left right letters) (leftFuel rightFuel : Nat)
    (arrays : CanonicalArrays) (a : canonicalForm left letters leftFuel = some arrays)
    (b : canonicalForm right letters rightFuel = some arrays) :
    ∀ word, left.accepts word = right.accepts word := by
  obtain ⟨leftOrder,leftRun,leftArrays⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨rightOrder,rightRun,rightArrays⟩ := Option.map_eq_some_iff.mp b
  refine representative_words_suffice left right letters shared left.start right.start ?_
  intro word over
  have a := encoded_accepts_live left letters leftOrder
    (canonical_order_complete left letters leftFuel leftOrder leftRun) word over
  have b := encoded_accepts_live right letters rightOrder
    (canonical_order_complete right letters rightFuel rightOrder rightRun) word over
  rw [leftArrays] at a
  rw [rightArrays] at b
  exact a.symm.trans b

theorem map_add_if_new [DecidableEq T] (map : S → T) (order : List S) (next : S)
    (injectiveHere : ∀ q ∈ order, map q = map next → q = next) :
    (addIfNew order next).map map = addIfNew (order.map map) (map next) := by
  have membership : map next ∈ order.map map ↔ next ∈ order := by
    constructor
    · intro known
      obtain ⟨q,present,same⟩ := List.mem_map.mp known
      exact (injectiveHere q present same) ▸ present
    · intro known
      exact List.mem_map.mpr ⟨next,known,rfl⟩
  by_cases known : next ∈ order
  · simp [addIfNew,known,membership]
  · simp [addIfNew,known,membership]

structure LiveMap (left : Machine A S) (right : Machine A T) (letters : List A) (map : S → T) where
  start : map left.start = right.start
  step : ∀ q, LiveReach left letters q → ∀ c ∈ letters, map (left.step q c) = right.step (map q) c
  accept : ∀ q, LiveReach left letters q → left.accept q = right.accept (map q)
  unique : ∀ q r, LiveReach left letters q → LiveReach left letters r → map q = map r → q = r

theorem map_discovery [DecidableEq T] {left : Machine A S} {right : Machine A T}
    {letters : List A} {map : S → T} (transform : LiveMap left right letters map)
    (parent : S) (parentLive : LiveReach left letters parent)
    (suffix : List A) (active : ∀ c ∈ suffix, c ∈ letters)
    (order : List S) (ordered : ∀ s ∈ order, LiveReach left letters s) :
    (discover left parent suffix order).map map =
      discover right (map parent) suffix (order.map map) := by
  induction suffix generalizing order with
  | nil => rfl
  | cons c rest ih =>
    have live := active c List.mem_cons_self
    have newLive := live_reach_closed left letters parentLive c live
    have injectiveHere : ∀ q ∈ order, map q = map (left.step parent c) → q = left.step parent c :=
      fun q seen same => transform.unique q (left.step parent c) (ordered q seen) newLive same
    have extended : ∀ q ∈ addIfNew order (left.step parent c), LiveReach left letters q := by
      intro q seen
      rcases (add_if_new_members _ _ _).mp seen with existed | rfl
      · exact ordered q existed
      · exact newLive
    rw [discover,discover,ih (fun x hx => active x (List.mem_cons_of_mem _ hx)) _ extended,
      map_add_if_new map order _ injectiveHere,transform.step parent parentLive c live]

theorem bfs_maps [DecidableEq T] {left : Machine A S} {right : Machine A T}
    {letters : List A} {map : S → T} (transform : LiveMap left right letters map)
    (fuel id : Nat) (order : List S) (known : ∀ q ∈ order, LiveReach left letters q) :
    (bfs left letters fuel id order).map (List.map map) =
      bfs right letters fuel id (order.map map) := by
  induction fuel generalizing id order with
  | zero =>
    cases read : order[id]? <;> simp [bfs,List.getElem?_map,read]
  | succ gas ih =>
    cases read : order[id]? with
    | none => simp [bfs,List.getElem?_map,read]
    | some parent =>
      have parentLive := known parent (List.mem_of_getElem? read)
      rw [bfs,bfs,read,List.getElem?_map,read]
      simp only [Option.map_some]
      have grownLive : ∀ z ∈ discover left parent letters order, LiveReach left letters z := by
        intro z listed
        rcases (discover_exact _ _ _ _ _).mp listed with already | ⟨c,active,rfl⟩
        · exact known z already
        · exact live_reach_closed left letters parentLive c active
      rw [← map_discovery transform parent parentLive letters (fun _ h => h) order known]
      exact ih (id+1) _ grownLive

theorem number_maps [DecidableEq T] (map : S → T) (order : List S) (key : S)
    (unique : ∀ q ∈ order, map q = map key → q = key) :
    number (order.map map) (map key) = number order key := by
  suffices exactIdx : (order.map map).findIdx? (fun cand => decide (cand = map key)) =
      order.findIdx? (fun cand => decide (cand = key)) by
    simp only [number,exactIdx]
  induction order with
  | nil => rfl
  | cons q rest ih =>
    have sameEq : (map q = map key) ↔ q = key :=
      ⟨unique q List.mem_cons_self,congrArg map⟩
    have chosen : decide (map q = map key) = decide (q = key) :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using sameEq)
    simp only [List.map_cons,List.findIdx?_cons,chosen,
      ih (fun q listed => unique q (List.mem_cons_of_mem _ listed))]

theorem encode_respects_live_maps [DecidableEq T] {left : Machine A S} {right : Machine A T}
    {letters : List A} {map : S → T} (transform : LiveMap left right letters map)
    (order : List S) (known : ∀ q ∈ order, LiveReach left letters q) :
    encode left letters order = encode right letters (order.map map) := by
  unfold encode
  simp only [List.map_map,Prod.mk.injEq,Function.comp_def]
  constructor
  · exact List.map_congr_left (fun q listed => transform.accept q (known q listed))
  · apply List.map_congr_left
    intro q queued
    apply List.map_congr_left
    intro c active
    have current := known q queued
    rw [← transform.step q current c active]
    exact (number_maps map order (left.step q c) (fun state listed equal =>
      transform.unique state (left.step q c) (known state listed)
        (live_reach_closed left letters current c active) equal)).symm

omit [DecidableEq S] in
theorem live_map_from_languages (left : Machine A S) (right : Machine A T) (letters : List A)
    (leftMinimal : MinimalOn left letters) (rightMinimal : MinimalOn right letters)
    (language : ∀ word, Over letters word → left.accepts word = right.accepts word) :
    ∃ map, LiveMap left right letters map := by
  classical
  have corresponding (q : S) (reached : LiveReach left letters q) :
      ∃ t, Corresponds left right letters q t := by
    obtain ⟨word,over,reaches⟩ := reached
    exact ⟨right.run word,word,over,reaches,rfl⟩
  let map (q : S) : T := if reached : LiveReach left letters q then
    Classical.choose (corresponding q reached) else right.start
  have relates (q : S) (reached : LiveReach left letters q) :
      Corresponds left right letters q (map q) := by
    change Corresponds left right letters q
      (if witness : LiveReach left letters q then Classical.choose (corresponding q witness) else right.start)
    rw [dite_eq_left reached]
    exact Classical.choose_spec (corresponding q reached)
  have starts : LiveReach left letters left.start := ⟨[],by simp [Over],rfl⟩
  refine ⟨map,?_,?_,?_,?_⟩
  · exact corresponding_right_unique left right letters rightMinimal language
      (relates _ starts) ⟨[],by simp [Over],rfl,rfl⟩
  · intro q queued c active
    exact corresponding_right_unique left right letters rightMinimal language
      (relates _ (live_reach_closed left letters queued c active))
      (corresponding_steps left right letters _ _ (relates q queued) c active)
  · intro q queued
    exact corresponding_outputs left right letters language _ _ (relates q queued)
  · intro q r a b equal
    exact corresponding_left_unique left right letters leftMinimal language
      (relates q a) (equal.symm ▸ relates r b)

theorem canonical_equality_correct [DecidableEq A] [DecidableEq T]
    (left : Machine A S) (right : Machine A T) (letters : List A)
    (shared : SharedAlphabet left right letters) (leftMinimal : MinimalOn left letters)
    (rightMinimal : MinimalOn right letters)
    (fuel : Nat) (form : CanonicalArrays) (leftRun : canonicalForm left letters fuel = some form) :
    canonicalForm right letters fuel = some form ↔
      ∀ word, left.accepts word = right.accepts word := by
  constructor
  · exact canonical_equality_implies_language left right letters shared fuel fuel form leftRun
  · intro language
    obtain ⟨map,transform⟩ := live_map_from_languages left right letters leftMinimal rightMinimal
      (fun word _ => language word)
    have initialLive (q : S) (queued : q ∈ [left.start]) : LiveReach left letters q :=
      ⟨[],by simp [Over],(List.mem_singleton.mp queued).symm⟩
    have correspondingOrders := bfs_maps transform fuel 0 [left.start] initialLive
    rw [List.map_singleton,transform.start] at correspondingOrders
    obtain ⟨order,ran,encoded⟩ := Option.map_eq_some_iff.mp leftRun
    rw [show bfs left letters fuel 0 [left.start] = some order from ran] at correspondingOrders
    have rightRan : canonicalOrder right letters fuel = some (order.map map) :=
      correspondingOrders.symm
    have complete := canonical_order_complete left letters fuel order ran
    have arrays := encode_respects_live_maps transform order complete.origin
    exact Option.map_eq_some_iff.mpr ⟨order.map map,rightRan,arrays.symm.trans encoded⟩

theorem both_canonical_searches_finish_iff [DecidableEq A] [DecidableEq T]
    (left : Machine A S) (right : Machine A T) (letters : List A)
    (shared : SharedAlphabet left right letters) (leftMinimal : MinimalOn left letters)
    (rightMinimal : MinimalOn right letters) (fuel : Nat) (a b : CanonicalArrays)
    (leftRun : canonicalForm left letters fuel = some a) (rightRun : canonicalForm right letters fuel = some b) :
    a = b ↔ ∀ word, left.accepts word = right.accepts word := by
  rw [← canonical_equality_correct left right letters shared leftMinimal rightMinimal fuel a leftRun]
  rw [rightRun,Option.some.injEq,eq_comm]

theorem bfs_has_resources [Fintype S] (M : Machine A S) (letters : List A)
    (fuel id : Nat) (order : List S) (state : Progress M letters id order)
    (enough : Fintype.card S ≤ id + fuel) :
    ∃ final, bfs M letters fuel id order = some final := by
  induction fuel generalizing id order with
  | zero =>
    cases found : order[id]? with
    | none => exact ⟨order,by simp [bfs,found]⟩
    | some q =>
      have reached := RustDerivativeSearch.Fifo.get_index_lt found
      have limited : order.length ≤ Fintype.card S := state.uniqueness.length_le_card
      omega
  | succ gas ih =>
    cases found : order[id]? with
    | none => exact ⟨order,by rw [bfs,found]⟩
    | some q =>
      obtain ⟨final,ran⟩ := ih (id+1) (discover M q letters order)
        (advance_progress M letters id order state q found) (by omega)
      exact ⟨final,by rw [bfs,found]; exact ran⟩

theorem canonical_has_resources [Fintype S] (M : Machine A S) (letters : List A)
    (fuel : Nat) (enough : Fintype.card S ≤ fuel) :
    ∃ arrays, canonicalForm M letters fuel = some arrays := by
  have start : Progress M letters 0 [M.start] :=
    ⟨rfl,by simp,by simp,
      fun q h => ⟨[],by simp [Over],(List.mem_singleton.mp h).symm⟩,
      fun i _ impossible => False.elim (Nat.not_lt_zero i impossible)⟩
  obtain ⟨order,finished⟩ := bfs_has_resources M letters fuel 0 [M.start] start (by simpa using enough)
  exact ⟨encode M letters order,by simp [canonicalForm,canonicalOrder,finished]⟩

end NumericBFS

section RangeAlphabet

open RustDeterminize
open RustMooreRefinement (edgeSet allEdgeSets rangeMachine)
open RustResidualAlgebra (Reg)

private theorem label_matches_edge (e : Edge) (positive : 0 < e.range.stop) (c : Scalar) :
    Reg.label (edgeSet e) c = true ↔ e.range.Hits c := by
  simp only [Reg.label,edgeSet,List.any_cons,List.any_nil,Bool.or_false,Interval.contains_iff,Cell.Hits]
  omega

theorem range_column_from_labels {n : Nat} (rows : Fin (n+1) → List Edge)
    (accepting : Fin (n+1) → Bool) (start : Fin (n+1)) (sets : List (List Interval))
    (includes : ∀ set ∈ allEdgeSets rows, set ∈ sets)
    (valid : ∀ q e, e ∈ rows q → 0 < e.range.stop) (a b : Scalar)
    (agrees : ∀ set ∈ sets, Reg.label set b = Reg.label set a) (q : Fin (n+1)) :
    (rangeMachine rows accepting start).step q a = (rangeMachine rows accepting start).step q b := by
  have listed (e : Edge) (h : e ∈ rows q) : edgeSet e ∈ sets :=
    includes _ (List.mem_flatMap.mpr ⟨q,List.mem_finRange q,List.mem_map.mpr ⟨e,h,rfl⟩⟩)
  have predicate : ∀ e ∈ rows q, decide (e.range.Hits a) = decide (e.range.Hits b) := by
    intro e member
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [← label_matches_edge e (valid q e member) a, ← label_matches_edge e (valid q e member) b,
      agrees _ (listed e member)]
  have hits (edges : List Edge)
      (h : ∀ e ∈ edges, decide (e.range.Hits a) = decide (e.range.Hits b)) :
      edges.find? (fun e => decide (e.range.Hits a)) =
        edges.find? (fun e => decide (e.range.Hits b)) := by
    induction edges with
    | nil => rfl
    | cons head rest ih =>
      simp only [List.find?_cons,h head List.mem_cons_self,
        ih (fun e member => h e (List.mem_cons_of_mem _ member))]
  simp only [rangeMachine,lookup,hits _ predicate]
  rfl

theorem range_column_when_inactive {n : Nat} (rows : Fin (n+1) → List Edge)
    (accepting : Fin (n+1) → Bool) (start : Fin (n+1)) (sets : List (List Interval))
    (includes : ∀ set ∈ allEdgeSets rows, set ∈ sets)
    (valid : ∀ q e, e ∈ rows q → 0 < e.range.stop) (c : Scalar)
    (inactive : ¬ ∃ set ∈ sets, Reg.label set c = true) (q : Fin (n+1)) :
    (rangeMachine rows accepting start).step q c = 0 := by
  have absent : (rows q).find? (fun e => decide (e.range.Hits c)) = none := by
    apply List.find?_eq_none.mpr
    intro e found hit
    exact inactive ⟨edgeSet e,includes _ (List.mem_flatMap.mpr
      ⟨q,List.mem_finRange q,List.mem_map.mpr ⟨e,found,rfl⟩⟩),
      (label_matches_edge e (valid q e found) c).mpr (of_decide_eq_true hit)⟩
  simp [rangeMachine,lookup,absent]

/-- The shared alphabet is computed from the projected transition labels of
both tables. A scalar outside their union reaches the two reserved dead rows. -/
def shared_range_alphabet {n m : Nat}
    (left : Fin (n+1) → List Edge) (right : Fin (m+1) → List Edge)
    (leftAccept : Fin (n+1) → Bool) (rightAccept : Fin (m+1) → Bool)
    (leftStart : Fin (n+1)) (rightStart : Fin (m+1))
    (leftValid : ∀ q e, e ∈ left q → 0 < e.range.stop)
    (rightValid : ∀ q e, e ∈ right q → 0 < e.range.stop)
    (leftEmpty : left 0 = []) (rightEmpty : right 0 = [])
    (leftReject : leftAccept 0 = false) (rightReject : rightAccept 0 = false) :
    SharedAlphabet (rangeMachine left leftAccept leftStart) (rangeMachine right rightAccept rightStart)
      (RustDerivativeSearch.symbolic (allEdgeSets left ++ allEdgeSets right)) := by
  let sets := allEdgeSets left ++ allEdgeSets right
  have inLeft (a) (h : a ∈ allEdgeSets left) : a ∈ sets := List.mem_append_left _ h
  have inRight (a) (h : a ∈ allEdgeSets right) : a ∈ sets := List.mem_append_right _ h
  refine ⟨0,0,leftReject,rightReject,?_,?_,?_⟩
  · intro c
    simp [rangeMachine,leftEmpty,lookup]
  · intro c
    simp [rangeMachine,rightEmpty,lookup]
  · intro c
    by_cases live : ∃ label ∈ sets, Reg.label label c = true
    · obtain ⟨r,representative,_,same⟩ := RustDerivativeSearch.representative_sound sets c live
      exact Or.inl ⟨r,representative,
        range_column_from_labels left leftAccept leftStart sets inLeft leftValid c r same,
        range_column_from_labels right rightAccept rightStart sets inRight rightValid c r same⟩
    · exact Or.inr ⟨range_column_when_inactive left leftAccept leftStart sets inLeft leftValid c live,
        range_column_when_inactive right rightAccept rightStart sets inRight rightValid c live⟩

end RangeAlphabet

/-- Both canonical searches have enough iterations for their reachable
rows. This includes tables whose reserved zero never enters the queue. -/
theorem completed_canonical_comparison [DecidableEq A] [DecidableEq S] [DecidableEq T]
    [Fintype S] [Fintype T]
    (left : Machine A S) (right : Machine A T) (letters : List A)
    (shared : SharedAlphabet left right letters)
    (leftMinimal : ∀ s t, LiveReach left letters s → LiveReach left letters t →
      Moore.AgreeFrom left s t → s = t)
    (rightMinimal : ∀ s t, LiveReach right letters s → LiveReach right letters t →
      Moore.AgreeFrom right s t → s = t)
    (fuel : Nat) (leftBound : Fintype.card S ≤ fuel) (rightBound : Fintype.card T ≤ fuel) :
    ∃ a b, canonicalForm left letters fuel = some a ∧ canonicalForm right letters fuel = some b ∧
      (a = b ↔ ∀ word, left.accepts word = right.accepts word) := by
  have selfLeft : SharedAlphabet left left letters := {
    leftDead := shared.leftDead, rightDead := shared.leftDead
    leftReject := shared.leftReject, rightReject := shared.leftReject
    leftSink := shared.leftSink, rightSink := shared.leftSink
    columns := fun c => (shared.columns c).elim
      (fun ⟨r,h,lc,_⟩ => Or.inl ⟨r,h,lc,lc⟩) (fun h => Or.inr ⟨h.1,h.1⟩) }
  have selfRight : SharedAlphabet right right letters := {
    leftDead := shared.rightDead, rightDead := shared.rightDead
    leftReject := shared.rightReject, rightReject := shared.rightReject
    leftSink := shared.rightSink, rightSink := shared.rightSink
    columns := fun c => (shared.columns c).elim
      (fun ⟨r,h,_,rc⟩ => Or.inl ⟨r,h,rc,rc⟩) (fun h => Or.inr ⟨h.2,h.2⟩) }
  have lm : MinimalOn left letters := fun s t hs ht language =>
    leftMinimal s t hs ht (representative_words_suffice left left letters selfLeft s t language)
  have rm : MinimalOn right letters := fun s t hs ht language =>
    rightMinimal s t hs ht (representative_words_suffice right right letters selfRight s t language)
  obtain ⟨a,la⟩ := canonical_has_resources left letters fuel leftBound
  obtain ⟨b,rb⟩ := canonical_has_resources right letters fuel rightBound
  exact ⟨a,b,la,rb,both_canonical_searches_finish_iff left right letters shared lm rm fuel a b la rb⟩

end RegexRel.RustDfaCanonical
