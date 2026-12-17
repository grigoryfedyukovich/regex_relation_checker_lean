module

public import RegexRel.RustDerivativeCarrier

@[expose] public section

namespace RegexRel.RustDerivativeSearch

open RustResidualAlgebra RustResidualFrontier RustDerivativeCarrier
open RustSearchMachine (ProductQuery)
open RustSearchOrder (Shortlex)

inductive Query where
  | single
  | product (kind : ProductQuery)

inductive Relation where
  | inLanguage
  | inBoth
  | leftOnly
  | rightOnly
  deriving DecidableEq, Repr

abbrev Key := Reg × Reg

def advance (key : Key) (c : Scalar) : Key :=
  (derive c key.1, derive c key.2)

def residual : Key → List Scalar → Key
  | key, [] => key
  | key, c :: cs => residual (advance key c) cs

def classify (q : Query) (key : Key) : Option Relation :=
  match q with
  | .single => if nullable key.1 then some .inLanguage else none
  | .product .overlap =>
      if nullable key.1 && nullable key.2 then some .inBoth else none
  | .product .inclusion =>
      if nullable key.1 && !nullable key.2 then some .leftOnly else none
  | .product .equivalence =>
      match nullable key.1, nullable key.2 with
      | true, false => some .leftOnly
      | false, true => some .rightOnly
      | _, _ => none

def Target (q : Query) (key : Key) (w : List Scalar) : Prop :=
  match q with
  | .single => w ∈ key.1.denote
  | .product kind => w ∈ RustNfaBackend.relationLanguage kind key.1.denote key.2.denote

theorem classify_correct (q : Query) (key : Key) :
    (∃ r, classify q key = some r) ↔ Target q key [] := by
  obtain ⟨l,r⟩ := key
  have hl := nullable_correct l
  have hr := nullable_correct r
  cases q with
  | single =>
      by_cases h : nullable l = true <;> simp [classify, Target, ← hl, h]
  | product k =>
      have shapes :
          ([] ∈ RustNfaBackend.relationLanguage k l.denote r.denote) ↔
          (k.bad (nullable l) (nullable r) = true) := by
        cases k
        · change ([] ∈ l.denote ∧ [] ∈ r.denote) ↔ _
          simp [ProductQuery.bad, hl, hr]
        · change ([] ∈ l.denote ∧ [] ∉ r.denote) ↔ _
          rw [← hl, ← hr]
          cases nullable l <;> cases nullable r <;> decide
        · change ([] ∈ l.denote ∧ [] ∉ r.denote ∨ [] ∈ r.denote ∧ [] ∉ l.denote) ↔ _
          rw [← hl, ← hr]
          cases nullable l <;> cases nullable r <;> decide
      simp only [Target, shapes]
      cases a : nullable l <;> cases b : nullable r <;>
        cases k <;> simp [classify, ProductQuery.bad, a, b]

theorem classify_relation (q : Query) (key : Key) (r : Relation)
    (h : classify q key = some r) :
    match r with
    | .inLanguage => q = .single ∧ [] ∈ key.1.denote
    | .inBoth => q = .product .overlap ∧ [] ∈ key.1.denote ∧ [] ∈ key.2.denote
    | .leftOnly => (q = .product .inclusion ∨ q = .product .equivalence) ∧
        [] ∈ key.1.denote ∧ [] ∉ key.2.denote
    | .rightOnly => q = .product .equivalence ∧ [] ∉ key.1.denote ∧ [] ∈ key.2.denote := by
  obtain ⟨l,r'⟩ := key
  change _ at h
  cases q with
  | single =>
      by_cases a : nullable l = true
      · simp [classify, a] at h
        subst r
        exact ⟨rfl, (nullable_correct _).mp a⟩
      · simp [classify, a] at h
  | product q =>
      cases a : nullable l <;> cases b : nullable r' <;> cases q <;>
        simp [classify, a, b] at h <;>
        subst r <;> simp [← nullable_correct, a, b]

theorem target_step (q : Query) (key : Key) (c : Scalar) (w : List Scalar) :
    Target q (advance key c) w ↔ Target q key (c :: w) := by
  have left : w ∈ (derive c key.1).denote ↔ c :: w ∈ key.1.denote := by
    rw [derive_correct]; rfl
  have right : w ∈ (derive c key.2).denote ↔ c :: w ∈ key.2.denote := by
    rw [derive_correct]; rfl
  cases q with
  | single => exact left
  | product k =>
      cases k
      · change (_ ∧ _) ↔ (_ ∧ _)
        exact and_congr left right
      · change (_ ∧ ¬ _) ↔ (_ ∧ ¬ _)
        exact and_congr left (not_congr right)
      · change ((_ ∧ ¬ _) ∨ (_ ∧ ¬ _)) ↔ ((_ ∧ ¬ _) ∨ (_ ∧ ¬ _))
        exact or_congr (and_congr left (not_congr right)) (and_congr right (not_congr left))

theorem target_residual (q : Query) (key : Key) (prefixWord w : List Scalar) :
    Target q (residual key prefixWord) w ↔ Target q key (prefixWord ++ w) := by
  induction prefixWord generalizing key with
  | nil => rfl
  | cons c cs ih =>
      rw [residual, ih, target_step, List.cons_append]

theorem residual_append (key : Key) (a b : List Scalar) :
    residual key (a ++ b) = residual (residual key a) b := by
  induction a generalizing key with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, residual, ih]

def dead (q : Query) (key : Key) : Bool :=
  match q with
  | .single => false
  | .product k => deadEnd k (decide (key.1 = .null)) (decide (key.2 = .null))

theorem dead_rejects (q : Query) (key : Key) (h : dead q key = true) (w : List Scalar) :
    ¬ Target q key w := by
  cases q with
  | single => simp [dead] at h
  | product k =>
      have left (e : decide (key.1 = Reg.null) = true) : key.1.denote = 0 := by
        rw [of_decide_eq_true e, Reg.denote]
      have right (e : decide (key.2 = Reg.null) = true) : key.2.denote = 0 := by
        rw [of_decide_eq_true e, Reg.denote]
      have check := prune_safe k _ _ _ _ left right h
      change w ∉ RustNfaBackend.relationLanguage k key.1.denote key.2.denote
      rw [check]
      exact fun hw => hw

def labels (q : Query) (key : Key) : List (List Interval) :=
  match q with
  | .single => firstSets key.1
  | .product _ => firstSets key.1 ++ firstSets key.2

/-- The same boundary collection as the source, followed by scalar validity
and at-least-one-class membership. -/
def symbolic (sets : List (List Interval)) : List Scalar :=
  ((RustIntervals.boundaries sets).sort (· ≤ ·)).filterMap (fun v =>
    if hv : IsScalar v then
      let c : Scalar := ⟨v,hv⟩
      if sets.any (fun a => Reg.label a c) then some c else none
    else none)

def successors (q : Query) (key : Key) : List Scalar := symbolic (labels q key)

theorem symbolic_sorted (sets : List (List Interval)) :
    (symbolic sets).Pairwise (fun a b => a.val ≤ b.val) := by
  apply (Finset.pairwise_sort _ (· ≤ ·)).filterMap
  intro a b ab x hx y hy
  have takes (n : Nat) (c : Scalar)
      (h : (if hv : IsScalar n then
        if sets.any (fun a => Reg.label a ⟨n,hv⟩) then some ⟨n,hv⟩ else none else none) = some c) :
      n = c.val := by
    split at h
    next hv =>
      split at h
      · exact congrArg Subtype.val (Option.some.inj h)
      · cases h
    next => cases h
  rw [← takes a x hx, ← takes b y hy]
  exact ab

theorem symbolic_mem (sets : List (List Interval)) (c : Scalar) :
    c ∈ symbolic sets ↔
      c.val ∈ RustIntervals.boundaries sets ∧ ∃ a ∈ sets, Reg.label a c = true := by
  simp only [symbolic, List.mem_filterMap, Finset.mem_sort]
  constructor
  · rintro ⟨v,hv,hc⟩
    split at hc
    next hs =>
      split at hc
      next active =>
        obtain rfl := Option.some.inj hc
        exact ⟨hv, List.any_eq_true.mp active⟩
      next => cases hc
    next => cases hc
  · rintro ⟨hv,ha⟩
    exact ⟨c.val, hv, by simp [c.property, List.any_eq_true.mpr ha]⟩

theorem representative_sound (sets : List (List Interval)) (c : Scalar)
    (h : ∃ a ∈ sets, Reg.label a c = true) :
    ∃ a ∈ symbolic sets, a.val ≤ c.val ∧ ∀ s ∈ sets, Reg.label s a = Reg.label s c := by
  obtain ⟨s,hs,hc⟩ := h
  obtain ⟨i,hi,ci⟩ := List.any_eq_true.mp hc
  obtain ⟨n,hn⟩ := RustIntervals.representativeRaw_exists hs hi
    ((Interval.contains_iff i c).mp ci).1
  let a : Scalar := ⟨n, RustIntervals.representativeRaw_isScalar c.property hn⟩
  obtain ⟨hb,le,_⟩ := RustIntervals.representativeRaw_spec hn
  have same (s) (hs : s ∈ sets) : Reg.label s a = Reg.label s c := by
    apply Bool.eq_iff_iff.mpr
    simp only [Reg.label, List.any_eq_true]
    have each (i) (hi : i ∈ s) : i.contains a = true ↔ i.contains c = true :=
      (Interval.contains_iff i a).trans
        ((RustIntervals.representative_preserves_interval hs hi hn).trans
          (Interval.contains_iff i c).symm)
    exact ⟨fun ⟨i,hi,h⟩ => ⟨i,hi,(each i hi).mp h⟩,
      fun ⟨i,hi,h⟩ => ⟨i,hi,(each i hi).mpr h⟩⟩
  exact ⟨a, (symbolic_mem sets a).mpr ⟨hb,s,hs,(same s hs).trans hc⟩, le, same⟩

/-- A live continuation has a no-larger source representative. Only the
single-state query ignores the right key, which remains structurally null. -/
theorem successor_cover (q : Query) (key : Key) (c : Scalar) (w : List Scalar)
    (rightNull : q = .single → key.2 = .null)
    (h : Target q (advance key c) w) :
    ∃ a ∈ successors q key, a.val ≤ c.val ∧ advance key a = advance key c := by
  by_cases live : ∃ s ∈ labels q key, Reg.label s c = true
  · obtain ⟨a,ha,hac,hs⟩ := representative_sound _ _ live
    refine ⟨a,ha,hac,Prod.ext ?_ ?_⟩
    · apply representative_transition
      intro s hmem
      cases q with
      | single => exact hs s hmem
      | product k => exact hs s (List.mem_append_left _ hmem)
    · cases q with
      | single =>
          have n := rightNull rfl
          simp only [advance, n, derive, deriveWith]
      | product k =>
          apply representative_transition
          exact fun s h => hs s (List.mem_append_right _ h)
  · have miss (s) (hs : s ∈ labels q key) : Reg.label s c = false :=
      Bool.eq_false_iff.mpr (fun e => live ⟨s,hs,e⟩)
    cases q with
    | single =>
        change w ∈ (derive c key.1).denote at h
        rw [derive_correct, firstSets_exhaustive c _ miss] at h
        exact False.elim (Language.notMem_zero w h)
    | product k =>
        have empty := omitted_class_dead k key.1 key.2 c
          (fun s hs => miss s (List.mem_append_left _ hs))
          (fun s hs => miss s (List.mem_append_right _ hs))
        change w ∈ RustNfaBackend.relationLanguage k (derive c key.1).denote
          (derive c key.2).denote at h
        rw [empty] at h
        cases h

/-- Source product cap is the product of the two exact syntactic carrier
sizes. For a unary run the right carrier is the singleton dead residual. -/
theorem finite_key_space (key : Key) (hn : key.1.Normal ∧ key.2.Normal) :
    ∃ a b : Finset Reg, key ∈ a ×ˢ b ∧ ∀ k ∈ a ×ˢ b, ∀ c, advance k c ∈ a ×ˢ b := by
  obtain ⟨ab,a,_,ha,_,ac⟩ := derivative_closed_finite_carrier key.1 hn.1
  obtain ⟨bb,b,_,hb,_,bc⟩ := derivative_closed_finite_carrier key.2 hn.2
  refine ⟨a,b,Finset.mem_product.mpr ⟨ha,hb⟩, ?_⟩
  intro k hk c
  obtain ⟨one,two⟩ := Finset.mem_product.mp hk
  exact Finset.mem_product.mpr ⟨ac c k.1 one,bc c k.2 two⟩

structure Limits where
  maxStates : Nat
  deadline : Nat
  clock : Nat → Nat

inductive Stop where
  | found (id : Nat) (rel : Relation)
  | exhausted
  | headTimeout
  | edgeTimeout
  | stateLimit
  | fuelLimit
  deriving DecidableEq

def Stop.definitive : Stop → Prop
  | .found _ _ | .exhausted => True
  | _ => False

namespace Fifo

/-- The source FIFO procedure uses exact residual keys. Its two instantiations
have different key representations and transition implementations. -/
class Ops (κ : Type) where
  advance : κ → Scalar → κ
  classify : Query → κ → Option Relation
  dead : Query → κ → Bool
  successors : Query → κ → List Scalar
  sorted : ∀ q key, (successors q key).Pairwise (fun a b => a.val ≤ b.val)
  target : Query → κ → List Scalar → Prop
  unarySafe : κ → Prop

class LawfulOps (κ : Type) [Ops κ] : Prop where
  classifies : ∀ q (key : κ), (∃ r, Ops.classify q key = some r) ↔ Ops.target q key []
  steps : ∀ q (key : κ) c w, Ops.target q (Ops.advance key c) w ↔ Ops.target q key (c :: w)
  prunes : ∀ q (key : κ), Ops.dead q key = true → ∀ w, ¬ Ops.target q key w
  covers : ∀ q (key : κ) c w, (q = .single → Ops.unarySafe key) →
    Ops.target q (Ops.advance key c) w →
    ∃ a ∈ Ops.successors q key, a.val ≤ c.val ∧ Ops.advance key a = Ops.advance key c
  preserve_unary : ∀ (key : κ) c, Ops.unarySafe key → Ops.unarySafe (Ops.advance key c)

structure Node (κ : Type) where
  key : κ
  parent : Option (Nat × Scalar)
  word : List Scalar
  deriving DecidableEq

structure Arena (κ : Type) where
  nodes : List (Node κ)
  next : Nat
  polls : Nat
  transitions : Nat

structure Report (κ : Type) where
  stop : Stop
  arena : (Arena κ)

inductive Scan (κ : Type) where
  | complete (arena : (Arena κ))
  | timeout (arena : (Arena κ))
  | limit (arena : (Arena κ))

variable {κ : Type} [DecidableEq κ] [Ops κ]

def residual : κ → List Scalar → κ
  | key, [] => key
  | key, c :: cs => residual (Ops.advance key c) cs

omit [DecidableEq κ] in
theorem residual_unary [LawfulOps κ] (key : κ) (word : List Scalar) (h : Ops.unarySafe key) :
    Ops.unarySafe (residual key word) := by
  induction word generalizing key with
  | nil => exact h
  | cons c cs ih => exact ih _ (LawfulOps.preserve_unary key c h)

omit [DecidableEq κ] in
theorem residual_append (key : κ) (a b : List Scalar) :
    residual key (a ++ b) = residual (residual key a) b := by
  induction a generalizing key with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, residual, ih]

def initial (key : κ) : (Arena κ) := ⟨[⟨key,none,[]⟩], 0, 0, 0⟩

def child (id : Nat) (parent : (Node κ)) (letter : Scalar) : (Node κ) :=
  ⟨Ops.advance parent.key letter, some (id,letter), parent.word ++ [letter]⟩

/-- A source edge is polled and counted before the duplicate/cap tests.
A repeated key does not consume a node or fail a full cap. -/
def scan (limits : Limits) (id : Nat) (parent : (Node κ)) : List Scalar → (Arena κ) → (Scan κ)
  | [], state => .complete state
  | c :: cs, state =>
      let polled := {state with polls := state.polls + 1}
      if limits.deadline ≤ limits.clock state.polls then .timeout polled
      else
        let generated := {polled with transitions := polled.transitions + 1}
        let node := child id parent c
        if node.key ∈ generated.nodes.map Node.key then scan limits id parent cs generated
        else if limits.maxStates ≤ generated.nodes.length then .limit generated
        else scan limits id parent cs {generated with nodes := generated.nodes ++ [node]}

/-- The initial node is inserted before either cap or clock is consulted.
Queue exhaustion at the next consecutive ID takes no observation. -/
def drive (q : Query) (limits : Limits) : Nat → (Arena κ) → (Report κ)
  | 0, state =>
      match state.nodes[state.next]? with
      | none => ⟨.exhausted, state⟩
      | some _ => ⟨.fuelLimit, state⟩
  | gas + 1, state =>
      match state.nodes[state.next]? with
      | none => ⟨.exhausted, state⟩
      | some node =>
          let head := {state with next := state.next + 1, polls := state.polls + 1}
          if limits.deadline ≤ limits.clock state.polls then ⟨.headTimeout, head⟩
          else
            match Ops.classify q node.key with
            | some rel => ⟨.found state.next rel, head⟩
            | none =>
                if Ops.dead q node.key then drive q limits gas head
                else
                  match scan limits state.next node (Ops.successors q node.key) head with
                  | .complete after => drive q limits gas after
                  | .timeout after => ⟨.edgeTimeout, after⟩
                  | .limit after => ⟨.stateLimit, after⟩

def run (q : Query) (key : κ) (limits : Limits) : (Report κ) :=
  drive q limits (max 1 limits.maxStates) (initial key)

def Scan.arena : (Scan κ) → (Arena κ)
  | .complete a | .timeout a | .limit a => a

def NodesExtend (a b : (Arena κ)) : Prop := ∃ added, b.nodes = a.nodes ++ added

omit [DecidableEq κ] [Ops κ] in
theorem extension_self (a : (Arena κ)) : NodesExtend a a := ⟨[], (List.append_nil _).symm⟩

omit [DecidableEq κ] [Ops κ] in
theorem extension_trans {a b c : (Arena κ)} (ab : NodesExtend a b) (bc : NodesExtend b c) :
    NodesExtend a c := by
  obtain ⟨xs,hx⟩ := ab
  obtain ⟨ys,hy⟩ := bc
  exact ⟨xs ++ ys, by rw [hy,hx,List.append_assoc]⟩

omit [DecidableEq κ] [Ops κ] in
theorem extension_mem {a b : (Arena κ)} (h : NodesExtend a b) {n : (Node κ)} (hn : n ∈ a.nodes) :
    n ∈ b.nodes := by
  obtain ⟨rs,hs⟩ := h
  exact hs ▸ List.mem_append_left rs hn

theorem get_index_lt {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : i < l.length := (List.getElem_of_getElem? h).1

omit [DecidableEq κ] [Ops κ] in
theorem extension_get {a b : (Arena κ)} (h : NodesExtend a b) (i : Nat) (x : (Node κ))
    (found : a.nodes[i]? = some x) : b.nodes[i]? = some x := by
  obtain ⟨rs,hs⟩ := h
  rw [hs,List.getElem?_append_left (get_index_lt found),found]

def WellFormed (start : κ) (state : (Arena κ)) : Prop :=
  (state.nodes.map Node.key).Nodup ∧
  ∀ (id : Nat) (node : (Node κ)), state.nodes[id]? = some node →
    node.key = residual start node.word ∧
      match node.parent with
      | none => node.word = []
      | some (parent,c) =>
          parent < id ∧ ∃ p : (Node κ), state.nodes[parent]? = some p ∧ node.word = p.word ++ [c]

omit [DecidableEq κ] in
theorem start_wf (key : κ) : WellFormed key (initial key) := by
  refine ⟨by simp [initial], ?_⟩
  intro id node hn
  cases id with
  | zero => simp [initial] at hn; subst node; exact ⟨rfl,rfl⟩
  | succ => simp [initial] at hn

omit [DecidableEq κ] in
private theorem wf_extend (key : κ) (state : (Arena κ)) (head : Nat) (p : (Node κ)) (c : Scalar)
    (hw : WellFormed key state) (hp : state.nodes[head]? = some p)
    (fresh : (child head p c).key ∉ state.nodes.map Node.key) :
    WellFormed key {state with nodes := state.nodes ++ [child head p c]} := by
  refine ⟨?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.mpr ⟨hw.1, List.nodup_singleton _, by
      intro x hx y hy same
      obtain rfl := List.mem_singleton.mp hy
      exact fresh (same ▸ hx)⟩
  · intro id n hn
    by_cases old : id < state.nodes.length
    · simp only [List.getElem?_append_left old] at hn
      obtain ⟨keyEq,parent⟩ := hw.2 id n hn
      refine ⟨keyEq, ?_⟩
      cases par : n.parent with
      | none => simpa only [par] using parent
      | some edge =>
          obtain ⟨q,a⟩ := edge
          simp only [par] at parent
          obtain ⟨lt,prev,hprev,word⟩ := parent
          exact ⟨lt,prev,extension_get ⟨_,rfl⟩ _ _ hprev,word⟩
    · simp only [List.getElem?_append_right (Nat.le_of_not_gt old)] at hn
      have idEq : id = state.nodes.length := by
        have range := get_index_lt hn
        simp only [List.length_singleton] at range
        omega
      subst id
      simp at hn
      subst n
      refine ⟨?_, get_index_lt hp, p, extension_get ⟨_,rfl⟩ _ _ hp, rfl⟩
      simp only [child, residual_append, residual]
      rw [(hw.2 head p hp).1]

def reconstruct (arena : (Arena κ)) : Nat → Nat → Option (List Scalar)
  | 0, _ => none
  | fuel + 1, id => do
      let node ← arena.nodes[id]?
      match node.parent with
      | none => pure []
      | some (p,c) => return (← reconstruct arena fuel p) ++ [c]

omit [DecidableEq κ] in
theorem reconstruct_exact (arena : (Arena κ)) (key : κ) (good : WellFormed key arena)
    (fuel id : Nat) (h : id < fuel) (node : (Node κ)) (atNode : arena.nodes[id]? = some node) :
    reconstruct arena fuel id = some node.word := by
  induction fuel generalizing id node with
  | zero => omega
  | succ prev ih =>
      have shape := (good.2 id node atNode).2
      cases par : node.parent with
      | none =>
          simp only [par] at shape
          simp [reconstruct, atNode, par, shape]
      | some pair =>
          obtain ⟨p,c⟩ := pair
          simp only [par] at shape
          obtain ⟨lt,parent,hp,word⟩ := shape
          have latest := ih p (by omega) parent hp
          simp [reconstruct, atNode, par, latest, word]

def OrderedArena (a : (Arena κ)) : Prop :=
  a.nodes.Pairwise (fun l r => Shortlex l.word r.word)

def ParentFence (a : (Arena κ)) (next : Nat) : Prop :=
  ∀ n ∈ a.nodes, ∀ p c, n.parent = some (p,c) → p < next

def EdgeFence (a : (Arena κ)) (id : Nat) (letters : List Scalar) : Prop :=
  ∀ n ∈ a.nodes, ∀ p c, n.parent = some (p,c) →
    p ≤ id ∧ (p = id → ∀ b ∈ letters, c.val ≤ b.val)

omit [DecidableEq κ] in
theorem same_key_same_index (a : (Arena κ)) (start : κ) (wf : WellFormed start a)
    (i j : Nat) (x y : (Node κ)) (hx : a.nodes[i]? = some x) (hy : a.nodes[j]? = some y)
    (same : x.key = y.key) : i = j := by
  have one : (a.nodes.map Node.key)[i]? = some x.key := by simp [hx]
  have two : (a.nodes.map Node.key)[j]? = some y.key := by simp [hy]
  exact (wf.1.getElem?_inj (get_index_lt one)).mp (one.trans ((congrArg some same).trans two.symm))

omit [DecidableEq κ] [Ops κ] in
theorem earlier_node (a : (Arena κ)) (order : OrderedArena a)
    (i j : Nat) (x y : (Node κ)) (hx : a.nodes[i]? = some x) (hy : a.nodes[j]? = some y)
    (less : i < j) : Shortlex x.word y.word := by
  obtain ⟨ix,ex⟩ := List.getElem_of_getElem? hx
  obtain ⟨iy,ey⟩ := List.getElem_of_getElem? hy
  exact ex ▸ ey ▸ (List.Pairwise.rel_getElem_of_lt ix iy order less)

omit [DecidableEq κ] in
theorem old_precedes_child (a : (Arena κ)) (start : κ) (head : Nat) (p : (Node κ))
    (wf : WellFormed start a) (order : OrderedArena a) (known : a.nodes[head]? = some p)
    (letters : List Scalar) (fence : EdgeFence a head letters) (c : Scalar) (hc : c ∈ letters)
    (n : (Node κ)) (hn : n ∈ a.nodes) : Shortlex n.word (p.word ++ [c]) := by
  obtain ⟨id,atNode⟩ := List.mem_iff_getElem?.mp hn
  have h := (wf.2 id n atNode).2
  cases parent : n.parent with
  | none =>
      simp only [parent] at h
      rw [h]
      exact WordOrder.nil_le _
  | some edge =>
      obtain ⟨older,b⟩ := edge
      simp only [parent] at h
      obtain ⟨lt,x,hx,word⟩ := h
      obtain ⟨before,during⟩ := fence n hn older b parent
      rw [word]
      rcases Nat.lt_or_eq_of_le before with earlier | rfl
      · have distinct : x.word ≠ p.word := by
          intro e
          have keyEq := ((wf.2 older x hx).1).trans ((congrArg (residual start) e).trans
            (wf.2 head p known).1.symm)
          have eq := same_key_same_index a start wf older head x p hx known keyEq
          omega
        exact RustSearchOrder.ordered_children (earlier_node a order _ _ _ _ hx known earlier)
          distinct b c
      · have eq := Option.some.inj (hx.symm.trans known)
        subst x
        exact RustSearchOrder.siblings_in_order _ b c (during rfl c hc)

omit [DecidableEq κ] [Ops κ] in
theorem fence_tail {a : (Arena κ)} {id : Nat} {c : Scalar} {cs : List Scalar}
    (h : EdgeFence a id (c :: cs)) : EdgeFence a id cs :=
  fun n hn p b eq =>
    ⟨(h n hn p b eq).1, fun e a ha => (h n hn p b eq).2 e a (List.mem_cons_of_mem _ ha)⟩

omit [DecidableEq κ] in
theorem fence_append (a : (Arena κ)) (id : Nat) (p : (Node κ)) (c : Scalar) (cs : List Scalar)
    (h : EdgeFence a id (c :: cs)) (later : ∀ t ∈ cs, c.val ≤ t.val) :
    EdgeFence {a with nodes := a.nodes ++ [child id p c]} id cs := by
  intro n hn ix b edge
  rcases List.mem_append.mp hn with old | new
  · exact fence_tail h n old ix b edge
  · obtain rfl := List.mem_singleton.mp new
    have equal : (id,c) = (ix,b) := Option.some.inj edge
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    exact ⟨Nat.le_refl _, fun _ => later⟩

structure ScanSpec (key : κ) (id : Nat) (parent : (Node κ))
    (letters : List Scalar) (state : (Arena κ)) (result : (Scan κ)) : Prop where
  grownFrom : NodesExtend state result.arena
  next : result.arena.next = state.next
  wf : WellFormed key result.arena
  ordered : OrderedArena result.arena
  parents : ParentFence result.arena (id + 1)
  routed : ∀ after, result = .complete after → ∀ c ∈ letters,
    ∃ n ∈ after.nodes, n.key = Ops.advance parent.key c ∧ Shortlex n.word (parent.word ++ [c])

theorem scan_spec (key : κ) (limits : Limits) (id : Nat)
    (parent : (Node κ)) (letters : List Scalar) (state : (Arena κ))
    (good : WellFormed key state) (known : state.nodes[id]? = some parent)
    (order : OrderedArena state) (sorted : letters.Pairwise (fun a b => a.val ≤ b.val))
    (fence : EdgeFence state id letters) :
    ScanSpec key id parent letters state (scan limits id parent letters state) := by
  induction letters generalizing state with
  | nil =>
      refine ⟨extension_self state, rfl, good, order, ?_, ?_⟩
      · exact fun n hn p c he => Nat.lt_succ_of_le (fence n hn p c he).1
      · intro after h c hc
        cases hc
  | cons c cs ih =>
      have tailFence := fence_tail fence
      obtain ⟨each,later⟩ := List.pairwise_cons.mp sorted
      have parents : ParentFence state (id + 1) :=
        fun n hn p c he => Nat.lt_succ_of_le (fence n hn p c he).1
      simp only [scan]
      split
      · exact ⟨⟨[],by simp [Scan.arena]⟩,rfl,good,order,parents,fun _ h => by cases h⟩
      · have before n (hn : n ∈ state.nodes) :=
          old_precedes_child state key id parent good order known (c :: cs) fence c
            List.mem_cons_self n hn
        split
        next old =>
          let generated : (Arena κ) :=
            {state with polls := state.polls + 1, transitions := state.transitions + 1}
          have tr := ih generated good known order later tailFence
          refine ⟨tr.grownFrom,tr.next,tr.wf,tr.ordered,tr.parents, ?_⟩
          intro after done a ha
          rcases List.mem_cons.mp ha with rfl | later
          · obtain ⟨node,hp,same⟩ := List.mem_map.mp old
            have grow := tr.grownFrom
            rw [done] at grow
            exact ⟨node, extension_mem grow hp, same, before node hp⟩
          · exact tr.routed after done a later
        next fresh =>
          split
          · exact ⟨⟨[],by simp [Scan.arena]⟩,rfl,good,order,parents,fun _ h => by cases h⟩
          · let grown : (Arena κ) :=
              {nodes := state.nodes ++ [child id parent c], next := state.next,
               polls := state.polls + 1, transitions := state.transitions + 1}
            have ext : NodesExtend state grown := ⟨_,rfl⟩
            have hw : WellFormed key grown := wf_extend key state id parent c good known fresh
            have ho : OrderedArena grown := List.pairwise_append.mpr ⟨order, by simp, by
              intro n hn x hx
              obtain rfl := List.mem_singleton.mp hx
              exact before n hn⟩
            have tr := ih grown hw (extension_get ext id parent known) ho later
              (fence_append state id parent c cs fence each)
            refine ⟨extension_trans ext tr.grownFrom,tr.next,tr.wf,tr.ordered,tr.parents,?_⟩
            intro after done a ha
            rcases List.mem_cons.mp ha with rfl | later
            · have grow := tr.grownFrom
              rw [done] at grow
              exact ⟨child id parent a, extension_mem grow
                (List.mem_append_right _ List.mem_cons_self), rfl, WordOrder.refl _⟩
            · exact tr.routed after done a later

def Routed (q : Query) (a : (Arena κ)) (node : (Node κ)) : Prop :=
  Ops.dead q node.key = true ∨ ∀ c ∈ Ops.successors q node.key,
    ∃ n ∈ a.nodes, n.key = Ops.advance node.key c ∧ Shortlex n.word (node.word ++ [c])

def Past (q : Query) (a : (Arena κ)) (cut : Nat) : Prop :=
  ∀ (i : Nat) (n : (Node κ)), i < cut → a.nodes[i]? = some n →
    Ops.classify q n.key = none ∧ Routed q a n

omit [DecidableEq κ] in
theorem past_step (q : Query) (before after : (Arena κ)) (n : (Node κ))
    (old : Past q before before.next) (add : NodesExtend before after)
    (head : before.nodes[before.next]? = some n)
    (reject : Ops.classify q n.key = none) (routed : Routed q after n) :
    Past q after (before.next + 1) := by
  intro i x hi hx
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with older | current
  · have bound := get_index_lt head
    obtain ⟨added,shape⟩ := add
    have hbefore := hx
    rw [shape,List.getElem?_append_left (Nat.lt_trans older bound)] at hbefore
    obtain ⟨verdict,route⟩ := old i x older hbefore
    refine ⟨verdict, route.imp_right ?_⟩
    intro steps c hc
    obtain ⟨m,hm,key,word⟩ := steps c hc
    exact ⟨m,extension_mem ⟨added,shape⟩ hm,key,word⟩
  · subst i
    have same := Option.some.inj (hx.symm.trans (extension_get add _ _ head))
    subst x
    exact ⟨reject,routed⟩

def DefinitiveEvidence (q : Query) (r : (Report κ)) : Prop :=
  match r.stop with
  | .found id rel =>
      ∃ n : (Node κ), r.arena.nodes[id]? = some n ∧ Ops.classify q n.key = some rel ∧ Past q r.arena id
  | .exhausted => r.arena.nodes.length ≤ r.arena.next ∧ Past q r.arena r.arena.next
  | _ => True

structure DriveSpec (q : Query) (key : κ) (before : (Arena κ)) (report : (Report κ)) : Prop where
  frame : NodesExtend before report.arena
  wf : WellFormed key report.arena
  ordered : OrderedArena report.arena
  definitive : DefinitiveEvidence q report

theorem drive_spec (q : Query) (start : κ) (limits : Limits) (fuel : Nat) (a : (Arena κ))
    (wf : WellFormed start a) (inOrder : OrderedArena a)
    (parents : ParentFence a a.next) (past : Past q a a.next) :
    DriveSpec q start a (drive q limits fuel a) := by
  induction fuel generalizing a with
  | zero =>
      rw [drive.eq_1]
      split
      · rename_i atEnd
        refine ⟨extension_self a, wf, inOrder, ?_⟩
        exact ⟨List.getElem?_eq_none_iff.mp atEnd,past⟩
      · exact ⟨extension_self a,wf,inOrder,trivial⟩
  | succ fuel ih =>
      rw [drive.eq_2]
      split
      · rename_i atEnd
        exact ⟨extension_self a,wf,inOrder,⟨List.getElem?_eq_none_iff.mp atEnd,past⟩⟩
      · rename_i n hn
        let head : (Arena κ) := {a with next := a.next + 1, polls := a.polls + 1}
        have same : NodesExtend a head := ⟨[],by simp [head]⟩
        have goodHead : WellFormed start head := wf
        have orderHead : OrderedArena head := inOrder
        split
        · exact ⟨same,goodHead,orderHead,trivial⟩
        · split
          next rel verdict => exact ⟨same,goodHead,orderHead,⟨n,hn,verdict,past⟩⟩
          next verdict =>
            split
            next pruned =>
              have processed := past_step q a head n past same hn verdict (Or.inl pruned)
              have hparents : ParentFence head head.next :=
                fun x hx i c edge => Nat.lt_succ_of_lt (parents x hx i c edge)
              have rest := ih head goodHead orderHead hparents processed
              exact ⟨extension_trans same rest.frame,rest.wf,rest.ordered,rest.definitive⟩
            next live =>
              have fence : EdgeFence head a.next (Ops.successors q n.key) := by
                intro x hx i c edge
                have old := parents x hx i c edge
                exact ⟨Nat.le_of_lt old,fun e => False.elim (Nat.ne_of_lt old e)⟩
              have tr := scan_spec start limits a.next n (Ops.successors q n.key) head goodHead hn
                orderHead (Ops.sorted q n.key) fence
              change DriveSpec q start a (match scan limits a.next n (Ops.successors q n.key) head with
                | .complete after => drive q limits fuel after
                | .timeout after => ⟨.edgeTimeout,after⟩
                | .limit after => ⟨.stateLimit,after⟩)
              split
              next after scanned =>
                have route := tr.routed after scanned
                rw [scanned] at tr
                have growth := extension_trans same tr.grownFrom
                have past' := past_step q a after n past growth hn verdict (Or.inr route)
                have newNext : after.next = a.next + 1 := tr.next
                have rest := ih after tr.wf tr.ordered (newNext.symm ▸ tr.parents)
                  (newNext.symm ▸ past')
                exact ⟨extension_trans growth rest.frame,rest.wf,rest.ordered,rest.definitive⟩
              next after scanned =>
                rw [scanned] at tr
                exact ⟨extension_trans same tr.grownFrom,tr.wf,tr.ordered,trivial⟩
              next after scanned =>
                rw [scanned] at tr
                exact ⟨extension_trans same tr.grownFrom,tr.wf,tr.ordered,trivial⟩

theorem run_spec (q : Query) (start : κ) (limits : Limits) :
    DriveSpec q start (initial start) (run q start limits) := by
  apply drive_spec q start limits _ _ (start_wf start)
  · simp [OrderedArena, initial]
  · intro n hn p c he
    obtain rfl := List.mem_singleton.mp hn
    cases he
  · intro i n hi
    simp [initial] at hi

section Meaning

variable [LawfulOps κ]

omit [DecidableEq κ] in
theorem target_residual_core (q : Query) (key : κ) (prefixWord w : List Scalar) :
    Ops.target q (residual key prefixWord) w ↔ Ops.target q key (prefixWord ++ w) := by
  induction prefixWord generalizing key with
  | nil => rfl
  | cons c cs ih =>
      rw [residual, ih, LawfulOps.steps, List.cons_append]

def EarlierSet := List Scalar → Prop

theorem earlier_set_suffix (P : EarlierSet)
    (down : ∀ u v, Shortlex u v → P v → P u)
    (u v : List Scalar) (h : P (u ++ v)) : P u := by
  by_cases nil : v = []
  · simpa [nil] using h
  · apply down _ _ (Or.inl ?_) h
    simp only [RustSearchOrder.scalars, List.length_map, List.length_append]
    have positive : 0 < v.length := List.length_pos_iff.mpr nil
    omega

omit [DecidableEq κ] in
/-- Every representative step from a settled key leaves a no-later retained
candidate. Induction on the proposed suffix reaches a settled rejection. -/
theorem rejects_earlier (q : Query) (start : κ) (a : (Arena κ)) (cut : Nat)
    (wf : WellFormed start a) (past : Past q a cut)
    (single : q = .single → Ops.unarySafe start)
    (P : EarlierSet) (down : ∀ u v, Shortlex u v → P v → P u)
    (included : ∀ (i : Nat) (n : (Node κ)), a.nodes[i]? = some n → P n.word → i < cut)
    (w : List Scalar) :
    ∀ (i : Nat) (n : (Node κ)), a.nodes[i]? = some n → P (n.word ++ w) → ¬ Ops.target q n.key w := by
  induction w with
  | nil =>
      intro i n hn kept possible
      obtain ⟨rel,hit⟩ := (LawfulOps.classifies q n.key).mpr possible
      have earlier := included i n hn (by simpa using kept)
      rw [(past i n earlier hn).1] at hit
      cases hit
  | cons c cs ih =>
      intro i n hn kept possible
      have earlier := included i n hn (earlier_set_suffix P down _ _ kept)
      obtain ⟨reject,routed⟩ := past i n earlier hn
      rcases routed with dead | covered
      · exact LawfulOps.prunes q n.key dead _ possible
      · have rightNull (unary : q = .single) : Ops.unarySafe n.key := by
          rw [(wf.2 i n hn).1]
          exact residual_unary start n.word (single unary)
        have next := (LawfulOps.steps q n.key c cs).mpr possible
        obtain ⟨r,hr,le,same⟩ := LawfulOps.covers q n.key c cs rightNull next
        obtain ⟨child,live,key,before⟩ := covered r hr
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp live
        have smaller := RustSearchOrder.siblings_in_order n.word r c le
        have noLater := RustSearchOrder.continuation_order (before.trans smaller) cs
        have pChild : P (child.word ++ cs) :=
          down _ _ noLater (by simpa only [List.append_assoc, List.singleton_append] using kept)
        apply ih j child hj pChild
        rw [key,same]
        exact next

theorem found_minimal (q : Query) (start : κ) (limits : Limits)
    (single : q = .single → Ops.unarySafe start) (id : Nat) (rel : Relation)
    (result : (run q start limits).stop = .found id rel) :
    ∃ w, reconstruct (run q start limits).arena (run q start limits).arena.nodes.length id = some w ∧
      Ops.target q start w ∧ ∀ v, Ops.target q start v → Shortlex w v := by
  let out := run q start limits
  have h := run_spec q start limits
  have facts := h.definitive
  simp only [DefinitiveEvidence, result] at facts
  obtain ⟨n,hn,hit,past⟩ := facts
  have exactKey := (h.wf.2 id n hn).1
  refine ⟨n.word,reconstruct_exact out.arena start h.wf _ _ (get_index_lt hn) n hn, ?_, ?_⟩
  · have target := (LawfulOps.classifies q n.key).mp ⟨rel,hit⟩
    rw [exactKey, target_residual_core, List.append_nil] at target
    exact target
  · intro v yes
    by_contra smaller
    let P : EarlierSet := fun w => ¬ Shortlex n.word w
    have down (a b : List Scalar) (le : Shortlex a b) (isEarlier : P b) : P a :=
      fun h => isEarlier (h.trans le)
    have included (i : Nat) (x : (Node κ)) (hx : out.arena.nodes[i]? = some x)
        (he : P x.word) : i < id := by
      by_contra no
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt no) with rfl | after
      · obtain rfl := Option.some.inj (hx.symm.trans hn)
        exact he (WordOrder.refl _)
      · exact he (earlier_node _ h.ordered id i n x hn hx after)
    let root : (Node κ) := ⟨start,none,[]⟩
    have atRoot : out.arena.nodes[0]? = some root :=
      extension_get h.frame 0 root rfl
    exact rejects_earlier q start out.arena id h.wf past single P down included v 0 root atRoot
      smaller yes

theorem exhausted_no_witness (q : Query) (start : κ) (limits : Limits)
    (single : q = .single → Ops.unarySafe start)
    (result : (run q start limits).stop = .exhausted) : ∀ w, ¬ Ops.target q start w := by
  let out := run q start limits
  have h := run_spec q start limits
  have facts := h.definitive
  simp only [DefinitiveEvidence, result] at facts
  obtain ⟨cut,past⟩ := facts
  let root : (Node κ) := ⟨start,none,[]⟩
  have atRoot : out.arena.nodes[0]? = some root := extension_get h.frame 0 root rfl
  intro w
  exact rejects_earlier q start _ _ h.wf past single (fun _ => True) (fun _ _ _ _ => trivial)
    (fun i n hn _ => Nat.lt_of_lt_of_le (get_index_lt hn) cut) w 0 root atRoot trivial

end Meaning

structure ClosedSpace (start : κ) (space : Finset κ) : Prop where
  root : start ∈ space
  closed : ∀ k ∈ space, ∀ c, Ops.advance k c ∈ space

def LiveClock (limits : Limits) : Prop :=
  ∀ i, limits.clock i < limits.deadline

omit [DecidableEq κ] in
theorem residual_in_space (start : κ) (space : Finset κ)
    (closed : ∀ k ∈ space, ∀ c, Ops.advance k c ∈ space) (seed : start ∈ space) (w : List Scalar) :
    residual start w ∈ space := by
  induction w generalizing start with
  | nil => exact seed
  | cons c cs ih =>
      rw [residual]
      exact ih (Ops.advance start c) (closed start seed c)

omit [DecidableEq κ] in
theorem known_in_space (key : κ) (space : Finset κ) (closed : ClosedSpace key space)
    (a : (Arena κ)) (wf : WellFormed key a) (n : (Node κ)) (hn : n ∈ a.nodes) : n.key ∈ space := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hn
  rw [(wf.2 i n hi).1]
  exact residual_in_space key space closed.closed closed.root _

theorem all_nodes_fit (key : κ) (space : Finset κ) (closed : ClosedSpace key space)
    (a : (Arena κ)) (wf : WellFormed key a) : a.nodes.length ≤ space.card := by
  have subset : (a.nodes.map Node.key).toFinset ⊆ space := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact known_in_space key space closed a wf n hn
  have hcard := Finset.card_le_card subset
  simpa [List.toFinset_card_of_nodup wf.1] using hcard

theorem fresh_fits (key : κ) (space : Finset κ) (closed : ClosedSpace key space)
    (a : (Arena κ)) (wf : WellFormed key a) (fresh : κ) (hf : fresh ∈ space)
    (new : fresh ∉ a.nodes.map Node.key) : a.nodes.length < space.card := by
  have subset : insert fresh (a.nodes.map Node.key).toFinset ⊆ space := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hf
    · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
      exact known_in_space key space closed a wf n hn
  have hcard := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem (fun h => new (List.mem_toFinset.mp h)),
    List.toFinset_card_of_nodup wf.1, List.length_map] at hcard
  omega

theorem scan_complete (key : κ) (space : Finset κ) (closed : ClosedSpace key space)
    (limits : Limits) (room : space.card ≤ limits.maxStates) (timely : LiveClock limits)
    (id : Nat) (parent : (Node κ)) (letters : List Scalar) (a : (Arena κ))
    (wf : WellFormed key a) (known : a.nodes[id]? = some parent) :
    ∃ b, scan limits id parent letters a = .complete b := by
  induction letters generalizing a with
  | nil => exact ⟨a,rfl⟩
  | cons c cs ih =>
      have tick : ¬limits.deadline ≤ limits.clock a.polls := Nat.not_le_of_gt (timely _)
      simp only [scan, ite_eq_right tick]
      let state : (Arena κ) := {a with polls := a.polls + 1, transitions := a.transitions + 1}
      by_cases hit : (child id parent c).key ∈ a.nodes.map Node.key
      · simpa only [ite_eq_left hit] using ih state wf known
      · have reachable := known_in_space key space closed a wf parent (List.mem_iff_getElem?.mpr ⟨id,known⟩)
        have member : (child id parent c).key ∈ space := closed.closed _ reachable c
        have fits : ¬ limits.maxStates ≤ a.nodes.length :=
          Nat.not_le_of_gt (Nat.lt_of_lt_of_le (fresh_fits key space closed a wf _ member hit) room)
        let grown : (Arena κ) := {state with nodes := a.nodes ++ [child id parent c]}
        have ext : NodesExtend a grown := ⟨_,rfl⟩
        simpa only [ite_eq_right hit, ite_eq_right fits] using
          ih grown (wf_extend key a id parent c wf known hit) (extension_get ext _ _ known)

theorem drive_definitive (q : Query) (key : κ) (space : Finset κ) (closed : ClosedSpace key space)
    (limits : Limits) (room : space.card ≤ limits.maxStates) (timely : LiveClock limits)
    (fuel : Nat) (a : (Arena κ)) (wf : WellFormed key a) (ord : OrderedArena a)
    (parents : ParentFence a a.next) (gas : limits.maxStates ≤ fuel + a.next) :
    (drive q limits fuel a).stop.definitive := by
  induction fuel generalizing a with
  | zero =>
      have fit := all_nodes_fit key space closed a wf
      have exhausted : a.nodes[a.next]? = none :=
        List.getElem?_eq_none_iff.mpr (by omega)
      rw [drive.eq_1,exhausted]
      exact trivial
  | succ fuel ih =>
      rw [drive.eq_2]
      split
      · exact trivial
      · rename_i n hn
        let head : (Arena κ) := {a with next := a.next + 1, polls := a.polls + 1}
        have tick : ¬limits.deadline ≤ limits.clock a.polls := Nat.not_le_of_gt (timely _)
        simp only [ite_eq_right tick]
        split
        · exact trivial
        · split
          · exact ih head wf ord (fun x hx i c he => Nat.lt_succ_of_lt (parents x hx i c he))
              (by dsimp [head]; omega)
          · obtain ⟨b,done⟩ := scan_complete key space closed limits room timely
              a.next n (Ops.successors q n.key) head wf hn
            have edge : EdgeFence head a.next (Ops.successors q n.key) := by
              intro x hx i c he
              have old := parents x hx i c he
              exact ⟨Nat.le_of_lt old,fun eq => False.elim (Nat.ne_of_lt old eq)⟩
            have s := scan_spec key limits a.next n (Ops.successors q n.key) head wf hn ord
              (Ops.sorted q n.key) edge
            change (match scan limits a.next n (Ops.successors q n.key) head with
              | .complete next => drive q limits fuel next
              | .timeout after => ⟨.edgeTimeout,after⟩
              | .limit after => ⟨.stateLimit,after⟩).stop.definitive
            rw [done]
            rw [done] at s
            have next : b.next = a.next + 1 := s.next
            exact ih b s.wf s.ordered (next.symm ▸ s.parents) (by omega)

theorem run_definitive (q : Query) (key : κ) (space : Finset κ) (closed : ClosedSpace key space)
    (limits : Limits) (room : space.card ≤ limits.maxStates) (timely : LiveClock limits) :
    (run q key limits).stop.definitive := by
  apply drive_definitive q key space closed limits room timely _ _ (start_wf key)
  · simp [OrderedArena, initial]
  · intro n hn p c he
    obtain rfl := List.mem_singleton.mp hn
    cases he
  · exact (Nat.le_max_right _ _).trans (Nat.le_add_right _ _)


end Fifo

instance : Fifo.Ops Key where
  advance := advance
  classify := classify
  dead := dead
  successors := successors
  sorted := fun q k => symbolic_sorted (labels q k)
  target := Target
  unarySafe := fun key => key.2 = .null

instance : Fifo.LawfulOps Key where
  classifies := classify_correct
  steps := target_step
  prunes := dead_rejects
  covers := successor_cover
  preserve_unary := by
    intro k c h
    change k.2 = Reg.null at h
    change (advance k c).2 = Reg.null
    simp only [advance,h,derive,deriveWith]

open Fifo (ClosedSpace LiveClock found_minimal exhausted_no_witness
  run_definitive reconstruct)

def run (q : Query) (key : Key) (limits : Limits) : Fifo.Report Key :=
  Fifo.run q key limits

/-- Cache use leaves the exact key unchanged under the entry invariant, even
when different residuals collide and when both operands share a cache. -/
theorem cached_edge (hash : Reg × Scalar → UInt64) (cache : List (RustResidualCache.Entry
      (Reg × Scalar) Reg))
    (ok : RustResidualCache.Valid hash (fun p => derive p.2 p.1) cache)
    (key : Key) (c : Scalar) :
    let l := RustResidualCache.memo hash (fun p => derive p.2 p.1) (key.1,c) cache
    let r := RustResidualCache.memo hash (fun p => derive p.2 p.1) (key.2,c) l.2
    (l.1,r.1) = advance key c ∧ RustResidualCache.Valid hash (fun p => derive p.2 p.1) r.2 := by
  let run (p : Reg × Scalar) := derive p.2 p.1
  obtain ⟨left,valid⟩ := RustResidualCache.cache_transparency hash run (key.1,c) cache ok
  obtain ⟨right,valid'⟩ := RustResidualCache.cache_transparency hash run (key.2,c) _ valid
  exact ⟨Prod.ext left right,valid'⟩

def sourceStart : Query → RustAstAdapter.Expr → RustAstAdapter.Expr → Key
  | .single, a, _ => (Reg.fromExpr a,.null)
  | .product _, a, b => (Reg.fromExpr a,Reg.fromExpr b)

def SourceTarget (q : Query) (a b : RustAstAdapter.Expr) (w : List Scalar) : Prop :=
  match q with
  | .single => w ∈ a.denote
  | .product k => w ∈ RustNfaBackend.relationLanguage k a.denote b.denote

theorem source_target (q : Query) (a b : RustAstAdapter.Expr) (w : List Scalar) :
    Target q (sourceStart q a b) w ↔ SourceTarget q a b w := by
  cases q <;> simp [Target, SourceTarget, sourceStart, Reg.fromExpr_correct]

/-- Every definitive result uses the source AST semantics and global
scalar-shortlex order. A sufficient exact-state cap and a clock supplying
all required observations guarantee a definitive result. -/
theorem backend_contract (q : Query) (a b : RustAstAdapter.Expr) (limits : Limits) :
    let key := sourceStart q a b
    let out := run q key limits
    (∀ id rel, out.stop = .found id rel → ∃ w,
      reconstruct out.arena out.arena.nodes.length id = some w ∧ SourceTarget q a b w ∧
        ∀ v, SourceTarget q a b v → Shortlex w v) ∧
    (out.stop = .exhausted → ∀ w, ¬ SourceTarget q a b w) ∧
    (∃ space : Finset Key, ClosedSpace key space ∧
      (space.card ≤ limits.maxStates → LiveClock limits → out.stop.definitive)) := by
  let key := sourceStart q a b
  let out := run q key limits
  have unary : q = .single → key.2 = .null := by rintro rfl; rfl
  have normal : key.1.Normal ∧ key.2.Normal := by
    cases q with
    | single => exact ⟨Reg.fromExpr_normal a,Reg.Normal.null⟩
    | product => exact ⟨Reg.fromExpr_normal a,Reg.fromExpr_normal b⟩
  refine ⟨?_, ?_, ?_⟩
  · intro id rel h
    obtain ⟨w,hw,accepted,least⟩ := found_minimal q key limits unary id rel h
    exact ⟨w,hw,(source_target q a b w).mp accepted,
      fun v hv => least v ((source_target q a b v).mpr hv)⟩
  · intro h w yes
    exact exhausted_no_witness q key limits unary h w ((source_target q a b w).mpr yes)
  · obtain ⟨ls,rs,here,steps⟩ := finite_key_space key normal
    let space := ls ×ˢ rs
    have closed : ClosedSpace key space := ⟨here,steps⟩
    exact ⟨space,closed,run_definitive q key space closed limits⟩

end RegexRel.RustDerivativeSearch
