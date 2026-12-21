module

public import RegexRel.SourceMatch.Resource.ResidentScratch
public import RegexRel.SourceMatch.Resource.Builtin
public import RegexRel.SourceMatch.Resource.ForwardQualified
public import RegexRel.SourceMatch.Resource.ForwardJson

/-! Charge the epsilon, tailed and survivor sets of the captured
Antimirov DAG traversal. A shared node is counted once per unfolded
occurrence. A hit can erase the entire subtree from the charge.
Deep encodings are in structural words. The final phase planner
converts to bytes under explicit growth and per-frame layout rates. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.RouteStorage

open RustAntimirovSearch (Plan Cursor compile compileMany Build BuildGroup Stable
  emptyCursor finish allocate allocate_old allocate_root)
open RustPartialDag (Op Dag)
open RustResidualAlgebra (Reg)
open RustDerivativeCarrier (thenReg)
open MatchRelD3MirDag (State Address empty execute entered capturedWalk install Present)
open Deep (words payload)
open Deep.Partial (planWords listWords)

set_option maxHeartbeats 650000

/-- Structural weight of a DAG, expanding each pointer occurrence.
This dominates the table row count and accumulates all pending tails. -/
def weight (g : Dag) (i : Nat) : Nat :=
  match g i with
  | .empty => 1
  | .leaf r _ => 1 + words r
  | .union l r => 1 + weight g l.val + weight g r.val
  | .many js => 2 + (js.map (fun j => weight g j.val)).sum
  | .thenAll j t _ => 1 + weight g j.val + words t
termination_by i
decreasing_by all_goals exact Fin.isLt _

theorem stable_weight (g h : Dag) (i : Nat) (same : ∀ j ≤ i, g j = h j) :
    weight g i = weight h i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    conv_lhs => rw [weight]
    conv_rhs => rw [weight]
    rw [same i le_rfl]
    have child (j : Fin i) : weight g j = weight h j :=
      ih j j.isLt (fun k hk => same k (hk.trans j.isLt.le))
    cases h i with
    | empty | leaf => rfl
    | union l r => simp only [child l,child r]
    | many js =>
      have eq : js.map (fun j => weight g j.val) = js.map (fun j => weight h j.val) :=
        List.map_congr_left (fun j _ => child j)
      exact congrArg (fun xs => 2 + List.sum xs) eq
    | thenAll j _ _ => simp only [child j]

theorem older {a b : Cursor} (prior : Stable a b) (i : Fin a.next) :
    weight b.graph i = weight a.graph i :=
  stable_weight _ _ _ (fun j hj => prior j (hj.trans_lt i.isLt))

theorem saved (s : Cursor) (op : Op s.next) (i : Fin s.next) :
    weight (allocate s op).graph i = weight s.graph i := older (allocate_old s op) i

def rootWeight {s : Cursor} (b : Build s) := weight b.after.graph b.root

def groupWeight {s : Cursor} (b : BuildGroup s) :=
  (b.roots.map (fun j => weight b.after.graph j.val)).sum

theorem compile_weight (p : Plan) (s : Cursor) : rootWeight (compile p s) = planWords p := by
  revert s
  induction p using Plan.rec
      (motive_2 := fun ps => ∀ s, groupWeight (compileMany ps s) = listWords ps) with
  | empty => intro s; rw [compile,planWords,rootWeight,finish,weight,allocate_root]
  | leaf r => intro s; rw [compile,planWords,rootWeight,finish,weight,allocate_root]
  | union a b ia ib =>
      intro s
      rw [compile,planWords]
      let x := compile a s
      let y := compile b x.after
      let op := Op.union (Fin.castLE y.grew x.root) y.root
      change weight (allocate y.after op).graph y.after.next = _
      rw [weight,allocate_root]
      change 1 + weight (allocate y.after op).graph (Fin.castLE y.grew x.root) +
        weight (allocate y.after op).graph y.root = _
      rw [saved,saved]
      exact congrArg₂ (· + ·) (congrArg (1 + ·) ((older y.frozen x.root).trans (ia s))) (ib x.after)
  | many ps ih =>
      intro s
      rw [compile,planWords]
      let b := compileMany ps s
      let op := Op.many b.roots
      change weight (allocate b.after op).graph b.after.next = _
      rw [weight,allocate_root]
      change 2 + (b.roots.map (fun j => weight (allocate b.after op).graph j.val)).sum = _
      exact congrArg (2 + ·) ((congrArg List.sum
        (List.map_congr_left (fun j _ => saved b.after op j))).trans (ih s))
  | thenAll p t ih =>
      intro s
      rw [compile,planWords]
      let b := compile p s
      let op := Op.thenAll b.root t.val t.property
      change weight (allocate b.after op).graph b.after.next = _
      rw [weight,allocate_root]
      change 1 + weight (allocate b.after op).graph b.root + words t.val = _
      exact congrArg (fun n => 1 + n + words t.val) ((saved b.after op b.root).trans (ih s))
  | nil => rename_i s; rw [compileMany,groupWeight,listWords]; rfl
  | cons p ps head tail =>
      rename_i s
      rw [compileMany,groupWeight,listWords]
      let a := compile p s
      let b := compileMany ps a.after
      change weight b.after.graph a.root.val + groupWeight b = _
      exact congrArg₂ (· + ·) ((older b.frozen a.root).trans (head s)) (tail a.after)

/-- Cardinalities count successful insertions, distinguishing epsilon
addresses from pairs of an address and a nontrivial continuation. -/
def count (s : State) := s.epsilon.card + s.tailed.card + s.seen.card

structure Inside (s t : State) : Prop where
  epsilon : s.epsilon ⊆ t.epsilon
  tailed : s.tailed ⊆ t.tailed
  survivors : s.seen ⊆ t.seen

def Width (s : State) (m : Nat) : Prop :=
  (∀ t ∈ s.tailed, words t.2 ≤ m) ∧ (∀ r ∈ s.seen, words r ≤ m)

structure Extends (s t : State) (n m : Nat) : Prop extends Inside s t where
  growth : count t ≤ count s + n
  safe : Width t m

theorem stable (s : State) (m : Nat) (ok : Width s m) : Extends s s 0 m :=
  ⟨⟨fun _ h => h,fun _ h => h,fun _ h => h⟩,le_rfl,ok⟩

variable {s t u : State} {a b m : Nat}

theorem extend (x : Extends s t a m) (y : Extends t u b m) : Extends s u (a+b) m := by
  refine ⟨⟨x.epsilon.trans y.epsilon,x.tailed.trans y.tailed,x.survivors.trans y.survivors⟩,
    ?_,y.safe⟩
  have := x.growth
  have := y.growth
  omega

theorem weaken (x : Extends s t a m) (le : a ≤ b) : Extends s t b m :=
  ⟨x.toInside,x.growth.trans (Nat.add_le_add_left le _),x.safe⟩

theorem installed (p : Address) (tail : Reg) (ok : Width s m) (small : words tail ≤ m) :
    Extends s (install p tail s) 1 m := by
  unfold install
  split
  · refine ⟨⟨Finset.subset_insert ..,fun _ h => h,fun _ h => h⟩,?_,ok⟩
    have h := Finset.card_insert_le p s.epsilon
    simp only [count]
    omega
  · refine ⟨⟨fun _ h => h,Finset.subset_insert ..,fun _ h => h⟩,?_,⟨?_,ok.2⟩⟩
    · have h := Finset.card_insert_le (p,tail) s.tailed
      simp only [count]
      omega
    · intro v member
      rcases Finset.mem_insert.mp member with rfl|h
      · exact small
      · exact ok.1 _ h

theorem entered_bound (p : Address) (tail : Reg) (ok : Width s m) (small : words tail ≤ m)
    (body : State → State) (run : ∀ t, Width t m → Extends t (body t) a m) :
    Extends s (entered capturedWalk true p tail s body) (1+a) m := by
  have step := installed p tail ok small
  simp only [entered,MatchRelD3MirDag.captured_visit]
  split
  · exact extend step (run _ step.safe)
  · exact weaken step (Nat.le_add_right ..)

theorem combine (r tail : Reg) : words (thenReg r tail) ≤ 2 + words r + words tail := by
  have := Deep.mk_concat [r,tail]
  simpa only [thenReg,Deep.payload_cons,show payload [] = 0 from rfl,Nat.add_zero,Nat.add_assoc]
    using this

theorem fold_bound {n : Nat} (g : Dag) (tail : Reg) (js : List (Fin n))
    (ok : Width s m)
    (work : ∀ j : Fin n, words tail + 2 * weight g j ≤ m →
      ∀ st, Width st m → Extends st (execute capturedWalk thenReg g j tail st) (2 * weight g j) m)
    (fits : words tail + 2 * (js.map (fun j => weight g j.val)).sum ≤ m) :
    Extends s (js.foldl (fun st (j : Fin n) => execute capturedWalk thenReg g j.val tail st) s)
      (2 * (js.map (fun j => weight g j.val)).sum) m := by
  induction js generalizing s with
  | nil => simpa using stable s m ok
  | cons j rest ih =>
    simp only [List.map_cons,List.sum_cons] at fits ⊢
    have first := work j (by omega) s ok
    rw [Nat.mul_add]
    exact extend first (ih first.safe (by omega))

theorem survival (r : Reg) (ok : Width s m) (small : words r ≤ m) :
    Extends s {s with seen := insert r s.seen} 1 m := by
  refine ⟨⟨fun _ h => h,fun _ h => h,Finset.subset_insert ..⟩,?_,ok.1,?_⟩
  · have h := Finset.card_insert_le r s.seen
    simp only [count]
    omega
  · intro v member
    rcases Finset.mem_insert.mp member with rfl|h
    · exact small
    · exact ok.2 _ h

/-- Execute the actual checked MIR walk, not an unshared term set.
Each union may install two addresses, a group installs one vector
key, and a pending tail may add another structural table entry. -/
theorem visitor (g : Dag) (i : Nat) (tail : Reg)
    (fits : words tail + 2 * weight g i ≤ m) (ok : Width s m) :
    Extends s (execute capturedWalk thenReg g i tail s) (2 * weight g i) m := by
  induction i using Nat.strong_induction_on generalizing s tail with
  | ind i ih =>
    rw [weight] at fits
    rw [execute,weight]
    cases shape : g i <;> rw [shape] at fits <;> dsimp only at fits ⊢
    · exact weaken (stable s m ok) (Nat.zero_le _)
    · rename_i r _
      simp only [show capturedWalk.leafEpsTag = 1 from rfl,MatchRelD3MirDag.eps_tag]
      have h := combine r tail
      split <;> split
      · exact weaken (stable s m ok) (Nat.zero_le _)
      · exact weaken (survival r ok (by omega)) (by omega)
      · exact weaken (stable s m ok) (Nat.zero_le _)
      · exact weaken (survival (thenReg r tail) ok (by omega)) (by omega)
    · rename_i l r
      simp only [show capturedWalk.leftFresh = true from rfl,show capturedWalk.rightFresh = true from rfl]
      have first := entered_bound (.node l.val) tail ok (by omega)
        (execute capturedWalk thenReg g l tail) (fun _ => ih l l.isLt tail (by omega))
      have last := entered_bound (.node r.val) tail first.safe (by omega)
        (execute capturedWalk thenReg g r tail) (fun _ => ih r r.isLt tail (by omega))
      exact weaken (extend first last) (by omega)
    · rename_i js
      have each (j : Fin i) (small : words tail + 2 * weight g j ≤ m) (st : State)
          (safe : Width st m) := ih j j.isLt tail small safe
      simp only [show capturedWalk.groupFresh = true from rfl]
      exact weaken (entered_bound (.group i) tail ok (by omega)
        (fun marked => js.foldl (fun st j => execute capturedWalk thenReg g j.val tail st) marked)
        (fun _ ht => fold_bound g tail js ht each (by omega))) (by omega)
    · rename_i j pending _
      simp only [show capturedWalk.composeEpsTag = 1 from rfl,MatchRelD3MirDag.eps_tag]
      let combined := if tail = .eps then pending else thenReg pending tail
      have small : words combined + 2 * weight g j ≤ m := by
        have := combine pending tail
        unfold combined
        split <;> omega
      exact weaken (entered_bound (.node j.val) combined ok (by omega)
        (execute capturedWalk thenReg g j combined) (fun _ => ih j j.isLt combined small)) (by omega)

open MatchRelD1MirConstruct (thenImage capturedConstruct captured_then_exact)

def visitPlan (p : Plan) : State :=
  let graph := compile p emptyCursor
  execute capturedWalk (thenImage capturedConstruct) graph.after.graph graph.root .eps empty

def keyLimit (w : Nat) := words .eps + 2 * w

theorem visitor_plan (p : Plan) :
    count (visitPlan p) ≤ 2 * planWords p ∧ Width (visitPlan p) (keyLimit (planWords p)) := by
  have introState : Width empty (keyLimit (planWords p)) := by simp [Width,empty]
  let graph := compile p emptyCursor
  have work : weight graph.after.graph graph.root = planWords p := compile_weight p _
  have step := visitor graph.after.graph graph.root .eps
    (show words .eps + 2 * weight graph.after.graph graph.root ≤ keyLimit (planWords p) by
      rw [work]; exact le_rfl) introState
  have old := step.growth
  simp only [work,count,empty,Finset.card_empty,Nat.zero_add] at old
  have implementation : thenImage capturedConstruct = thenReg :=
    funext fun left => funext fun right => captured_then_exact left right
  unfold visitPlan
  rw [implementation]
  exact ⟨old,step.safe⟩

theorem intermediate (p : Plan) (cut : Inside s (visitPlan p)) :
    count s ≤ 2 * planWords p ∧ Width s (keyLimit (planWords p)) := by
  obtain ⟨n,bounded⟩ := visitor_plan p
  exact ⟨(Nat.add_le_add (Nat.add_le_add (Finset.card_le_card cut.epsilon)
    (Finset.card_le_card cut.tailed)) (Finset.card_le_card cut.survivors)).trans n,
    fun t h => bounded.1 _ (cut.tailed h),fun r h => bounded.2 _ (cut.survivors h)⟩

theorem monotone (g : Dag) (i : Nat) (tail : Reg) (s : State) :
    Inside s (execute capturedWalk thenReg g i tail s) := by
  let top := payload ((s.tailed.toList.map Prod.snd) ++ s.seen.toList)
  have small : Width s (top + (words tail + 2 * weight g i)) := by
    constructor
    · intro t h
      have le : words t.2 ≤ top := Deep.member_words
        (List.mem_append_left _ (List.mem_map.mpr ⟨t,Finset.mem_toList.mpr h,rfl⟩))
      exact le.trans (Nat.le_add_right ..)
    · intro r h
      have le : words r ≤ top := Deep.member_words
        (List.mem_append_right _ (Finset.mem_toList.mpr h))
      exact le.trans (Nat.le_add_right ..)
  exact (visitor g i tail (Nat.le_add_left ..) small).toInside



open ResidentScratch (Layout Budget derivative antimirov list_budget grouped duplicate
  size copied Running liveWords formFrame state_reachable)
open MatchRelD2MirDerivative (callKeys)
open MatchRelD3MemoWalk (TermKey FormMemo)
open RustAntimirovSearch (NormalForm)
open Residual (Tables Certificate Journal)
open MatchRelD3MirRawConstruct (inspectedModel)
open RustPublicParsedMatch (sourceWord)
open MatchRelD3MirAntimirov (Config)
open MatchSource (Samples)

/-- Recursive calls and structural visitors (nullable, hash, comparison,
clone and drop) can nest. The packed concat suffix is included even when
it is not literally a subterm. Each level is one logical call frame. -/
inductive Descent : Reg → Reg → Prop
  | raw {r k} (h : k ∈ callKeys r) : Descent r k
  | star (r) : Descent (.star r) r
  | concat {xs k} (h : k ∈ xs) : Descent (.concat xs) k
  | alt {xs k} (h : k ∈ xs) : Descent (.alt xs) k

theorem descent {r k : Reg} (edge : Descent r k) : words k < words r := by
  cases edge with
  | raw h => exact (ResidentScratch.child_width _).2 _ h
  | star => rw [ResidentScratch.star_words]; omega
  | concat h => rw [(Deep.branch_words _).1]; have := Deep.member_words h; omega
  | alt h => rw [(Deep.branch_words _).2]; have := Deep.member_words h; omega

inductive Path : Reg → Nat → Prop
  | top (r) : Path r 1
  | down {r k n} (edge : Descent r k) (next : Path k n) : Path r (1+n)

theorem path_bound {r : Reg} {d : Nat} (p : Path r d) : d ≤ words r := by
  induction p with
  | top => exact ResidentScratch.positive _
  | down edge _ ih => have := descent edge; omega

/-- Covers every nested call to an operand of an Op at i, including
a child referenced by multiple parents. Every such pointer has type Fin i. -/
inductive Chain : Nat → Nat → Prop
  | top (i) : Chain i 1
  | down {i d} (j : Fin i) (next : Chain j.val d) : Chain i (1+d)

theorem chain_bound {i d : Nat} (p : Chain i d) : d ≤ i+1 := by
  induction p with
  | top => omega
  | down j _ ih => have := j.isLt; omega

theorem compiled_depth {p : Plan} {d : Nat} (run : Chain (compile p emptyCursor).root d) :
    d ≤ planWords p :=
  (chain_bound run).trans ((compile p emptyCursor).root.isLt.trans_le
    (ResidentScratch.built_size p) |> fun h => h)

noncomputable def owned (s : State) := payload ((s.tailed.toList.map Prod.snd) ++ s.seen.toList)

theorem owned_bound {p : Plan} {w : Nat} (cut : Inside s (visitPlan p))
    (small : planWords p ≤ w) : owned s ≤ 2*w * keyLimit w := by
  obtain ⟨n,keys⟩ := intermediate p cut
  apply list_budget
  · intro k h
    have large : keyLimit (planWords p) ≤ keyLimit w := by unfold keyLimit; omega
    rcases List.mem_append.mp h with a | b
    · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp a
      exact (keys.1 _ (Finset.mem_toList.mp mem)).trans large
    · exact (keys.2 _ (Finset.mem_toList.mp b)).trans large
  · simp only [List.length_append,List.length_map,Finset.length_toList]
    unfold count at n
    omega

/-- All stride and frame parameters are byte amounts. The ordered result
and a second sorting array may each hold the entire survivor set. -/
structure Rates where
  layout : Layout
  address : Nat
  pair : Nat
  survivor : Nat
  element : Nat
  frame : Nat

structure Move (policy : Policy) (rows : Nat) where
  old : Request policy rows
  new : Request policy rows

def Move.bytes {policy : Policy} {rows : Nat} (x : Move policy rows) (stride : Nat) :=
  x.old.bytes stride + x.new.bytes stride

structure VisitorBuffers (l : Rates) (w : Nat) where
  epsilon : Move l.layout.table (2*w)
  tailed : Move l.layout.table (2*w)
  seen : Move l.layout.table (2*w)
  sorted : Move l.layout.vec (2*w)
  temporary : Move l.layout.vec (2*w)

def VisitorBuffers.bytes {l : Rates} {w : Nat} (v : VisitorBuffers l w) :=
  v.epsilon.bytes l.address + v.tailed.bytes l.pair + v.seen.bytes l.survivor +
    v.sorted.bytes l.element + v.temporary.bytes l.element

def slots (l : Rates) (w : Nat) :=
  let table := l.layout.table
  let vec := l.layout.vec
  2 * table.one l.address (2*w) + 2 * table.one l.pair (2*w) +
    2 * table.one l.survivor (2*w) + 2 * vec.one l.element (2*w) + 2 * vec.one l.element (2*w)

theorem slots_bound {l : Rates} {w : Nat} (v : VisitorBuffers l w) : v.bytes ≤ slots l w :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (relocation_bytes _ v.epsilon.old v.epsilon.new)
    (relocation_bytes _ v.tailed.old v.tailed.new))
    (relocation_bytes _ v.seen.old v.seen.new))
    (relocation_bytes _ v.sorted.old v.sorted.new))
    (relocation_bytes _ v.temporary.old v.temporary.new)


/-- A live path in the captured visitor. Hits stop at the caller.
The last frame may be comparing or copying its concrete tail. -/
inductive Step (g : Dag) (i : Nat) (tail : Reg) : Fin i → Reg → Prop
  | left {l r} (eq : g i = .union l r) : Step g i tail l tail
  | right {l r} (eq : g i = .union l r) : Step g i tail r tail
  | group {js j} (eq : g i = .many js) (h : j ∈ js) : Step g i tail j tail
  | pending {j p ok} (eq : g i = .thenAll j p ok) :
      Step g i tail j (if tail = .eps then p else thenReg p tail)

theorem smaller {g : Dag} {i : Nat} {q r : Reg} {j : Fin i} (step : Step g i q j r) :
    words r + 2 * weight g j ≤ words q + 2 * weight g i := by
  conv_rhs => rhs; rhs; rw [weight]
  cases step with
  | left eq | right eq => rw [eq]; dsimp; omega
  | @group js j eq h =>
    rw [eq]
    dsimp
    have le : weight g j ≤ (List.map (fun k => weight g k.val) js).sum :=
      List.single_le_sum (fun x _ => Nat.zero_le x) _
        (List.mem_map.mpr ⟨j,h,rfl⟩)
    omega
  | @pending j p ok eq =>
    rw [eq]
    dsimp
    have := combine p q
    split <;> omega

inductive Holding (g : Dag) : Nat → Reg → Nat → Nat → Prop
  | current {i q d} (p : Path q d) : Holding g i q (1+d) (words q)
  | suspended {i q j r d f} (toChild : Step g i q j r) (child : Holding g j.val r d f) :
      Holding g i q (1+d) (words q + f)

theorem holding {g : Dag} {i d f : Nat} {q : Reg}
    (held : Holding g i q d f) (bound : words q + 2 * weight g i ≤ m) :
    d ≤ (i+1) + m ∧ f ≤ (i+1)*m := by
  induction held with
  | current path =>
    have := path_bound path
    rw [Nat.succ_mul]
    omega
  | @suspended i q j r d f edge _ ih =>
    obtain ⟨depth,amount⟩ := ih ((smaller edge).trans bound)
    have ev := j.isLt
    have paid := amount.trans (Nat.mul_le_mul_right m ev)
    rw [Nat.succ_mul]
    omega

def Walk (p : Plan) (d f : Nat) : Prop :=
  let b := compile p emptyCursor
  Holding b.after.graph b.root .eps d f

theorem walk_bound {p : Plan} {w d f : Nat} (walk : Walk p d f) (fit : planWords p ≤ w) :
    d ≤ w + keyLimit w ∧ f ≤ w * keyLimit w := by
  let b := compile p emptyCursor
  have hh : weight b.after.graph b.root = planWords p := compile_weight p _
  have hi : b.root.val+1 ≤ w := Nat.le_trans b.root.isLt ((ResidentScratch.built_size _).trans fit)
  have valid : words .eps + 2 * weight b.after.graph b.root ≤ keyLimit w := by
    rw [hh]; unfold keyLimit; omega
  obtain ⟨d,f⟩ := holding walk valid
  exact ⟨d.trans (Nat.add_le_add_right hi _),f.trans (Nat.mul_le_mul_right _ hi)⟩

def visitors (l : Rates) (w : Nat) :=
  slots l w + l.layout.rate * (6 * (2*w * keyLimit w) + w * keyLimit w) +
    l.frame * (w + keyLimit w)

/-- Price both generations of table storage, sorted output and sorting
scratch. Allow deep copies for all six generations and held caller tails. -/
theorem visitor_bytes {p : Plan} {w d f : Nat} (l : Rates)
    (fit : planWords p ≤ w) (cut : Inside s (visitPlan p)) (walk : Walk p d f)
    (v : VisitorBuffers l w) :
    v.bytes + l.layout.rate * (6 * owned s + f) + l.frame * d ≤ visitors l w := by
  obtain ⟨depth,tails⟩ := walk_bound walk fit
  exact Nat.add_le_add (Nat.add_le_add (slots_bound v)
    (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (owned_bound cut fit)) tails))) (Nat.mul_le_mul_left _ depth)

def plans (b : Budget) := 2 + 5 * b.key * b.key

variable {cfg : Config} {input : String} {samples : Samples} {limit : Nat}

theorem grouped_bound {hash : TermKey → UInt64} {f g : NormalForm} {c : Scalar}
    {result : Residual.Result NormalForm FormMemo} {t : Tables NormalForm TermKey Plan}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f input cfg samples limit result)
    (tail : Journal Residual.form Residual.edge hash cfg.cap t (Residual.tables result.live result.memo))
    (present : g ∈ t.states) :
    planWords (grouped hash c g t.memo) ≤ plans (antimirov f input cfg.cap) := by
  let n := keyMaximum inspectedModel size f (sourceWord input)
  have small : payload g.val ≤ n :=
    ideal_key_bound inspectedModel size _ _ (state_reachable cert tail present)
  have bound := (ResidentScratch.squares_le g.val n
    (fun _ h => (Deep.member_words h).trans small)).trans (Nat.mul_le_mul_left _ small)
  exact (ResidentScratch.form_shaped hash g c t.memo
    (ResidentScratch.partial_shape_before cert tail)).1.trans (Nat.add_le_add_left bound 2)



def partialBytes (l : Rates) (b : Budget) :=
  b.bytes .antimirov l.layout + l.frame * b.key + visitors l (plans b)

def derivativeBytes (l : Rates) (b : Budget) :=
  b.bytes .brzozowski l.layout + l.frame * b.key

open MatchRelD2Steps (Memo MemoKey)
open ResidentScratch (Fits Active)

theorem derivative_live {hash : MemoKey → UInt64} {r k : Reg} {result : Residual.Result Reg Memo}
    {t : Tables Reg MemoKey Reg} {n d : Nat}
    (cert : Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      r input cfg samples limit result)
    (fit : Fits .brzozowski Residual.reg Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
      words Deep.owned (derivative r input cfg.cap))
    (tail : Journal Residual.reg Residual.edge hash cfg.cap t (Residual.tables result.live result.memo))
    (present : k ∈ t.states) (run : Active k n) (path : Path k d)
    (l : Rates) (buffers : (derivative r input cfg.cap).rows.Buffers l.layout.vec l.layout.table) :
    buffers.bytes .brzozowski + l.layout.rate *
      (duplicate l.layout.copyMove (liveWords l.layout.copyIDs words Deep.owned t) + n) +
      l.frame * d ≤ derivativeBytes l (derivative r input cfg.cap) :=
  Nat.add_le_add (ResidentScratch.derivative_live cert fit tail present run l.layout buffers)
    (Nat.mul_le_mul_left _ ((path_bound path).trans
      (ideal_key_bound RustResidualMatch.brzozowski words _ _ (state_reachable cert tail present))))

def OnForm (g : NormalForm) (d : Nat) := d = 0 ∨ ∃ r ∈ g.val, Path r d

theorem partial_live {hash : TermKey → UInt64} {f g : NormalForm} {c : Scalar} {n a d z : Nat}
    {result : Residual.Result NormalForm FormMemo} {t : Tables NormalForm TermKey Plan}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f input cfg samples limit result)
    (fit : Fits .antimirov Residual.form Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
      size copied (antimirov f input cfg.cap))
    (tail : Journal Residual.form Residual.edge hash cfg.cap t (Residual.tables result.live result.memo))
    (present : g ∈ t.states)
    (member : c ∈ (sourceWord input).take result.live.generated) (run : Running g n)
    (path : OnForm g a) (cut : Inside s (visitPlan (grouped hash c g t.memo)))
    (walk : Walk (grouped hash c g t.memo) d z)
    (l : Rates) (buffers : (antimirov f input cfg.cap).rows.Buffers l.layout.vec l.layout.table)
    (v : VisitorBuffers l (plans (antimirov f input cfg.cap))) :
    buffers.bytes .antimirov + l.layout.rate *
      (duplicate l.layout.copyMove (liveWords l.layout.copyIDs size copied t) + formFrame hash c g t.memo n) +
      l.frame * a + (v.bytes + l.layout.rate * (6 * owned s + z) + l.frame * d) ≤
      partialBytes l (antimirov f input cfg.cap) := by
  have depth : a ≤ (antimirov f input cfg.cap).key := by
    rcases path with rfl | ⟨key,h,path⟩
    · exact Nat.zero_le _
    · exact (path_bound path).trans ((Deep.member_words h).trans
        (ideal_key_bound inspectedModel size _ _ (state_reachable cert tail present)))
  exact Nat.add_le_add (Nat.add_le_add
    (ResidentScratch.partial_live cert fit tail present member run l.layout buffers)
    (Nat.mul_le_mul_left _ depth))
    (visitor_bytes l (grouped_bound cert tail present) cut walk v)

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Domain (Receipt)
open MatchRelG3MeterWidths (DurationReading)
open MatchOrient (mode worker orient send)
open RegexConfig (Selection)
open RustParserRecursive (Parsed)
open MatchRelD1MirInit (antimirovInitial)
open MatchRelD1MirCallKeyBudget (derivativeRouteCharge partialRouteCharge)

def selected (l : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (tree : Parsed) :=
  let dir := mode sel.orientation
  let source := send dir subject
  let expr := orient dir tree.expr
  let cap := (Anti.config (native.request pattern subject)).cap
  match worker sel.backend with
  | .nfa => workerBytes native subject (planFor tree).states
  | .derivative => derivativeBytes l (derivative (Reg.fromExpr expr) source cap)
  | .antimirov => partialBytes l (antimirov
      (antimirovInitial (Reg.fromExpr expr) (Reg.fromExpr_normal expr)) source cap)



/-! The forward schema proof has private field lemmas. The same bounds
are established locally for the fields shared across all selections.
Price backend-specific headers and semantics from the selected formatter. -/
namespace SelectionBudget

open MatchJSON
open MatchRelA4OutputCapacity (bytes bytes_append decimal_width quoted_capacity utf_bytes)
open MatchRelA4TextCapacity (bytes_cons)
open MatchRelA4NumericWidths (MachineReport)
open MatchRelA4JsonCapacity (selected_json_capacity)
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

private theorem digits_word (n : Nat) (width : n < 2^64) : bytes (dec n) ≤ 39 :=
  (decimal_width n (width.trans (by decide))).2

private theorem decision_json_budget (subject : String) (d : Decision) (code : MatchReport.Code)
    (decisionEq : MatchReport.asDecision subject code = some d) (width : subject.length < 2^64) :
    bytes (decision.emit d) ≤ 6 * subject.utf8ByteSize + 256 := by
  have witnessDigits := digits_word subject.length width
  have quoteBytes := quoted_capacity subject
  cases code <;> simp [MatchReport.asDecision] at decisionEq
  · rw [← decisionEq]
    have reference : bytes (yesForm.emit "") ≤ 200 := by
      simp only [yesForm, wrap, yesSuffix, String.length_empty, dec, Nat.toDigits_zero]
      cbv
    simp only [decision, yesForm, wrap, field, stringField, yesSuffix, bytes_append] at reference ⊢
    omega
  · rw [← decisionEq]
    have reference : bytes (noForm.emit "") ≤ 200 := by cbv
    simp only [decision, noForm, wrap, field, stringField, bytes_append] at reference ⊢
    omega
  · rw [← decisionEq]
    have fixed : bytes (unknownForm.emit true) ≤ 256 := by cbv
    exact fixed.trans (by omega)
  · rw [← decisionEq]
    have fixed : bytes (unknownForm.emit false) ≤ 256 := by cbv
    exact fixed.trans (by omega)

private theorem assumptions_json_budget (s : Settings)
    (cap : s.cap < 2^64) (timeout : s.timeout < 2^64) (repetitions : s.repeatBound < 2^64) :
    bytes (assumptions.emit s) ≤ 640 := by
  have reference (a d : Bool) : bytes (assumptions.emit ⟨a,0,0,0,d⟩) ≤ 512 := by
    cases a <;> cases d
    all_goals
      simp only [assumptions, via, pair, stateCap, deadline, repeats, quantity, wrap, numeric, dec,
        Nat.toDigits_zero]
      cbv
  have capDigits := digits_word _ cap
  have timeoutDigits := digits_word _ timeout
  have repDigits := digits_word _ repetitions
  have fixed := reference s.ascii s.dotNewline
  simp only [assumptions, via, pair, stateCap, deadline, repeats, quantity, wrap, numeric,
    bytes_append] at fixed ⊢
  omega

private theorem counts_json_budget (c : Counters)
    (left : c.left < 2^64) (visited : c.visited < 2^64) (generated : c.generated < 2^64) :
    bytes (counts.emit c) ≤ 512 := by
  have fixed : bytes (counts.emit ⟨0,0,0⟩) ≤ 256 := by
    simp only [counts, via, pair, leftCount, visits, moves, wrap, commaNat, numeric, dec,
      Nat.toDigits_zero]
    cbv
  have leftDigits := digits_word _ left
  have visitedDigits := digits_word _ visited
  have generatedDigits := digits_word _ generated
  simp only [counts, via, pair, leftCount, visits, moves, wrap, commaNat, numeric, bytes_append] at fixed ⊢
  omega

private theorem copied_json_budget (s : Settings) (cap : s.cap < 2^64) (timeout : s.timeout < 2^64) :
    bytes (copied.emit (limits s)) ≤ 384 := by
  have reference (a : Bool) : bytes (copied.emit (0,0,a)) ≤ 256 := by
    cases a
    all_goals
      simp only [MatchJSON.copied, pair, maxStates, timeoutMs, wrap, commaNat, numeric, dec, Nat.toDigits_zero]
      cbv
  have fixed := reference s.ascii
  have capDigits := digits_word _ cap
  have timeoutDigits := digits_word _ timeout
  simp only [MatchJSON.copied, limits, pair, maxStates, timeoutMs, wrap, commaNat, numeric, bytes_append] at fixed ⊢
  omega

private theorem time_json_budget (p : Phases) (render : Nat) (fits : sum p render < 2^128) :
    bytes (times.emit p) ≤ 640 := by
  have fixed : bytes (times.emit ⟨0,0,0,0,0⟩) ≤ 384 := by
    simp only [times, via, pair, parsing, building, backTime, extraction, validation, wrap, commaNat,
      numeric, dec, Nat.toDigits_zero]
    cbv
  unfold sum at fits
  have b1 := (decimal_width p.parse (by omega)).2
  have b2 := (decimal_width p.build (by omega)).2
  have b3 := (decimal_width p.backend (by omega)).2
  have b4 := (decimal_width p.extract (by omega)).2
  have b5 := (decimal_width p.validate (by omega)).2
  simp only [times, via, pair, parsing, building, backTime, extraction, validation, wrap, commaNat,
    numeric, bytes_append] at fixed ⊢
  omega


def capacity (b : RegexConfig.Backend) (dir : MatchOrient.Mode) (subject : String) :=
  forwardJsonBytes subject + (MatchCLI.utf (MatchRelF3.selectedHeader b dir).text).size +
    max (MatchCLI.utf (MatchRelF3.selectedSemantics b dir true)).size
      (MatchCLI.utf (MatchRelF3.selectedSemantics b dir false)).size

private theorem json_draft_budget (b : RegexConfig.Backend) (dir : MatchOrient.Mode) (subject : String) (doc : Document) (code : MatchReport.Code)
    (decisionEq : MatchReport.asDecision subject code = some doc.pre.d)
    (width : subject.length < 2^64) (typed : MachineReport (.normal doc))
    (repeatWidth : doc.pre.settings.repeatBound < 2^64) (time : sum doc.pre.phases doc.renderingMs < 2^128) :
    bytes (MatchRelF3.jsonDraft b dir (.normal doc) 0) + 77 ≤ capacity b dir subject := by
  have d := decision_json_budget subject doc.pre.d code decisionEq width
  have a := assumptions_json_budget doc.pre.settings typed.cap typed.timeout repeatWidth
  have c := counts_json_budget doc.pre.counters typed.left typed.visited typed.generated
  have v := copied_json_budget doc.pre.settings typed.cap typed.timeout
  have t := time_json_budget doc.pre.phases doc.renderingMs time
  have elapsed : sum doc.pre.phases 0 < 2^128 := by unfold sum at time ⊢; omega
  have totalDigits := (decimal_width (sum doc.pre.phases 0) elapsed).2
  have zero : bytes (dec 0) ≤ 39 := (decimal_width 0 (by decide)).2
  have sem (dots : Bool) : bytes (MatchRelF3.selectedSemantics b dir dots) ≤
      max (bytes (MatchRelF3.selectedSemantics b dir true))
        (bytes (MatchRelF3.selectedSemantics b dir false)) := by
    cases dots
    · exact le_max_right ..
    · exact le_max_left ..
  have endPart := sem doc.pre.settings.dotNewline
  have marks : bytes (marker rendering) + bytes gap + bytes (marker total) + bytes indent +
      '\n'.utf8Size ≤ 128 := by cbv
  simp only [MatchRelF3.jsonDraft, MatchText.metrics, assembled, cat, MatchRelF3.replyBody,
    MatchRelF3.normalBody, contents, via, sections, parts, pair, MatchRelF3.dotSetting,
    bytes_append, bytes_cons, capacity, utf_bytes, forwardJsonBytes]
  omega

theorem json_publication {I S : Type} {files : ProcessPin.Files}
    {states edges ns : Nat} {t : Public.Time} {svc : Argv.Services} {args : List String}
    {input : Input} {fs : Services I S} {fmt : Format I S} {cfg : NativeConfig}
    {header : ByteArray} {r : Receipt}
    (h : Publish.Published files states edges t ns svc args input fs fmt cfg header r)
    (addressable : capacity input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) input.subject < 2^64)
    (mode : input.options.json = true) (width : input.subject.utf8ByteSize ≤ 2^30) :
    let a := Publish.answer input fs states edges t ns r
    let cap := capacity input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) input.subject
    bytes (MatchRelF3.jsonDraft input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) a 0) ≤ cap ∧
    bytes (MatchRelA4JsonCapacity.intermediate input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) a 0 (MatchText.metrics a).2.2) ≤ cap ∧
    (Publish.bytes input a).size ≤ cap ∧ (header ++ Publish.bytes input a).size ≤ header.size + cap ∧
    (∀ msg, JsonOut.run (JsonOut.limited cap msg) (JsonOut.invocation input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) a 0) =
      some (.ok (Publish.bytes input a))) ∧
    ∃ parts,
      JsonOut.chunks (JsonOut.invocation input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) a 0) = some parts ∧
      (∀ first last, parts = first ++ last → bytes first.flatten ≤ cap) ∧
      ∀ previous chunk rest, parts = previous ++ chunk :: rest →
        jsonAppendPayload previous chunk ≤ 2 * cap := by
  dsimp only
  let j := input.job fs states edges
  let doc := r.analysis.document j r.config (Publish.session t input.options.selection ns)
  let a : MatchCLI.Reply := .normal doc
  have typed : MachineReport a := by
    obtain ⟨left, visited, generated, cap, timeout, detail⟩ :=
      MatchRelG3PublicationWidths.normal_machine_widths
        (MatchRelG3CliEndpoint.platform states edges) (input.job_typed fs states edges)
        (MatchRelG3CliEndpoint.target states edges) (width.trans_lt (by decide)) h.detail.model
    exact ⟨left, visited, generated, cap, timeout, detail⟩
  have symbols := scalar_slots_le_bytes input.subject
  have chars : input.subject.length < 2^64 := by
    rw [scalarSlots, String.length_toList] at symbols
    omega
  have repeatWidth : doc.pre.settings.repeatBound < 2^64 := by
    change (MatchConfig.request j r.config).policy.maxRepeat < 2^64
    rw [h.detail.args]
    exact cfg.repeat_fits.trans_lt (by decide : MatchRelG3CliEndpoint.wordMax < 2^64)
  have draft := json_draft_budget input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) input.subject doc r.analysis.raw.code h.detail.model.2.1.decision
    chars typed repeatWidth h.fits
  have draftFits := (Nat.le_add_right ..).trans draft
  have patched := selected_json_capacity input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) a 0 h.fits _ draft addressable
  have body : (Publish.bytes input a).size ≤ capacity input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) input.subject := by
    simpa only [Publish.bytes, mode, ite_true] using patched.2.1
  obtain ⟨parts, chunked, flattened⟩ := JsonOut.chunks_exact input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) a 0
  have combined : (header ++ Publish.bytes input a).size ≤ header.size + capacity input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) input.subject := by
    rw [ByteArray.size_append]
    exact Nat.add_le_add_left body _
  have running (msg : String) :
      JsonOut.run (JsonOut.limited (capacity input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) input.subject) msg)
        (JsonOut.invocation input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) a 0) = some (.ok (Publish.bytes input a)) := by
    rw [JsonOut.limited_run, ite_eq_left (by rw [utf_bytes]; exact draftFits)]
    rw [JsonOut.render_exact]
    have time : MatchCLI.elapsed (.result a) < 2^128 := h.fits
    rw [ite_eq_left time]
    simp only [Publish.bytes, mode, ite_true]
  have prefixes := MatchRelA4JsonCapacity.fits_all_chunk_prefixes parts
    (capacity input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) input.subject) (by rwa [flattened])
  exact ⟨draftFits,patched.1,body,combined,running,parts,chunked,prefixes,
    fun _ _ _ => json_append_payload prefixes⟩


end SelectionBudget


/-- Source result, including UNKNOWN. The nested-cut theorems above apply
directly to the two witnesses returned by the residual alternatives. -/
def Covered (l : Rates) (files : BuiltinPin.Files) (j : MatchConfig.Job)
    (t : Public.Time) (native : NativeConfig) (sel : Selection) (r : Receipt) (amount : Nat) : Prop :=
  let dir := mode sel.orientation
  let source := send dir j.subject
  let expr := orient dir r.analysis.tree.expr
  let q := native.request j.pattern j.subject
  let c := Anti.config q
  match worker sel.backend with
  | .nfa =>
    let x := Public.invocation j.rs t.worker native (MatchArena.routedGraph r.analysis.graph dir) source
    ∃ report out o, NfaEvidence files.publicFiles.nfa binary (Edges.packed false)
      Public.collisions x 64 report out o ∧ NfaReserve.Bound x Public.collisions report out ∧
      MatchOrient.receive dir out.live.report.raw = r.analysis.raw ∧ NfaReserve.peak x = amount
  | .derivative =>
    let k := Reg.fromExpr expr
    let b := derivative k source c.cap
    ∃ result, Certificate .brzozowski Residual.reg Residual.edge
      (Residual.derivativeRule Builtin.hashes.derivative) k source c t.worker
      (derivativeRouteCharge k source) result ∧
      Fits .brzozowski Residual.reg Residual.edge Builtin.hashes.derivative c.cap
        (Residual.tables result.live result.memo) words Deep.owned b ∧
      MatchOrient.receive dir (Brzo.answer t.worker expr source q) = r.analysis.raw ∧
      derivativeBytes l b = amount
  | .antimirov =>
    let f := antimirovInitial (Reg.fromExpr expr) (Reg.fromExpr_normal expr)
    let b := antimirov f source c.cap
    ∃ result, Certificate .antimirov Residual.form Residual.edge
      (Residual.formRule Builtin.hashes.partials) f source c t.worker
      (partialRouteCharge f source) result ∧
      Fits .antimirov Residual.form Residual.edge Builtin.hashes.partials c.cap
        (Residual.tables result.live result.memo) size copied b ∧
      MatchOrient.receive dir (Anti.raw t.worker expr source q) = r.analysis.raw ∧
      partialBytes l b = amount

theorem covered {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup} {j : MatchConfig.Job}
    {t : Public.Time} {native : NativeConfig} {sel : Selection} {r : Receipt}
    {ext : RegexConfig.Error → String} {tree : Parsed} (l : Rates)
    (pin : BuiltinPin.load files = some p)
    (detail : Builtin.Detail files ext j t native sel r)
    (domain : Public.Domain j.rs t native j.pattern j.subject)
    (prepared : prepare native j.pattern j.subject = .ok tree) :
    Covered l files j t native sel r (selected l native sel j.pattern j.subject tree) := by
  obtain ⟨_,parsed,nodes,edges,width⟩ := prepare_ok.mp prepared
  have sameTree : r.analysis.tree = tree := Except.ok.inj (detail.ideal.1.symm.trans parsed)
  subst tree
  unfold Covered selected
  dsimp only
  cases family : worker sel.backend with
  | nfa =>
    obtain ⟨report,out,o,evidence,bound,answer⟩ :=
      oriented_nfa_reserve pin detail domain (by rw [domain.machine]; exact nodes)
        (by rw [domain.machine]; exact edges) width
    refine ⟨report,out,o,evidence,bound,answer family,?_⟩
    have counts := detail.oriented.memory.counts
    have graph := detail.oriented.build.states
    unfold NfaReserve.peak workerBytes Seen.limit workerKeys
    simp only [Public.invocation,counts.1,graph,Orient.send_bytes,scalarSlots,
      String.length_toList,Orient.length_send]
    rw [domain.machine]
    rfl
  | derivative =>
    obtain ⟨result,cert,fit,answer⟩ := ResidentScratch.routed_derivative_peak detail domain family
    exact ⟨result,cert,fit,answer,rfl⟩
  | antimirov =>
    obtain ⟨result,cert,fit,answer⟩ := ResidentScratch.routed_partial_peak detail domain family
    exact ⟨result,cert,fit,answer,rfl⟩



/-- Separate peak allowances, in bytes. The sum is deliberately conservative.
The two body copies cover a formatter append. The second header/body pair
covers joining the startup header to the wire reply. -/
structure Account where
  parser : Nat
  ast : Nat
  building : Nat
  graphs : Nat
  subject : Nat
  validating : Nat
  working : Nat
  body : Nat
  header : Nat
  deriving DecidableEq, Repr

def Account.total (a : Account) :=
  a.parser + a.ast + a.building + a.graphs + a.subject + a.validating + a.working +
    2 * a.body + 2 * (a.header + a.body)

def Account.accepts (a : Account) (available : Nat) : Bool :=
  decide (a.total ≤ available ∧ a.total < 2^63)

theorem accepts_iff {a : Account} {available : Nat} :
    a.accepts available = true ↔ a.total ≤ available ∧ a.total < 2^63 := by
  rw [Account.accepts,decide_eq_true_eq]

theorem refusal_iff {a : Account} {available : Nat} :
    a.accepts available = false ↔ available < a.total ∨ 2^63 ≤ a.total := by
  simp only [Account.accepts,decide_eq_false_iff_not]
  omega

def body (sel : Selection) (json : Bool) (subject : String) :=
  if json then SelectionBudget.capacity sel.backend (mode sel.orientation) subject
  else textBytes subject

def account (l : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header : Nat) (tree : Parsed) : Account :=
  ⟨parserBytes pattern,retainedPatternBytes pattern,builderBytes tree,
   graphBytes native pattern (mode sel.orientation),reversalBytes subject + 4 * subject.length,
   NfaReserve.scratch (Build.bound native pattern) + subject.utf8ByteSize + 11,
   selected l native sel pattern subject tree,body sel json subject,header⟩

def estimate (l : Rates) (native : NativeConfig) (sel : Selection)
    (pattern subject : String) (json : Bool) (header : Nat) : Except Refusal Account :=
  (prepare native pattern subject).map (account l native sel pattern subject json header)

theorem estimated {l : Rates} {native : NativeConfig} {sel : Selection}
    {pattern subject : String} {json : Bool} {header : Nat} {a : Account} :
    estimate l native sel pattern subject json header = .ok a ↔
    ∃ tree, prepare native pattern subject = .ok tree ∧
      account l native sel pattern subject json header tree = a := by
  unfold estimate
  cases prepare native pattern subject <;> simp [Except.map]

theorem fits_subject (sel : Selection) (subject : String) :
    subject.utf8ByteSize + (send (mode sel.orientation) subject).utf8ByteSize +
      4 * (sourceWord (send (mode sel.orientation) subject)).length ≤
      reversalBytes subject + 4 * subject.length := by
  rw [Orient.send_bytes,MatchOrient.send_length]
  unfold reversalBytes
  omega

variable {I S : Type} {files : ProcessPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {request : Input} {fs : Services I S} {fmt : Format I S} {header : ByteArray}
  {native : NativeConfig} {svc : Argv.Services} {args : List String} {ns : Nat}
  {clock : Public.Time} {tree : Parsed}

theorem wire {states edges : Nat} {r : Receipt}
    (h : Publish.Published files states edges clock ns svc args request fs fmt native header r)
    (width : request.subject.utf8ByteSize ≤ 2^30)
    (small : body request.options.selection request.options.json request.subject < 2^63) :
    let a := Publish.answer request fs states edges clock ns r
    (header ++ Publish.bytes request a).size ≤
      header.size + body request.options.selection request.options.json request.subject := by
  cases format : request.options.json with
  | false => exact (forward_text_publication h format width).2
  | true =>
    rw [format] at small
    exact (SelectionBudget.json_publication h (small.trans (by decide)) format width).2.2.2.1


/-- Simultaneous payload envelope. This deliberately pays for an earlier
parser snapshot and a later wire image even when lifetimes do not overlap.
The source receipt fixes the routed graph, the validator and the reply. -/
structure Phases (l : Rates) (files : ProcessPin.Files) (request : Input)
    (fs : Services I S) (native : NativeConfig) (header : ByteArray) (clock : Public.Time)
    (ns : Nat) (tree : Parsed) (a : Account) (r : Receipt) : Prop where
  storage : ForwardStorage native request tree r.analysis.graph
  parsedPhases : ForwardPhases request native tree r.analysis.graph
  worker : Covered l files.builtin (request.job fs (planFor tree).states (planFor tree).edges)
    clock native request.options.selection r a.working
  live : ∀ parser : ParserPayload, parser.Fits (scalarSlots request.pattern) →
    ∀ validator : NfaReserve.Buffers r.analysis.graph.states.length,
    let dir := mode request.options.selection.orientation
    let reply := Publish.answer request fs (planFor tree).states (planFor tree).edges clock ns r
    parser.bytes + retainedAstBytes tree.expr + builderBytes tree +
      (Build.payload r.analysis.graph.states +
        (if dir = .reversed then Build.payload (MatchArena.routedGraph r.analysis.graph dir).states else 0)) +
      (request.subject.utf8ByteSize + (send dir request.subject).utf8ByteSize +
        4 * (sourceWord (send dir request.subject)).length) +
      (validator.bytes + request.subject.utf8ByteSize + 11) + a.working +
      2 * (Publish.bytes request reply).size +
      2 * (header ++ Publish.bytes request reply).size ≤ a.total

theorem phases {l : Rates} {r : Receipt}
    (pin : ProcessPin.load files = some p)
    (pub : Publish.Published files (planFor tree).states (planFor tree).edges
      clock ns svc args request fs fmt native header r)
    (prepared : prepare native request.pattern request.subject = .ok tree)
    (time : clock.Valid request.subject.length)
    (small : body request.options.selection request.options.json request.subject < 2^63) :
    Phases l files request fs native header clock ns tree
      (account l native request.options.selection request.pattern request.subject
        request.options.json header.size tree) r := by
  have domain := prepare_domain prepared time
  obtain ⟨_,parsed,_,_,width⟩ := prepare_ok.mp prepared
  have sameTree := Except.ok.inj (pub.detail.ideal.1.symm.trans parsed)
  have built := sameTree ▸ pub.detail.oriented.build
  have storage := ForwardStorage.ofBuild parsed built pub.detail.oriented.valid
  refine ⟨storage,forward_phases prepared storage,
    covered l (ProcessPin.builtin_bound pin) pub.detail domain prepared,?_⟩
  intro parser fits validator
  have start := parser_payload fits
  have retained := retained_ast_from_prepare prepared
  have graphs := (shared_graph_bytes pub.detail).2.1
  have sub := fits_subject request.options.selection request.subject
  have encoded := wire pub width small
  have validation : validator.bytes ≤ NfaReserve.scratch (Build.bound native request.pattern) := by
    have n := (Build.input_costs (cfg := native) parsed MatchRelG3CliEndpoint.wordMax).1
    have stateCount := built.states.le.trans n
    have growth := MatchRelC1NfaResource.request_ceiling_mono (minimum := 4) (built.states.le.trans n)
    have bound := NfaReserve.scratch_bound validator
    unfold NfaReserve.scratch at bound ⊢
    omega
  dsimp only at encoded ⊢
  unfold Account.total
  have wireSize := encoded
  rw [ByteArray.size_append] at wireSize
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ encoded)
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (Nat.le_of_add_le_add_left wireSize))
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add start retained) le_rfl)
      graphs) sub) (Nat.add_le_add_right (Nat.add_le_add_right validation _) _)) le_rfl


/-- One input preflight and one process receipt for every Match worker,
orientation and renderer. The preflight never changes a source verdict.
Cap and deadline sufficiency are needed only for the final implication. -/
theorem process {l : Rates} {a : Account} {available : Nat}
    (pin : ProcessPin.load files = some p)
    (ordinary : Argv.Ordinary svc args request)
    (startup : Config.startup request fs fmt = .ok (native,header))
    (plan : estimate l native request.options.selection request.pattern request.subject
      request.options.json header.size = .ok a)
    (fits : a.accepts available = true)
    (time : clock.Valid request.subject.length) (rendered : DurationReading ns) :
    a.total ≤ available ∧ a.total < 2^63 ∧
    ∃ tree r, prepare native request.pattern request.subject = .ok tree ∧
      Publish.Published files (planFor tree).states (planFor tree).edges
        clock ns svc args request fs fmt native header r ∧
      Phases l files request fs native header clock ns tree a r ∧
      (Reserve native clock request.options.selection request.pattern request.subject →
        let ans := Publish.answer request fs (planFor tree).states (planFor tree).edges clock ns r
        (MatchCLI.status ans = .yes ∨ MatchCLI.status ans = .no) ∧
        (MatchCLI.status ans = .yes ↔ Public.Member native request.pattern request.subject) ∧
        (MatchCLI.status ans = .no ↔ ¬ Public.Member native request.pattern request.subject)) := by
  obtain ⟨reserved,width⟩ := accepts_iff.mp fits
  refine ⟨reserved,width,?_⟩
  have small : a.body < 2^63 := by unfold Account.total at width; omega
  obtain ⟨tree,prepared,rfl⟩ := estimated.mp plan
  have domain := prepare_domain prepared time
  have parsed := (prepare_ok.mp prepared).2.1
  have admitted := (Parse.on_success _ _ _ ((Parse.run_ok ..).mpr parsed)).grammar
  obtain ⟨r,pub,_⟩ :=
    match_process_source_qualified (states := (planFor tree).states) (edges := (planFor tree).edges)
      pin ordinary startup domain admitted rendered
  refine ⟨tree,r,prepared,pub,phases pin pub prepared time small,?_⟩
  intro reserve
  have enough := sufficient_detail pub.detail reserve
  exact ⟨pub.decision.1.mpr enough,pub.decision.2.1.trans (and_iff_right enough),
    pub.decision.2.2.1.trans (and_iff_right enough)⟩




/-- Executable storage and decision preflight. The thresholds certify
sufficiency for a decision, independently from the storage check. -/
theorem _root_.RegexRel.SourceMatch.Resource.builtin_live_payload
    {l : Rates} {a : Account} {available : Nat}
    (pin : ProcessPin.load files = some p)
    (ordinary : Argv.Ordinary svc args request)
    (startup : Config.startup request fs fmt = .ok (native,header))
    (plan : estimate l native request.options.selection request.pattern request.subject
      request.options.json header.size = .ok a)
    (fits : a.accepts available = true)
    (time : clock.Valid request.subject.length) (rendered : DurationReading ns) :
    let sel := request.options.selection
    (∀ role : Publish.Role, Publish.rows.count (role,Builtin.key sel native.alphabet) = 1 ∧
      Publish.selections.count (role,sel,native.alphabet) = 1) ∧
    a.total ≤ available ∧ a.total < 2^63 ∧
    ∃ tree r cap deadline, prepare native request.pattern request.subject = .ok tree ∧
      thresholds native clock sel request.pattern request.subject = some (cap,deadline) ∧
      Publish.Published files (planFor tree).states (planFor tree).edges
        clock ns svc args request fs fmt native header r ∧
      Phases l files request fs native header clock ns tree a r ∧
      (cap ≤ native.cap.toNat → deadline ≤ native.deadline.toNat →
        let ans := Publish.answer request fs (planFor tree).states (planFor tree).edges clock ns r
        (MatchCLI.status ans = .yes ∨ MatchCLI.status ans = .no) ∧
        (MatchCLI.status ans = .yes ↔ Public.Member native request.pattern request.subject) ∧
        (MatchCLI.status ans = .no ↔ ¬ Public.Member native request.pattern request.subject)) := by
  obtain ⟨room,signed,tree,r,ready,pub,live,decideRun⟩ :=
    process pin ordinary startup plan fits time rendered
  let profile := decisionProfile request.options.selection tree request.subject
  have chosen : thresholds native clock request.options.selection request.pattern request.subject =
      some (profile.need,MatchRelE3.leastDeadline clock.worker profile.attempts) := by
    unfold thresholds
    rw [(prepare_ok.mp ready).2.1]
    rfl
  exact ⟨fun role => Publish.coverage role _ _,room,signed,tree,r,_,_,ready,chosen,pub,live,
    fun cap deadline => decideRun ((thresholds_fit chosen).mpr ⟨cap,deadline⟩)⟩

end RegexRel.SourceMatch.Resource.RouteStorage

