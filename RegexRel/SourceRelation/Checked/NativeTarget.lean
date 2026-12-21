module

public import Std

/-! A checked x86-64 layout observation and growth calculus. The compiler
and the source of the observation are external. This file distinguishes
the public usable capacity of a Rust set from its internal bucket count.
We assume a deletion-free doubling reserve discipline, not a particular
hash function. No allocator success follows from these inequalities. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.NativeTarget

structure Slot where
  bytes : Nat
  alignment : Nat
  deriving Repr, DecidableEq

def Slot.Valid (s : Slot) : Prop :=
  0 < s.alignment ∧ 0 < s.bytes ∧ s.bytes % s.alignment = 0

instance (s : Slot) : Decidable s.Valid := by unfold Slot.Valid; infer_instance

/-- The actual offsets may differ from the declaration order. Check both
extents and their mutual disjointness, including alignment of both members. -/
def Split (outer x y : Slot) (i j : Nat) : Prop :=
  outer.Valid ∧ x.Valid ∧ y.Valid ∧
  outer.alignment % x.alignment = 0 ∧ outer.alignment % y.alignment = 0 ∧
  i % x.alignment = 0 ∧ j % y.alignment = 0 ∧
  i+x.bytes ≤ outer.bytes ∧ j+y.bytes ≤ outer.bytes ∧
  (i+x.bytes ≤ j ∨ j+y.bytes ≤ i)

instance (a x y : Slot) (i j : Nat) : Decidable (Split a x y i j) := by
  unfold Split; infer_instance

theorem Split.disjoint {a x y : Slot} {i j u v : Nat} (h : Split a x y i j)
    (left : u < x.bytes) (right : v < y.bytes) :
    i+u < a.bytes ∧ j+v < a.bytes ∧ i+u ≠ j+v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := h
  omega

theorem Slot.array {s : Slot} (h : s.Valid) {k n : Nat} (valid : k < n) :
    k * s.bytes % s.alignment = 0 ∧ k*s.bytes+s.bytes ≤ n*s.bytes := by
  constructor
  · rw [Nat.mul_mod,h.2.2,Nat.mul_zero,Nat.zero_mod]
  · rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ valid

def word : Slot := ⟨8,8⟩
def vector : Slot := ⟨24,8⟩
def pair : Slot := ⟨48,8⟩
def parent : Slot := ⟨16,8⟩
def node (binary : Bool) : Slot := if binary then ⟨64,8⟩ else ⟨40,8⟩
def key (binary : Bool) : Slot := if binary then pair else vector
def transition : Slot := ⟨32,8⟩

def schema : List (String × Slot) :=
  [("usize",word),("bool",⟨1,1⟩),("char",⟨4,4⟩),("label-ref",word),("interval",⟨8,4⟩),
   ("state",pair),("transition",transition),("node-1",node false),("node-2",node true),
   ("key-1",key false),("key-2",key true),("bucket-1",key false),("bucket-2",key true),
   ("parent",parent),("subset",vector),("string",vector),("expr",pair),
   ("nfa",⟨40,8⟩),("config",⟨32,8⟩),("report",⟨832,16⟩)]

def positions := [0,24,0,48,0,24,0,24,0,24]

def row (name : String) (values : List Nat) :=
  String.intercalate "\t" (name :: values.map toString)

def header : List String :=
  schema.map (fun (name,slot) => row name [slot.bytes,slot.alignment]) ++ [row "offsets" positions]

theorem node_fields (binary : Bool) :
    Split (node binary) (key binary) parent 0 (key binary).bytes ∧
    (node binary).bytes = (key binary).bytes + parent.bytes ∧
    (node binary).bytes ≤ 64 := by cases binary <;> decide +kernel

theorem graph_fields :
    Split pair vector vector 0 24 ∧ Split transition vector word 0 24 ∧
    pair.bytes = 2 * vector.bytes ∧ transition.bytes = vector.bytes + word.bytes := by
  decide +kernel

theorem key_fields : Split (key true) (key false) (key false) 0 24 := by decide +kernel

def capacity (water : Nat) := 8 + 2*water
def bucketLimit (water : Nat) := 16 + 4*water

def grow (old request floor : Nat) :=
  if request ≤ old then old else max floor (max (old*2) request)

theorem grow_bounds {old request floor water : Nat} (prior : old ≤ capacity water)
    (enough : request ≤ water) (initial : floor ≤ 8) :
    old ≤ grow old request floor ∧ request ≤ grow old request floor ∧
    grow old request floor ≤ capacity water := by
  unfold grow capacity at *
  split <;> omega

/-- A high water mark bounds requests, including bulk reservations.
Relocations can keep the prior allocation alive until the copy finishes. -/
inductive History (water : Nat) : Nat → Prop
  | exact (n : Nat) (valid : n ≤ water) : History water n
  | reserve {n : Nat} (prior : History water n) (request floor : Nat)
      (inside : request ≤ water) (base : floor ≤ 8) :
      History water (grow n request floor)
  | shrink {n : Nat} (prior : History water n) (m : Nat) (le : m ≤ n) : History water m

theorem History.fits {water n : Nat} (h : History water n) : n ≤ capacity water := by
  induction h with
  | exact _ _ => unfold capacity; omega
  | reserve _ _ _ inside base ih => exact (grow_bounds ih inside base).2.2
  | shrink _ _ le ih => exact Nat.le_trans le ih

theorem History.lift {water n bigger : Nat} (h : History water n) (lt : water ≤ bigger) :
    History bigger n := by
  induction h with
  | exact _ le => exact .exact _ (Nat.le_trans le lt)
  | reserve _ _ _ le b ih => exact .reserve ih _ _ (Nat.le_trans le lt) b
  | shrink _ _ le ih => exact .shrink ih _ le

theorem first_byte : grow 0 1 8 = 8 ∧ 4 + 2 * 1 < grow 0 1 8 := by decide +kernel

/-- The first group has three usable slots. Subsequent power-of-two
groups retain one eighth as slack, with at least one spare bucket. -/
def usable (k : Nat) := k - max 1 (k / 8)

def insert (k : Nat) := if k = 0 then 4 else 2*k

inductive Buckets (water : Nat) : Nat → Prop
  | empty : Buckets water 0
  | full {k : Nat} (prev : Buckets water k) (pressure : usable k < water) :
      Buckets water (insert k)

theorem Buckets.shape {w k : Nat} (h : Buckets w k) : k = 0 ∨ 4 ≤ k := by
  induction h with
  | empty => exact .inl rfl
  | full _ _ ih => unfold insert; split <;> omega

theorem Buckets.fits {w k : Nat} (h : Buckets w k) : k ≤ bucketLimit w := by
  cases h with
  | empty => exact Nat.zero_le _
  | full prev pressure =>
    have either := prev.shape
    unfold usable at pressure
    unfold insert bucketLimit
    split <;> omega

theorem Buckets.lift {w k m : Nat} (h : Buckets w k) (le : w ≤ m) : Buckets m k := by
  induction h with
  | empty => exact .empty
  | full _ pressure ih => exact .full ih (Nat.lt_of_lt_of_le pressure le)

/-- Key slots, a control byte per bucket, 16 trailing control bytes, and
at most 15 padding bytes. An empty table has no dynamic allocation. -/
def tableBytes (binary : Bool) (k padding : Nat) :=
  if k = 0 then 0 else (key binary).bytes*k + padding + k + 16

theorem table_bound (binary : Bool) {water k padding : Nat} (h : Buckets water k)
    (pad : padding ≤ 15) : tableBytes binary k padding ≤ 64*k := by
  have either := h.shape
  cases binary <;> simp only [tableBytes,key,pair,vector,Bool.false_eq_true,↓reduceIte] <;>
    split <;> omega

theorem table_slack (binary : Bool) {water k pad : Nat} (h : Buckets water k) (limit : pad ≤ 15) :
    tableBytes binary k pad ≤ 64 * bucketLimit water :=
  Nat.le_trans (table_bound binary h limit) (Nat.mul_le_mul_left _ h.fits)

structure Sample where
  watermark : Nat
  marks : Nat
  nodes : Nat
  queue : Nat
  buckets : Nat
  text : Nat
  deriving DecidableEq, Repr

def zero : Sample := ⟨0,0,0,0,0,0⟩

def Sample.step (s : Sample) : Sample :=
  let n := s.watermark+1
  ⟨n,grow s.marks n 8,grow s.nodes n 4,grow s.queue n 4,
    if usable s.buckets < n then insert s.buckets else s.buckets,grow s.text n 8⟩

def Sample.observed (s : Sample) :=
  [s.marks,s.nodes,s.queue,usable s.buckets,s.text]

def Sample.Valid (s : Sample) : Prop :=
  History s.watermark s.marks ∧ History s.watermark s.nodes ∧ History s.watermark s.queue ∧
    Buckets s.watermark s.buckets ∧ History s.watermark s.text

theorem initial : zero.Valid :=
  ⟨.exact _ (Nat.le_refl _),.exact _ (Nat.le_refl _),.exact _ (Nat.le_refl _),.empty,.exact _ (Nat.le_refl _)⟩

theorem Sample.next {s : Sample} (h : s.Valid) : s.step.Valid := by
  obtain ⟨m,n,f,k,t⟩ := h
  have le := Nat.le_succ s.watermark
  refine ⟨.reserve (m.lift le) _ _ (Nat.le_refl _) (by decide),.reserve (n.lift le) _ _ (Nat.le_refl _) (by decide),
    .reserve (f.lift le) _ _ (Nat.le_refl _) (by decide),?_,.reserve (t.lift le) _ _ (Nat.le_refl _) (by decide)⟩
  simp only [step]
  split
  · exact .full (k.lift le) (by assumption)
  · exact k.lift le

def after : Nat → Sample
  | 0 => zero
  | n+1 => (after n).step

theorem all_steps (n : Nat) : (after n).watermark = n ∧ (after n).Valid := by
  induction n with
  | zero => exact ⟨rfl,initial⟩
  | succ n ih => exact ⟨congrArg Nat.succ ih.1,Sample.next ih.2⟩

theorem actual_bounds (n : Nat) :
    let s := after n
    s.marks ≤ capacity n ∧ s.nodes ≤ capacity n ∧ s.queue ≤ capacity n ∧
      s.buckets ≤ bucketLimit n ∧ s.text ≤ capacity n := by
  obtain ⟨e,m,v,q,b,t⟩ := all_steps n
  rw [e] at m v q b t
  exact ⟨m.fits,v.fits,q.fits,b.fits,t.fits⟩

def changes : Nat → Sample → List String
  | 0, _ => []
  | n+1, s =>
    let next := s.step
    let tail := changes n next
    if next.observed == s.observed then tail
    else row "growth" (next.watermark :: next.observed) :: tail

def capture (n : Nat) := String.intercalate "\n" (header ++ changes n zero) ++ "\n"

def admitted (bytes : String) := bytes == capture 4096

theorem admitted_iff (bytes : String) :
    admitted bytes = true ↔ bytes = capture 4096 := by simp [admitted]

theorem rejects {bytes : String} (wrong : bytes ≠ capture 4096) :
    admitted bytes = false := by simp [admitted,wrong]

end RegexRel.SourceRelation.Checked.NativeTarget
