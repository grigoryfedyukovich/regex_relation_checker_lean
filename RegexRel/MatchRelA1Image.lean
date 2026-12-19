module

public import RegexRel.MatchPartitionCut

@[expose] public section
namespace RegexRel.MatchRelA1Image

/-- Distinguish same-width values by their role in the lookup. -/
inductive Ty where
  | receiver | slice | scalar | endpoint | index | interval
  deriving DecidableEq, Repr

/-- The fixed local layout of the model. Indices have distinct producers. -/
inductive Local : Ty → Type where
  | receiver : Local .receiver
  | slice : Local .slice
  | scalar : Local .scalar
  | value : Local .endpoint
  | insertion : Local .index
  | predecessor : Local .index
  | interval : Local .interval

def Local.code : Local t → Nat
  | .receiver => 0
  | .slice => 1
  | .scalar => 2
  | .value => 3
  | .insertion => 4
  | .predecessor => 5
  | .interval => 6

inductive Comparison where
  | lt | le | gt | ge
  deriving DecidableEq, Repr

def Comparison.test : Comparison → Nat → Nat → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

inductive Field where
  | start | finish
  deriving DecidableEq, Repr

/-- A complete comparison closure in the structured lookup image. -/
structure RawClosure where
  interval : Nat
  capture : Nat
  field : Field
  compare : Comparison
  deriving DecidableEq, Repr

structure Closure where
  interval : Local .interval
  capture : Local .endpoint
  field : Field
  compare : Comparison

/-- Every raw block contains one instruction with explicit successors. -/
inductive RawBlock where
  | project (receiver next : Nat)
  | cast (scalar next : Nat)
  | partition (slice closure next : Nat)
  | guard (index : Nat) (compare : Comparison) (threshold yes no : Nat)
  | subtract (index offset next failed : Nat)
  | index (slice offset next failed : Nat)
  | endpoint (interval value : Nat) (field : Field) (compare : Comparison)
  | ret (result : Bool)
  | unwind
  | trap
  | unsupported
  deriving DecidableEq, Repr

inductive Block where
  | project (fromReceiver : Local .receiver) (next : Nat)
  | cast (fromScalar : Local .scalar) (next : Nat)
  | partition (fromSlice : Local .slice) (closure : Closure) (next : Nat)
  | guard (index : Local .index) (compare : Comparison) (threshold yes no : Nat)
  | subtract (index : Local .index) (offset next failed : Nat)
  | index (fromSlice : Local .slice) (offset : Local .index) (next failed : Nat)
  | endpoint (fromInterval : Local .interval) (fromValue : Local .endpoint)
      (field : Field) (compare : Comparison)
  | ret (result : Bool)
  | unwind
  | trap
  | unsupported

/-- Block identifiers are positions. Every encoded block is processed. -/
structure RawImage where
  entry : Nat
  blocks : List RawBlock
  closures : List RawClosure
  deriving DecidableEq, Repr

structure Image where
  entry : Nat
  blocks : List Block

def nextBlocks : Block → List Nat
  | .project _ k | .cast _ k | .partition _ _ k => [k]
  | .guard _ _ _ y n | .subtract _ _ y n | .index _ _ y n => [y,n]
  | .endpoint .. | .ret _ | .unwind | .trap | .unsupported => []

/-- This model admits the single comparison closure captured by the body. -/
def decodeClosure (c : RawClosure) : Option Closure :=
  if c.interval = Local.code .interval ∧ c.capture = Local.code .value then
    some ⟨.interval, .value, c.field, c.compare⟩
  else none

/-- Reads are checked against the producer's local, including the index
calculated by checked subtraction. Branch destinations remain data. -/
def decodeBlock (c : Closure) : RawBlock → Option Block
  | .project r k =>
    if r = Local.code .receiver then some (.project .receiver k) else none
  | .cast s k =>
    if s = Local.code .scalar then some (.cast .scalar k) else none
  | .partition s f k =>
    if s = Local.code .slice ∧ f = 0 then some (.partition .slice c k) else none
  | .guard i op z y n =>
    if i = Local.code .insertion then some (.guard .insertion op z y n) else none
  | .subtract i d k u =>
    if i = Local.code .insertion then some (.subtract .insertion d k u) else none
  | .index s i k u =>
    if s = Local.code .slice ∧ i = Local.code .predecessor then
      some (.index .slice .predecessor k u)
    else none
  | .endpoint i v f op =>
    if i = Local.code .interval ∧ v = Local.code .value then
      some (.endpoint .interval .value f op)
    else none
  | .ret b => some (.ret b)
  | .unwind => some .unwind
  | .trap => some .trap
  | .unsupported => some .unsupported

def closed (blocks : List Block) : Bool :=
  blocks.all fun b => (nextBlocks b).all fun k => decide (k < blocks.length)

def decode (r : RawImage) : Option Image := do
  let [body] := r.closures | none
  let c ← decodeClosure body
  let blocks ← r.blocks.mapM (decodeBlock c)
  if r.entry < blocks.length ∧ closed blocks then some ⟨r.entry, blocks⟩ else none

theorem decoded_body {r : RawImage} {p : Image} (h : decode r = some p) :
    ∃ body closure blocks,
      r.closures = [body] ∧ decodeClosure body = some closure ∧
      r.blocks.mapM (decodeBlock closure) = some blocks ∧
      r.entry < blocks.length ∧ closed blocks = true ∧ p = ⟨r.entry, blocks⟩ := by
  rcases hc : r.closures with _ | ⟨body, _ | ⟨other, tail⟩⟩
  · simp [decode, hc] at h
  · cases hcl : decodeClosure body with
    | none => simp [decode, hc, hcl] at h
    | some c =>
      cases hb : r.blocks.mapM (decodeBlock c) with
      | none => simp [decode, hc, hcl, hb] at h
      | some blocks =>
        by_cases admitted : r.entry < blocks.length ∧ closed blocks = true
        · have hp : p = ⟨r.entry, blocks⟩ := by
            simpa [decode, hc, hcl, hb, admitted] using h.symm
          exact ⟨body, c, blocks, rfl, hcl, hb, admitted.1, admitted.2, hp⟩
        · simp [decode, hc, hcl, hb, admitted] at h
  · simp [decode, hc] at h

theorem unique_entry {r : RawImage} {p : Image} (h : decode r = some p) :
    ∃! entry : Block, p.blocks[p.entry]? = some entry := by
  obtain ⟨_, _, blocks, _, _, _, range, _, rfl⟩ := decoded_body h
  exact ⟨blocks[r.entry], List.getElem?_eq_getElem range, fun y hy =>
    Option.some.inj (hy.symm.trans (List.getElem?_eq_getElem range))⟩

theorem closed_successor {r : RawImage} {p : Image} (h : decode r = some p)
    {b : Block} (hb : b ∈ p.blocks) {k : Nat} (hk : k ∈ nextBlocks b) :
    ∃! target : Block, p.blocks[k]? = some target := by
  obtain ⟨_, _, _, _, _, _, _, bound, rfl⟩ := decoded_body h
  have range := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp bound b hb) k hk)
  exact ⟨_[k], List.getElem?_eq_getElem range, fun t ht =>
    Option.some.inj (ht.symm.trans (List.getElem?_eq_getElem range))⟩

end RegexRel.MatchRelA1Image
