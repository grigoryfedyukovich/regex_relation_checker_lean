module

public import RegexRel.SourceMatch.Trust.Ownership
public import RegexRel.SourceRelation.Checked.Pipeline

/-! Execute the derived key methods on the prepared workers' normal-return
routes. MIR supplies each projected field, scratch register, call operand
and control edge. Vector clone and equality have their value semantics.
Hash records the successive vector inputs to the same state. The abstract
set accepts any deterministic function of these inputs and resolves
equal hashes by running the captured equality body. Allocation, vector
representation and the library's bucket layout remain service boundaries. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.KeyRoute

open SourceMatch.Artifact (rows)
open RustSearchMachine (Query Key Profile ProductQuery)
open RustNfaArena (Nfa)
open RustSearchStorage (Store keyEq visitedLookup nodeAt)
open RustSearchSuccessor (Attempt)

abbrev Vector := List Nat
abbrev Pair := ProductOwnership.Pair
abbrev Feed := List Vector

structure Borrow where
  dest : Nat
  key : Nat
  field : Nat
  deriving DecidableEq, Repr

structure EqCall where
  first : Borrow
  second : Borrow
  dest : Nat
  left : Nat
  right : Nat
  next : Nat
  deriving DecidableEq, Repr

structure Switch where
  src : Nat
  no : Nat
  yes : Nat
  deriving DecidableEq, Repr

structure HashCall where
  borrow : Borrow
  dest : Nat
  src : Nat
  state : Nat
  next : Nat
  deriving DecidableEq, Repr

structure CloneCall where
  borrow : Borrow
  dest : Nat
  src : Nat
  next : Nat
  deriving DecidableEq, Repr

structure Subset where
  eq : EqCall
  hash : HashCall
  clone : CloneCall
  pack : Nat
  deriving DecidableEq, Repr

structure Product where
  eqLeft : EqCall
  branch : Switch
  eqRight : EqCall
  falseDest : Nat
  falseNext : Nat
  hashLeft : HashCall
  hashRight : HashCall
  cloneLeft : CloneCall
  cloneRight : CloneCall
  pack : ProductOwnership.Make
  deriving DecidableEq, Repr

structure Program where
  subset : Subset
  product : Product
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨⟨⟨⟨3,1,0⟩,⟨4,2,0⟩,0,3,4,1⟩,⟨⟨3,1,0⟩,0,3,2,1⟩,⟨⟨3,1,0⟩,2,3,1⟩,2⟩,
    ⟨⟨⟨4,1,0⟩,⟨5,2,0⟩,3,4,5,1⟩,⟨3,3,2⟩,
      ⟨⟨6,1,1⟩,⟨7,2,1⟩,0,6,7,4⟩,0,4,
      ⟨⟨4,1,0⟩,3,4,2,1⟩,⟨⟨5,1,1⟩,0,5,2,2⟩,
      ⟨⟨3,1,0⟩,2,3,1⟩,⟨⟨5,1,1⟩,4,5,2⟩,⟨2,4⟩⟩⟩

/-- Parse a fixed MIR format with decimal operands between its literal pieces. -/
def operands : String → List String → Option (List Nat)
  | line, [] => if line.isEmpty then some [] else none
  | line, piece :: more => do
    guard (line.startsWith piece)
    let after := (line.drop piece.length).toString
    if more.isEmpty then
      if after.isEmpty then some [] else none
    else
      let digits := after.toList.takeWhile Char.isDigit
      let n ← (String.ofList digits).toNat?
      let rest ← operands (String.ofList (after.toList.drop digits.length)) more
      return n :: rest

def readBorrow (line : String) : Option Borrow := do
  let [dest,key,field] ← operands line ["_", " = &((*_", ").", ": std::vec::Vec<usize>);"]
    | none
  return ⟨dest,key,field⟩

def instructions (body : String) (block : Nat) : Option (List String) := do
  let text ← Expansion.blockText (rows body) block
  return ((rows text).filter (!·.isEmpty)).map (fun line => line.trimAscii.copy)

def readEq (body : String) (block : Nat) : Option EqCall := do
  let [a,b,call] ← instructions body block | none
  let [dest,left,right,next] ← operands call
    ["_"," = <Vec<usize> as PartialEq>::eq(move _",", move _",") -> [return: bb",
      ", unwind unreachable];"] | none
  return ⟨← readBorrow a, ← readBorrow b, dest, left, right, next⟩

def readSwitch (body : String) (block : Nat) : Option Switch := do
  let [branch] ← instructions body block | none
  let [src,no,yes] ← operands branch
    ["switchInt(move _",") -> [0: bb",", otherwise: bb","];"] | none
  return ⟨src,no,yes⟩

def readFalse (body : String) (block : Nat) : Option (Nat × Nat) := do
  let [set,gotoLine] ← instructions body block | none
  let [dest] ← operands set ["_"," = const false;"] | none
  let [next] ← operands gotoLine ["goto -> bb",";"] | none
  return (dest,next)

def readHash (body : String) (block : Nat) : Option HashCall := do
  let [project,call] ← instructions body block | none
  let [dest,src,state,next] ← operands call
    ["_"," = <Vec<usize> as Hash>::hash::<__H>(copy _",", copy _",") -> [return: bb",
      ", unwind unreachable];"] | none
  return ⟨← readBorrow project,dest,src,state,next⟩

def readClone (body : String) (block : Nat) : Option CloneCall := do
  let [project,call] ← instructions body block | none
  let [dest,src,next] ← operands call
    ["_"," = <Vec<usize> as Clone>::clone(copy _",") -> [return: bb",
      ", unwind unreachable];"] | none
  return ⟨← readBorrow project,dest,src,next⟩

def readSubset (eq hash clone : String) : Option Subset := do
  guard ((← instructions eq 1) == ["return;"] && (← instructions hash 1) == ["return;"])
  let [pack,"return;"] ← instructions clone 1 | none
  let [src] ← operands pack ["_0 = SubsetKey(move _",");"] | none
  return ⟨← readEq eq 0,← readHash hash 0,← readClone clone 0,src⟩

def readProduct (eq hash clone : String) : Option Product := do
  guard ((← instructions eq 4) == ["return;"] && (← instructions hash 2) == ["return;"])
  let [pack,"return;"] ← instructions clone 2 | none
  let [left,right] ← operands pack ["_0 = analysis::ProductKey { left: move _",
    ", right: move _"," };"] | none
  let (falseDest,falseNext) ← readFalse eq 3
  return ⟨← readEq eq 0,← readSwitch eq 1,← readEq eq 2,falseDest,falseNext,
    ← readHash hash 0,← readHash hash 1,← readClone clone 0,← readClone clone 1,⟨left,right⟩⟩

def candidate (mir : String) : Option Program := do
  let image := rows mir
  let sub ← readSubset (← Inventory.SubsetKeyEq_eq.select image)
    (← Inventory.SubsetKeyHash_hash.select image) (← Inventory.SubsetKeyClone_clone.select image)
  let prod ← readProduct (← Inventory.ProductKeyEq_eq.select image)
    (← Inventory.ProductKeyHash_hash.select image) (← Inventory.ProductKeyClone_clone.select image)
  return ⟨sub,prod⟩

def decode (mir : String) : Option Program := do
  guard (Inventory.check mir)
  let program ← candidate mir
  guard (decide (program = canonical))
  return program

theorem decode_iff {mir : String} {program : Program} :
    decode mir = some program ↔
      Inventory.check mir = true ∧ candidate mir = some program ∧ program = canonical := by
  unfold decode
  cases Inventory.check mir with
  | false => simp [guard]
  | true =>
    cases candidate mir with
    | none => simp [guard]
    | some actual =>
      by_cases eq : actual = canonical
      · subst actual
        simp [guard]
        exact fun h => h.symm
      · simp [guard,eq]
        intro h
        exact fun e => eq (h.trans e)

/-- The projection follows both definitions and the selected operand lines in
the admitted image. -/
theorem pinned_operands {mir : String} {program : Program} (ok : decode mir = some program) :
    readSubset Inventory.SubsetKeyEq_eq.text Inventory.SubsetKeyHash_hash.text
      Inventory.SubsetKeyClone_clone.text = some program.subset ∧
    readProduct Inventory.ProductKeyEq_eq.text Inventory.ProductKeyHash_hash.text
      Inventory.ProductKeyClone_clone.text = some program.product := by
  obtain ⟨pin,read,_⟩ := decode_iff.mp ok
  have body : ∀ b ∈ Inventory.bodies, Inventory.Body.select b (rows mir) = some b.text :=
    fun _ member => (Inventory.checked_body pin member).1
  unfold candidate at read
  dsimp only at read
  rw [body Inventory.SubsetKeyEq_eq (by simp [Inventory.bodies]),
    body Inventory.SubsetKeyHash_hash (by simp [Inventory.bodies]),
    body Inventory.SubsetKeyClone_clone (by simp [Inventory.bodies]),
    body Inventory.ProductKeyEq_eq (by simp [Inventory.bodies]),
    body Inventory.ProductKeyHash_hash (by simp [Inventory.bodies]),
    body Inventory.ProductKeyClone_clone (by simp [Inventory.bodies])] at read
  simp only [Bind.bind,Option.bind_some] at read
  obtain ⟨sub,hSub,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨prod,hProd,read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  exact ⟨hSub,hProd⟩

abbrev Fields := Nat → Option Vector

def arguments (first : Fields) (second : Option Fields) (reg : Nat) : Option Fields :=
  if reg == 1 then some first else if reg == 2 then second else none

def subsetFields (a : Vector) (idx : Nat) : Option Vector :=
  if idx == 0 then some a else none

def Borrow.read (op : Borrow) (args : Nat → Option Fields) : Option Vector := do
  let fields ← args op.key
  fields op.field

def EqCall.run (op : EqCall) (args : Nat → Option Fields) : Option Bool := do
  let a ← op.first.read args
  let b ← op.second.read args
  guard (op.first.dest != op.second.dest)
  let (left,right) ← ProductOwnership.assemble ⟨op.first.dest,op.second.dest⟩ ⟨op.left,op.right⟩ a b
  return decide (left = right)

structure EqResult where
  equal : Bool
  comparisons : Nat
  deriving DecidableEq, BEq, Repr

def Subset.compare (p : Subset) (a b : Vector) : Option EqResult := do
  let equal ← p.eq.run (arguments (subsetFields a) (some (subsetFields b)))
  guard (p.eq.dest == 0 && p.eq.next == 1)
  return ⟨equal,1⟩

def Product.compare (p : Product) (a b : Pair) : Option EqResult := do
  let args := arguments (ProductOwnership.project a) (some (ProductOwnership.project b))
  let equal ← p.eqLeft.run args
  guard (p.eqLeft.dest == p.branch.src && p.eqLeft.next == 1)
  if equal then
    guard (p.branch.yes == 2)
    let result ← p.eqRight.run args
    guard (p.eqRight.dest == 0 && p.eqRight.next == 4)
    return ⟨result,2⟩
  else
    guard (p.branch.no == 3 && p.falseDest == 0 && p.falseNext == 4)
    return ⟨false,1⟩

def HashCall.run (op : HashCall) (fields : Fields) (dest next : Nat) : Option Vector := do
  let value ← op.borrow.read (arguments fields none)
  guard (op.src == op.borrow.dest && op.state == 2 && op.dest == dest && op.next == next)
  return value

def Subset.feed (p : Subset) (a : Vector) : Option Feed := do
  return [← p.hash.run (subsetFields a) 0 1]

def Product.feed (p : Product) (a : Pair) : Option Feed := do
  let first ← p.hashLeft.run (ProductOwnership.project a) 3 1
  let second ← p.hashRight.run (ProductOwnership.project a) 0 2
  return [first,second]

def CloneCall.run (op : CloneCall) (fields : Fields) (next : Nat) : Option Vector := do
  let value ← op.borrow.read (arguments fields none)
  guard (op.src == op.borrow.dest && op.next == next)
  return value

def Subset.cloneKey (p : Subset) (a : Vector) : Option Vector := do
  let value ← p.clone.run (subsetFields a) 1
  guard (p.pack == p.clone.dest)
  return value

def Product.cloneKey (p : Product) (a : Pair) : Option Pair := do
  let first ← p.cloneLeft.run (ProductOwnership.project a) 1
  let second ← p.cloneRight.run (ProductOwnership.project a) 2
  guard (p.cloneLeft.dest != p.cloneRight.dest)
  ProductOwnership.assemble ⟨p.cloneLeft.dest,p.cloneRight.dest⟩ p.pack first second

def compare (p : Program) : (q : Query) → Key q → Key q → Option Bool
  | .single _, a, b => (p.subset.compare a b).map EqResult.equal
  | .product _ _ _, a, b => (p.product.compare a b).map EqResult.equal

def feed (p : Program) : (q : Query) → Key q → Option Feed
  | .single _, a => p.subset.feed a
  | .product _ _ _, a => p.product.feed a

def clone (p : Program) : (q : Query) → Key q → Option (Key q)
  | .single _, a => p.subset.cloneKey a
  | .product _ _ _, a => p.product.cloneKey a

def feedSpec : (q : Query) → Key q → Feed
  | .single _, a => [a]
  | .product _ _ _, a => [a.1,a.2]

theorem compare_exact (q : Query) (a b : Key q) :
    compare canonical q a b = some (keyEq q a b) := by
  cases q with
  | single => rfl
  | product =>
    obtain ⟨a₁,a₂⟩ := a
    obtain ⟨b₁,b₂⟩ := b
    by_cases h : a₁ = b₁ <;>
      simp [compare,Product.compare,canonical,EqCall.run,Borrow.read,arguments,
        ProductOwnership.assemble,ProductOwnership.project,ProductOwnership.Slots.take,
        h,keyEq,Prod.mk.injEq,guard]

/-- The right-hand equality runs exactly on the equal-left branch, even on
a hash collision. Its operands are never evaluated by the false branch. -/
theorem product_comparison_count (a b : Pair) :
    (canonical.product.compare a b).map EqResult.comparisons =
      some (if a.1 = b.1 then 2 else 1) := by
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  by_cases h : a₁ = b₁ <;>
    simp [Product.compare,canonical,EqCall.run,Borrow.read,arguments,
      ProductOwnership.assemble,ProductOwnership.project,ProductOwnership.Slots.take,h,guard]

theorem feed_exact (q : Query) (key : Key q) :
    feed canonical q key = some (feedSpec q key) := by cases q <;> rfl

theorem clone_exact (q : Query) (key : Key q) : clone canonical q key = some key := by
  cases q with
  | single => rfl
  | product => cases key; rfl

theorem methods_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (q : Query) (a b : Key q) :
    compare p q a b = some (keyEq q a b) ∧
      feed p q a = some (feedSpec q a) ∧ clone p q a = some a := by
  rw [(decode_iff.mp ok).2.2]
  exact ⟨compare_exact q a b,feed_exact q a,clone_exact q a⟩

theorem semantic_key_equality {mir : String} {p : Program} (ok : decode mir = some p)
    (q : Query) (a b : Key q) (ha : RustSearchMachine.Valid q a) (hb : RustSearchMachine.Valid q b) :
    compare p q a b = some true ↔ RustSearchMachine.meaning q a = RustSearchMachine.meaning q b := by
  rw [(methods_exact ok q a b).1,Option.some.injEq,RustSearchStorage.complete_key_eq,
    RustSearchMachine.key_eq_iff_state_sets_eq q a b ha hb]

/-- A fold over the feed models the state threaded through the vector calls. -/
def foldFeed (push : σ → Vector → σ) (seed : σ) (inputs : Feed) : σ :=
  inputs.foldl push seed

theorem equal_keys_same_hash_state {mir : String} {p : Program} (ok : decode mir = some p)
    (q : Query) (a b : Key q) (same : compare p q a b = some true)
    (push : σ → Vector → σ) (seed : σ) :
    (feed p q a).map (foldFeed push seed) = (feed p q b).map (foldFeed push seed) := by
  rw [(methods_exact ok q a b).1,Option.some.injEq] at same
  rw [(RustSearchStorage.complete_key_eq q a b).mp same]

/-- Equality decides a matching digest. A differing digest can skip
equality. The list is the logical set contents. -/
def scan (p : Program) (q : Query) {σ : Type} [BEq σ]
    (digest : Feed → σ) (wanted : σ) (key : Key q) : List (Key q) → Option Bool
  | [] => some false
  | entry :: rest => do
    let inputs ← feed p q entry
    if wanted == digest inputs then
      if ← compare p q key entry then return true
    scan p q digest wanted key rest

def lookup (p : Program) (q : Query) {σ : Type} [BEq σ]
    (digest : Feed → σ) (key : Key q) (visited : List (Key q)) : Option Bool := do
  let inputs ← feed p q key
  scan p q digest (digest inputs) key visited

theorem scan_exact (q : Query) {σ : Type} [BEq σ] [LawfulBEq σ]
    (digest : Feed → σ) (key : Key q) (visited : List (Key q)) :
    scan canonical q digest (digest (feedSpec q key)) key visited =
      some (visited.any (keyEq q key)) := by
  induction visited with
  | nil => rfl
  | cons entry rest ih =>
    unfold scan
    rw [feed_exact]
    by_cases equal : key = entry
    · subst entry
      have yes := (RustSearchStorage.complete_key_eq q key key).mpr rfl
      simp [yes,compare_exact]
    · have no : keyEq q key entry = false :=
        Bool.eq_false_iff.mpr (fun h => equal ((RustSearchStorage.complete_key_eq q key entry).mp h))
      simp [compare_exact,no,ih]

theorem lookup_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (q : Query) {σ : Type} [BEq σ] [LawfulBEq σ]
    (digest : Feed → σ) (key : Key q) (before : Store q) :
    lookup p q digest key before.visited = some (visitedLookup before key) := by
  rw [(decode_iff.mp ok).2.2]
  unfold lookup visitedLookup
  rw [feed_exact]
  exact scan_exact q digest key before.visited

/-- The caller acquires and moves a clone before invoking this service. -/
def insertOwned (p : Program) (q : Query) {σ : Type} [BEq σ]
    (digest : Feed → σ) (payload : Key q) (visited : List (Key q)) :
    Option (Bool × List (Key q)) := do
  let seen ← lookup p q digest payload visited
  return if seen then (false,visited) else (true,visited ++ [payload])

theorem insertOwned_exact (q : Query) {σ : Type} [BEq σ] [LawfulBEq σ]
    (digest : Feed → σ) (key : Key q) (visited : List (Key q)) :
    insertOwned canonical q digest key visited =
      some (if visited.any (keyEq q key) then (false,visited) else (true,visited ++ [key])) := by
  unfold insertOwned lookup
  rw [feed_exact]
  change (scan canonical q digest (digest (feedSpec q key)) key visited >>= _) = _
  rw [scan_exact]
  rfl

theorem any_exact (q : Query) (key : Key q) (visited : List (Key q)) :
    visited.any (keyEq q key) = true ↔ key ∈ visited :=
  RustSearchStorage.visited_lookup_exact (⟨[],visited,[]⟩ : Store q) key


open SourceMatch.Trust
open StorageFrames (State)

def subsetCloneFrame (p : Program) (state : State) : Option State := do
  let top ← state.frames.head?
  guard (top.owner == .cloneKey && top.block == 0)
  let .reference ref ← top.read 1 | none
  guard (!ref.writable)
  let .key key ← state.readRef ref | none
  let copied ← p.subset.cloneKey key
  let written ← state.writeTop 0 (.key copied)
  StorageFrames.returnKey written

/-- At bb53, take the actual argument moves from the decoded worker. The
set borrow and the cloned key are consumed before the value service runs. -/
def subsetInsertFrame (p : Program) (worker : StorageFrames.Program) (g : Nfa)
    {σ : Type} [BEq σ] (digest : Feed → σ) (state : State) : Option State := do
  let top ← state.frames.head?
  let block ← worker.lookupBlock top.owner top.block
  let .call dest (.insert targets) args next := block.exit | none
  guard (targets == StorageFrames.hashSetTargets)
  let ready ← block.statements.foldlM StorageFrames.executeStatement state
  let ([.reference ref,.key payload],moved) ← StorageFrames.takeOperands ready args | none
  let .visited visited ← moved.readRef ref | none
  let (fresh,table) ← insertOwned p (.single g) digest payload visited
  let updated ← moved.writeVisited ref table
  StorageFrames.finishCall updated dest next (.boolean fresh)

def subsetInsertion (p : Program) (worker : StorageFrames.Program) (g : Nfa)
    {σ : Type} [BEq σ] (digest : Feed → σ) (key : Vector) (visited : List Vector) : Option State := do
  let started ← Ownership.advance worker (StorageFrames.seed key visited)
  let returned ← subsetCloneFrame p started
  let consumed ← subsetInsertFrame p worker g digest returned
  let branch ← Ownership.advance worker consumed
  StorageFrames.run worker 2 branch

theorem subset_clone_frame_exact (key : Vector) (visited : List Vector) :
    subsetCloneFrame canonical (Ownership.entered key visited) =
      some (Ownership.returned key visited) := by rfl

theorem subset_insert_frame_exact (g : Nfa) {σ : Type} [BEq σ] [LawfulBEq σ]
    (digest : Feed → σ) (key : Vector) (visited : List Vector) :
    subsetInsertFrame canonical StorageFrames.canonicalProgram g digest (Ownership.returned key visited) =
      some (Ownership.consumed key visited (!visited.contains key)) := by
  change (do
    let (fresh,table) ← insertOwned canonical (.single g) digest key visited
    let updated ← _root_.RegexRel.SourceMatch.Trust.StorageFrames.State.writeVisited _ _ table
    StorageFrames.finishCall updated 89 54 (.boolean fresh)) = _
  rw [insertOwned_exact]
  by_cases h : key ∈ visited
  · rw [(any_exact (.single g) key visited).mpr h, List.contains_iff_mem.mpr h]
    rfl
  · have absent : visited.contains key = false := by simpa using h
    have miss : visited.any (keyEq (.single g) key) = false :=
      Bool.eq_false_iff.mpr (fun yes => h ((any_exact (.single g) key visited).mp yes))
    rw [miss,absent]
    rfl

/-- The composed subset route has the same states, including the owner
of the original key and the destructor log. -/
theorem subset_insertion_exact (g : Nfa) {σ : Type} [BEq σ] [LawfulBEq σ]
    (digest : Feed → σ) (key : Vector) (visited : List Vector) :
    subsetInsertion canonical StorageFrames.canonicalProgram g digest key visited =
      StorageFrames.run StorageFrames.canonicalProgram 7 (StorageFrames.seed key visited) := by
  unfold subsetInsertion
  simp only [Ownership.push_clone,Bind.bind,Option.bind_some,subset_clone_frame_exact,
    subset_insert_frame_exact,Ownership.switch_insert,Ownership.run_insertion]
  cases visited.contains key <;> rfl

def productInsert (p : Program) (worker : ProductOwnership.Program)
    (kind : ProductQuery) (left right : Nfa) {σ : Type} [BEq σ] (digest : Feed → σ)
    (key : Pair) (visited : List Pair) : Option ProductOwnership.Pending := do
  let live : ProductOwnership.Caller := ⟨some key,none⟩
  let original ← if worker.call.keyRef == 99 then live.first
    else if worker.call.keyRef == 112 then live.second else none
  let copy ← p.product.cloneKey original
  guard (worker.call.returnTo == 65 && worker.call.setArg == 111)
  let (payload,remaining) ← {live with second := some copy}.take
    ProductOwnership.callerRegs worker.call.keyArg
  let (fresh,table) ← insertOwned p (.product kind left right) digest payload visited
  guard (worker.call.insertNext == 66)
  return ⟨remaining,table,fresh⟩

def productRound (p : Program) (worker : ProductOwnership.Program)
    (edges : SourceBridgeSearch.Program) (kind : ProductQuery) (left right : Nfa)
    {σ : Type} [BEq σ] (digest : Feed → σ) (count cap : Nat) (key : Pair) (visited : List Pair) :
    Option ProductOwnership.Exit := do
  let outcome ← productInsert p worker kind left right digest key visited
  match ← edges.execute outcome.fresh count cap with
  | .duplicate => ProductOwnership.finishDrop worker.duplicate outcome 68 48
  | .refused => ProductOwnership.finishDrop worker.refusal outcome 72 82
  | .append => ProductOwnership.transfer worker outcome

theorem product_insert_exact (kind : ProductQuery) (left right : Nfa)
    {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ) (key : Pair) (visited : List Pair) :
    productInsert canonical ProductOwnership.canonical kind left right digest key visited =
      ProductOwnership.insert ProductOwnership.canonical key visited := by
  cases key
  rw [ProductOwnership.insert_exact]
  change (do
    let (fresh,table) ← insertOwned canonical (.product kind left right) digest _ visited
    return ProductOwnership.Pending.mk _ table fresh) = _
  rw [insertOwned_exact]
  rename_i first second
  by_cases h : (first,second) ∈ visited
  · have hit := (any_exact (.product kind left right) (first,second) visited).mpr h
    simp only [ProductOwnership.pending,hit,List.contains_iff_mem.mpr h]
    rfl
  · have absent : visited.contains (first,second) = false := by simpa using h
    have miss : visited.any (keyEq (.product kind left right) (first,second)) = false :=
      Bool.eq_false_iff.mpr
        (fun yes => h ((any_exact (.product kind left right) (first,second) visited).mp yes))
    simp only [ProductOwnership.pending,miss,absent]
    rfl

theorem product_round_exact (kind : ProductQuery) (left right : Nfa)
    {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ) (edges : SourceBridgeSearch.Program)
    (count cap : Nat) (key : Pair) (visited : List Pair) :
    productRound canonical ProductOwnership.canonical edges kind left right digest count cap key visited =
      ProductOwnership.round ProductOwnership.canonical edges count cap key visited := by
  simp only [productRound,ProductOwnership.round,product_insert_exact]
  cases ProductOwnership.insert ProductOwnership.canonical key visited with
  | none => rfl
  | some pending =>
    simp only [Bind.bind,Option.bind_some]
    cases edges.execute pending.fresh count cap with
    | none => rfl
    | some branch => cases branch <;> rfl

theorem subset_ownership_preserved {mir : String} {p : Program} {worker : StorageFrames.Program}
    (keys : decode mir = some p) (owned : StorageFrames.checkedDecode mir = some worker)
    (g : Nfa) {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ) (key : Vector)
    (visited : List Vector) {state : State}
    (ran : subsetInsertion p worker g digest key visited = some state) :
    Ownership.cleared state ∧
      state.readRef Ownership.fieldRef = if key ∈ visited then none else some (.vector key) := by
  have program := Ownership.checked_program owned
  rw [(decode_iff.mp keys).2.2,program,subset_insertion_exact,← program] at ran
  exact Ownership.registers_cleared owned key visited ran

theorem product_ownership_preserved {mir : String} {p : Program} {worker : ProductOwnership.Program}
    (keys : decode mir = some p) (owned : ProductOwnership.decode mir = some worker)
    (kind : ProductQuery) (left right : Nfa) {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ)
    (count cap : Nat) (key : Pair) (visited : List Pair) {out : ProductOwnership.Exit}
    (ran : productRound p worker SourceBridgeSearch.canonical kind left right digest
      count cap key visited = some out) :
    (∀ reg field, ProductOwnership.borrow out.residual reg field = none) ∧
    (∀ reg, out.residual.take ProductOwnership.callerRegs reg = none) ∧
    (out.resumeAt = 82 ↔ key ∉ visited ∧ cap ≤ count) := by
  have program := (ProductOwnership.decode_iff.mp owned).2.2
  rw [(decode_iff.mp keys).2.2,program,product_round_exact,← program] at ran
  exact ProductOwnership.no_reuse owned ran

/-- Starting at the unary transition, execute increment, stepping, key
services and the existing dispatch to drop or transfer to the next node. -/
def subsetAttempt {g : Nfa} (p : Program) (worker : StorageFrames.Program)
    (edges : Expansion.Program) {σ : Type} [BEq σ] (digest : Feed → σ)
    (profile : Profile (.single g)) (cap : Nat) (before : Ownership.Live g)
    (parent : Nat) (letter : Scalar) : Option (Attempt (.single g)) := do
  let generated ← Ownership.increment worker before.generated
  let current ← nodeAt before.store parent
  let key ← RustSearchMachine.step (.single g) profile current.key letter
  let state ← subsetInsertion p worker g digest key before.store.visited
  Ownership.dispatch edges cap parent letter {before with generated} state

def productAttempt {kind : ProductQuery} {left right : Nfa} (p : Program)
    (worker : ProductOwnership.Program) (edges : Expansion.Program)
    {σ : Type} [BEq σ] (digest : Feed → σ) (profile : Profile (.product kind left right))
    (cap : Nat) (before : ProductOwnership.Live kind left right) (parent : Nat) (letter : Scalar) :
    Option (Attempt (.product kind left right)) := do
  let generated ← Expansion.generatedNext (some MatchRelG3CliEndpoint.wordMax) before.generated
    edges.productEdges.increment
  let current ← nodeAt before.store parent
  let key ← ProductOwnership.step worker profile current.key letter
  let out ← productRound p worker edges.productInsertion kind left right digest
    before.store.nodes.length cap key before.store.visited
  ProductOwnership.resume {before with generated} out parent letter

/-- Substitution through the original control route is unconditional over
its inputs. Width is only needed when relating to the unbounded driver. -/
theorem subset_attempt_substitution {mir : String} {p : Program} {worker : StorageFrames.Program}
    (keys : decode mir = some p) (owned : StorageFrames.checkedDecode mir = some worker)
    {g : Nfa} (edges : Expansion.Program) {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ)
    (profile : Profile (.single g)) (cap : Nat) (before : Ownership.Live g)
    (parent : Nat) (letter : Scalar) :
    subsetAttempt p worker edges digest profile cap before parent letter =
      Ownership.attempt worker edges profile cap before parent letter := by
  rw [(decode_iff.mp keys).2.2,Ownership.checked_program owned]
  simp only [subsetAttempt,Ownership.attempt,subset_insertion_exact]

theorem product_attempt_substitution {mir : String} {p : Program} {worker : ProductOwnership.Program}
    (keys : decode mir = some p) (owned : ProductOwnership.decode mir = some worker)
    {kind : ProductQuery} {left right : Nfa} (edges : Expansion.Program)
    {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ)
    (profile : Profile (.product kind left right)) (cap : Nat)
    (before : ProductOwnership.Live kind left right) (parent : Nat) (letter : Scalar) :
    productAttempt p worker edges digest profile cap before parent letter =
      ProductOwnership.attempt worker edges profile cap before parent letter := by
  rw [(decode_iff.mp keys).2.2,(ProductOwnership.decode_iff.mp owned).2.2]
  simp only [productAttempt,ProductOwnership.attempt,product_round_exact]

theorem subset_attempt_exact {mir : String} {p : Program} {worker : StorageFrames.Program}
    (keys : decode mir = some p) (owned : StorageFrames.checkedDecode mir = some worker)
    {g : Nfa} {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ)
    (profile : Profile (.single g)) (cap : Nat) (before : Ownership.Live g)
    (parent : Nat) (letter : Scalar) (room : before.generated < Ownership.maxWord) :
    subsetAttempt p worker Expansion.canonical digest profile cap before parent letter =
      Search.attempt profile cap before parent letter := by
  rw [subset_attempt_substitution keys owned,Ownership.checked_program owned]
  exact Ownership.attempt_exact profile cap before parent letter room

theorem product_attempt_exact {mir : String} {p : Program} {worker : ProductOwnership.Program}
    (keys : decode mir = some p) (owned : ProductOwnership.decode mir = some worker)
    {kind : ProductQuery} {left right : Nfa} {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ)
    (profile : Profile (.product kind left right)) (cap : Nat)
    (before : ProductOwnership.Live kind left right) (parent : Nat) (letter : Scalar)
    (room : before.generated < MatchRelG3CliEndpoint.wordMax) :
    productAttempt p worker Expansion.canonical digest profile cap before parent letter =
      Search.attempt profile cap before parent letter := by
  rw [product_attempt_substitution keys owned,(ProductOwnership.decode_iff.mp owned).2.2]
  exact ProductOwnership.attempt_exact profile cap before parent letter room


open RustSearchExpand (ObservationSupply poll)
open RustSearchDriver (Report)

def subsetScan {g : Nfa} (p : Program) (frame : StorageFrames.Program)
    (edges : Expansion.Program) {σ : Type} [BEq σ] (digest : Feed → σ)
    (profile : Profile (.single g)) (cap parent deadline : Nat) (clock : ObservationSupply) :
    List Scalar → RustSearchInit.State (.single g) → Option (RustSearchExpand.Result (.single g))
  | [], before => do
    let .none ← Ownership.project frame none | none
    return .complete before
  | letter :: later, before => do
    let some actual ← Ownership.project frame (some letter) | none
    let polled := poll before
    let late ← Expansion.deadlineStops (.single g)
      (edges.singleEdges.deadlineTarget (clock before.observations) deadline)
    if late then return .timeout polled (actual :: later) else
      match ← subsetAttempt p frame edges digest profile cap polled parent actual with
      | .limit after => return .limit after later
      | .duplicate after | .queued _ after =>
        subsetScan p frame edges digest profile cap parent deadline clock later after

def productScan {kind : ProductQuery} {left right : Nfa} (p : Program)
    (worker : ProductOwnership.Program) (edges : Expansion.Program)
    {σ : Type} [BEq σ] (digest : Feed → σ) (profile : Profile (.product kind left right))
    (cap parent deadline : Nat) (clock : ObservationSupply) :
    List Scalar → RustSearchInit.State (.product kind left right) →
      Option (RustSearchExpand.Result (.product kind left right))
  | [], before => do
    let more ← Expansion.iteratorContinues (.product kind left right)
      (edges.productEdges.iteratorTarget false)
    if more then none else return .complete before
  | letter :: later, before => do
    let more ← Expansion.iteratorContinues (.product kind left right)
      (edges.productEdges.iteratorTarget true)
    if !more then return .complete before
    if MatchRelG3CliEndpoint.wordMax ≤ before.observations then none else
      let polled := poll before
      let late ← Expansion.deadlineStops (.product kind left right)
        (edges.productEdges.deadlineTarget (clock before.observations) deadline)
      if late then return .timeout polled (letter :: later)
      match ← productAttempt p worker edges digest profile cap polled parent letter with
      | .limit after => return .limit after later
      | .duplicate after | .queued _ after =>
        productScan p worker edges digest profile cap parent deadline clock later after

/-- The replacement applies at every edge, including failed and interrupted
scans. The equality preserves the observation cursor and unprocessed suffix. -/
theorem subset_scan_agree {mir : String} {p : Program} {frame : StorageFrames.Program}
    (ok : decode mir = some p) (owned : StorageFrames.checkedDecode mir = some frame)
    {g : Nfa} (edges : Expansion.Program) {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ)
    (profile : Profile (.single g)) (cap parent deadline : Nat) (clock : ObservationSupply) :
    subsetScan p frame edges digest profile cap parent deadline clock =
      Ownership.expand frame edges profile cap parent deadline clock := by
  have step : subsetAttempt p frame edges digest profile cap = Ownership.attempt frame edges profile cap :=
    funext fun before => funext fun id => funext fun letter =>
      subset_attempt_substitution ok owned edges digest profile cap before id letter
  funext letters before
  induction letters generalizing before with
  | nil => rfl
  | cons letter later ih =>
    simp only [subsetScan,Ownership.expand,step,ih]
    cases Ownership.project frame (some letter) with
    | none => rfl
    | some projected =>
      cases projected with
      | none => rfl
      | some actual =>
        simp only [Bind.bind,Option.bind_some]
        cases Expansion.deadlineStops (.single g)
            (edges.singleEdges.deadlineTarget (clock before.observations) deadline) with
        | none => rfl
        | some late =>
          cases late
          · simp only [Option.bind_some,Bool.false_eq_true,↓reduceIte]
            cases Ownership.attempt frame edges profile cap (poll before) parent actual with
            | none => rfl
            | some result => cases result <;> rfl
          · rfl

theorem product_scan_agree {mir : String} {p : Program} {worker : ProductOwnership.Program}
    (ok : decode mir = some p) (owned : ProductOwnership.decode mir = some worker)
    {kind : ProductQuery} {left right : Nfa} (edges : Expansion.Program)
    {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ)
    (profile : Profile (.product kind left right)) (cap parent deadline : Nat)
    (clock : ObservationSupply) :
    productScan p worker edges digest profile cap parent deadline clock =
      ProductOwnership.scan worker edges profile cap parent deadline clock := by
  have step : productAttempt p worker edges digest profile cap =
      ProductOwnership.attempt worker edges profile cap :=
    funext fun before => funext fun id => funext fun letter =>
      product_attempt_substitution ok owned edges digest profile cap before id letter
  funext letters before
  induction letters generalizing before with
  | nil => rfl
  | cons letter later ih =>
    simp only [productScan,ProductOwnership.scan,step,ih]
    cases Expansion.iteratorContinues (.product kind left right)
        (edges.productEdges.iteratorTarget true) with
    | none => rfl
    | some more =>
      cases more
      · rfl
      · simp only [Bind.bind,Option.bind_some,Bool.not_true,Bool.false_eq_true,↓reduceIte]
        split
        · rfl
        · cases Expansion.deadlineStops (.product kind left right)
              (edges.productEdges.deadlineTarget (clock before.observations) deadline) with
          | none => rfl
          | some late =>
            cases late
            · simp only [Option.bind_some,Bool.false_eq_true,↓reduceIte]
              cases ProductOwnership.attempt worker edges profile cap (poll before) parent letter with
              | none => rfl
              | some result => cases result <;> rfl
            · rfl

def subsetExpandAt {g : Nfa} (p : Program) (labels : Outgoing.Program)
    (frame : StorageFrames.Program) (edges : Expansion.Program) {σ : Type} [BEq σ] (digest : Feed → σ)
    (profile : Profile (.single g)) (cap deadline : Nat) (clock : ObservationSupply) :
    ExpandHead (.single g) := fun id before => do
  let node ← nodeAt before.store id
  let letters ← Outgoing.letters labels (.single g) node.key
  subsetScan p frame edges digest profile cap id deadline clock letters before

def productExpandAt {kind : ProductQuery} {left right : Nfa} (p : Program) (labels : Outgoing.Program)
    (worker : ProductOwnership.Program) (edges : Expansion.Program) {σ : Type} [BEq σ] (digest : Feed → σ)
    (profile : Profile (.product kind left right)) (cap deadline : Nat) (clock : ObservationSupply) :
    ExpandHead (.product kind left right) := fun id before => do
  let node ← nodeAt before.store id
  let letters ← Outgoing.letters labels (.product kind left right) node.key
  productScan p worker edges digest profile cap id deadline clock letters before

theorem subset_expand_agree {mir : String} {p : Program} {frame : StorageFrames.Program}
    (ok : decode mir = some p) (owned : StorageFrames.checkedDecode mir = some frame)
    {g : Nfa} (labels : Outgoing.Program) (edges : Expansion.Program) {σ : Type} [BEq σ] [LawfulBEq σ]
    (digest : Feed → σ) (profile : Profile (.single g)) (cap deadline : Nat) (clock : ObservationSupply) :
    subsetExpandAt p labels frame edges digest profile cap deadline clock =
      Outgoing.ownedExpand labels frame edges profile cap deadline clock := by
  funext id before
  unfold subsetExpandAt Outgoing.ownedExpand
  simp only [subset_scan_agree ok owned]

theorem product_expand_agree {mir : String} {p : Program} {worker : ProductOwnership.Program}
    (ok : decode mir = some p) (owned : ProductOwnership.decode mir = some worker)
    {kind : ProductQuery} {left right : Nfa} (labels : Outgoing.Program) (edges : Expansion.Program)
    {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ) (profile : Profile (.product kind left right))
    (cap deadline : Nat) (clock : ObservationSupply) :
    productExpandAt p labels worker edges digest profile cap deadline clock =
      ProductOwnership.expandAt (Outgoing.letters labels (.product kind left right))
        worker edges profile cap deadline clock := by
  funext id before
  unfold productExpandAt ProductOwnership.expandAt
  simp only [product_scan_agree ok owned]

def subsetExecute {g : Nfa} (p : Program) (labels : Outgoing.Program)
    (frame : StorageFrames.Program) (image : Image) {σ : Type} [BEq σ] (digest : Feed → σ)
    (profile : Profile (.single g)) (cap deadline : Nat) (clock : ObservationSupply) :
    Option (Report (.single g)) :=
  (readSeed image profile).bind (loop (readHead image deadline clock)
    (subsetExpandAt p labels frame image.edges digest profile cap deadline clock) (max 1 cap))

def productExecute {kind : ProductQuery} {left right : Nfa} (p : Program) (labels : Outgoing.Program)
    (worker : ProductOwnership.Program) (image : Image) {σ : Type} [BEq σ] (digest : Feed → σ)
    (profile : Profile (.product kind left right)) (cap deadline : Nat) (clock : ObservationSupply) :
    Option (Report (.product kind left right)) :=
  (readSeed image profile).bind (loop (ProductOwnership.boundedHead image deadline clock)
    (productExpandAt p labels worker image.edges digest profile cap deadline clock) (max 1 cap))

theorem subset_execute_agree {mir : String} {p : Program} {frame : StorageFrames.Program}
    (ok : decode mir = some p) (owned : StorageFrames.checkedDecode mir = some frame)
    {g : Nfa} (labels : Outgoing.Program) (image : Image) {σ : Type} [BEq σ] [LawfulBEq σ]
    (digest : Feed → σ) (profile : Profile (.single g)) (cap deadline : Nat) (clock : ObservationSupply) :
    subsetExecute p labels frame image digest profile cap deadline clock =
      Outgoing.owned labels frame image profile cap deadline clock := by
  simp only [subsetExecute,Outgoing.owned,subset_expand_agree ok owned]

theorem product_execute_agree {mir : String} {p : Program} {worker : ProductOwnership.Program}
    (ok : decode mir = some p) (owned : ProductOwnership.decode mir = some worker)
    {kind : ProductQuery} {left right : Nfa} (labels : Outgoing.Program) (image : Image)
    {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ) (profile : Profile (.product kind left right))
    (cap deadline : Nat) (clock : ObservationSupply) :
    productExecute p labels worker image digest profile cap deadline clock =
      ProductOwnership.executeWith (Outgoing.letters labels (.product kind left right))
        worker image profile cap deadline clock := by
  simp only [productExecute,ProductOwnership.executeWith,product_expand_agree ok owned]

/-- Select both owned drivers from the same pipeline, including its decoded
outgoing-label service. The digest is passed into every visited operation. -/
def workers {mir : String} (keys : Program) (route : Pipeline.Program mir)
    {σ : Type} [BEq σ] (digest : Feed → σ) :
    (q : Query) → Profile q → Nat → Nat → ObservationSupply → Option (Report q)
  | .single _ => subsetExecute keys route.labels route.base.frame route.base.image digest
  | .product _ _ _ => productExecute keys route.labels route.pair route.base.image digest

theorem workers_agree {mir : String} {keys : Program} (admitted : decode mir = some keys)
    (route : Pipeline.Program mir) {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ)
    (q : Query) (profile : Profile q) (cap deadline : Nat) (clock : ObservationSupply) :
    workers keys route digest q profile cap deadline clock =
      Pipeline.workers route q profile cap deadline clock := by
  cases q with
  | single =>
    exact subset_execute_agree admitted route.base.storage route.labels route.base.image digest
      profile cap deadline clock
  | product =>
    exact product_execute_agree admitted route.owns route.labels route.base.image digest profile cap deadline clock

theorem workers_exact {mir : String} {keys : Program} (admitted : decode mir = some keys)
    (route : Pipeline.Program mir) {σ : Type} [BEq σ] [LawfulBEq σ] (digest : Feed → σ)
    (q : Query) (profile : Profile q) (cap deadline : Nat) (clock : ObservationSupply)
    (safe : Resource.prepareCheck cap ⟨q,profile⟩ = true) :
    workers keys route digest q profile cap deadline clock =
      Checked.execute route.base.image profile cap deadline clock :=
  (workers_agree admitted route digest q profile cap deadline clock).trans
    (Pipeline.workers_agree route ⟨q,profile⟩ cap deadline clock safe)

end RegexRel.SourceRelation.Checked.KeyRoute
