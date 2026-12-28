module

public import RegexRel.SourceMatch.Trust.NativeUseSearchQueue14
public import RegexRel.SourceMatch.Trust.NativeDomainOwners14
public import RegexRel.SourceMatch.Fix04.Emission
public import RegexRel.SourceRelation.Checked.ReachCatalog11
public import RegexRel.RustSearchWitness

/-! The selected reconstruction body follows physical parent fields in
the node slice. The absent-parent encoding ends the walk without reading
the parent word. The visited characters are reversed before UTF-8 output. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchWitness14

open MirIntervalBytes14 (Heap readBytes encode32 decode32)
open NativeDomainOwners14 (State)
open NativeUseSearchQueue14 (WordAt)
open RustSearchMachine (Query Profile Key)
open RustSearchStorage (Store Node nodeAt)

structure Layout where
  header : Nat
  stride : Nat
  parentOffset : Nat

def Layout.single (header : Nat) : Layout := ⟨header,40,24⟩
def Layout.product (header : Nat) : Layout := ⟨header,64,48⟩

def Layout.fits (layout : Layout) (h : VecHeader14.Header) : Prop :=
  h.data % 8 = 0 ∧ layout.stride % 8 = 0 ∧ layout.parentOffset % 8 = 0 ∧
    layout.parentOffset+12 ≤ layout.stride ∧ h.data+layout.stride*h.capacity ≤ 2^64

instance (layout : Layout) (h : VecHeader14.Header) : Decidable (layout.fits h) := by
  unfold Layout.fits
  infer_instance

def parentAddress (layout : Layout) (h : VecHeader14.Header) (id : Nat) : Nat :=
  h.data+layout.stride*id+layout.parentOffset

def noneWord : MirInterval14.U32 := ⟨2^32-1,by decide⟩

def readParent (bytes : Heap) (address : Nat) : Option (Option (Nat × Scalar)) := do
  let u ← (readBytes bytes (address+8) 4).bind decode32
  if u = noneWord then return none
  else if valid : IsScalar u.val then
    let parent ← NativeReceiverBytesLayout14.readWord bytes address
    return some (parent,⟨u.val,valid⟩)
  else none

inductive ParentAt (bytes : Heap) (address : Nat) : Option (Nat × Scalar) → Prop where
  | root : readBytes bytes (address+8) 4 = some (encode32 noneWord) → ParentAt bytes address none
  | child {previous : Nat} {letter : Scalar} :
      WordAt bytes address previous →
      readBytes bytes (address+8) 4 = some (encode32 (MirInterval14.scalarWord letter)) →
      ParentAt bytes address (some (previous,letter))

theorem parent_exact {bytes address incoming} (known : ParentAt bytes address incoming) :
    readParent bytes address = some incoming := by
  cases known with
  | root letters =>
    simp [readParent,letters,MirIntervalBytes14.word_roundtrip]
  | @child parent letter addressWord scalarWord =>
    have live : MirInterval14.scalarWord letter ≠ noneWord := by
      intro same
      have width := letter.property.1
      have equal : letter.val = 4294967295 := congrArg Fin.val same
      omega
    have scalar : IsScalar (MirInterval14.scalarWord letter).val := letter.property
    simp [readParent,scalarWord,MirIntervalBytes14.word_roundtrip,live,scalar,addressWord.loaded]
    exact Subtype.ext rfl

def walk (bytes : Heap) (layout : Layout) (h : VecHeader14.Header) :
    Nat → Nat → List Scalar → Option (List Scalar)
  | 0, _, _ => none
  | fuel+1, id, reversed => do
    guard (id < h.len)
    match ← readParent bytes (parentAddress layout h id) with
    | none => if id = 0 then some reversed.reverse else none
    | some (parent,letter) =>
      if parent < id then walk bytes layout h fuel parent (reversed++[letter]) else none

def run (layout : Layout) (s : State) (id : Nat) : Option String := do
  let h ← VecHeader14.read s.bytes layout.header
  guard (layout.fits h)
  let word ← walk s.bytes layout h h.len id []
  return RustSearchWitness.encode word

structure TableAt {query : Query} (s : State) (layout : Layout) (store : Store query) : Prop where
  header : ∃ h, VecHeader14.read s.bytes layout.header = some h ∧
    h.len = store.nodes.length ∧ layout.fits h ∧
    ∀ id node, nodeAt store id = some node → ParentAt s.bytes (parentAddress layout h id) node.incoming

theorem walk_exact {query : Query} {bytes : Heap} {layout : Layout} {h : VecHeader14.Header}
    {store : Store query} (length : h.len = store.nodes.length)
    (cells : ∀ id node, nodeAt store id = some node → ParentAt bytes (parentAddress layout h id) node.incoming)
    (fuel id : Nat) (reversed : List Scalar) :
    walk bytes layout h fuel id reversed = RustSearchWitness.walk store fuel id reversed.reverse := by
  induction fuel generalizing id reversed with
  | zero => rfl
  | succ fuel ih =>
    cases found : nodeAt store id with
    | none =>
      have beyond : ¬ id < h.len := by
        rw [length]
        exact Nat.not_lt_of_ge ((RustSearchStorage.invalid_id_rejected store id).mp found)
      simp [walk,RustSearchWitness.walk,guard,found,beyond]
    | some node =>
      have inside : id < h.len := length.symm ▸ (List.getElem?_eq_some_iff.mp found).1
      have linked := parent_exact (cells id node found)
      cases incoming : node.incoming with
      | none => simp [walk,RustSearchWitness.walk,guard,inside,linked,incoming,found]
      | some edge =>
        obtain ⟨parent,letter⟩ := edge
        simp [walk,RustSearchWitness.walk,guard,inside,linked,incoming,found,ih,List.reverse_append]

theorem witness_exact {query : Query} {s : State} {layout : Layout} {store : Store query}
    (table : TableAt s layout store) (id : Nat) :
    run layout s id = RustSearchWitness.witnessText store id := by
  obtain ⟨h,found,length,fits,cells⟩ := table.header
  simp [run,found,guard,fits,walk_exact length cells,length,RustSearchWitness.witnessText,
    RustSearchWitness.reconstruct,Option.bind_eq_bind]
  cases RustSearchWitness.walk store store.nodes.length id [] <;> rfl

def body : Option PublicPin.Body :=
  SourceRelation.Checked.Reach11.supplements.find? (fun b => b.first == 14590)

structure Image (bytes : ByteArray) (manifest : String) where
  raw : Fix04.Emission.Certificate .library bytes manifest
  source : PublicPin.Body
  selected : body = some source
  bound : PublicPin.Bound source (raw.image.splitOn "\n")

def load (bytes : ByteArray) (manifest : String) : Option (Image bytes manifest) := do
  let raw ← Fix04.Emission.load .library bytes manifest
  match selected : body with
  | none => none
  | some source =>
    if good : source.check (raw.image.splitOn "\n") = true then
      some ⟨raw,source,selected,PublicPin.Body.check_iff.mp good⟩
    else none

theorem reached {bytes manifest} (image : Image bytes manifest)
    {query : Query} {s : State} {layout : Layout} {store : Store query} {profile : Profile query}
    (table : TableAt s layout store) (parents : RustSearchWitness.ParentWF store)
    (edges : RustSearchWitness.EdgesExact query profile store) {id : Nat} {node : Node query}
    (selected : nodeAt store id = some node) :
    PublicPin.Bound image.source (image.raw.image.splitOn "\n") ∧
      ∃ word, run layout s id = some (RustSearchWitness.encode word) ∧
        RustSearchWitness.execute query profile word = some node.key := by
  obtain ⟨word,witness,ran⟩ := RustSearchWitness.reconstruct_path profile store parents edges id node selected
  exact ⟨image.bound,word,by simp [witness_exact table id,RustSearchWitness.witnessText,witness],ran⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchWitness14
