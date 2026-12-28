module

public import RegexRel.SourceMatch.Trust.NativeUseSearchNext14
public import RegexRel.SourceMatch.Trust.NativeUseSearchWitness14
public import RegexRel.SourceMatch.Trust.Accepting

/-! The queue-selected node supplies both acceptance arguments and the
possible witness index. The acceptance needle is the projected NFA
field; the subset is the inline descriptor selected from the node Vec. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchAccept14

open NativeDomainOwners14 (State)
open NativeUseSearchKey14 (TableAt readComponent)
open NativeUseSearchNext14 (Views)
open NativeUseSearchQueue14 (WordAt)
open NativeUseStep14 (NfaView)
open NativeUseSearchWitness14 (Layout)
open RustSearchMachine (Query Profile Key)
open RustSearchStorage (Store Node nodeAt)

structure Image (bytes : ByteArray) (manifest : String) where
  search : NativeUseSearchNext14.Image bytes manifest
  accept : Accepting.Certificate (search.step.raw.image.splitOn "\n")
  witness : PublicPin.Body
  witnessSelected : NativeUseSearchWitness14.body = some witness
  witnessBound : PublicPin.Bound witness (search.step.raw.image.splitOn "\n")

def load (bytes : ByteArray) (manifest : String) : Option (Image bytes manifest) := do
  let search ← NativeUseSearchNext14.load bytes manifest
  let rows := search.step.raw.image.splitOn "\n"
  let accept ← Accepting.certify rows
  match selected : NativeUseSearchWitness14.body with
  | none => none
  | some witness =>
    if good : witness.check rows = true then
      return ⟨search,accept,witness,selected,PublicPin.Body.check_iff.mp good⟩
    else none

/-- Offset of the accept field following the state vector and start ID
    in the modeled x86-64 NFA layout. -/
def acceptAddress (view : NfaView) : Nat := view.stateHeader+32

def NeedlesAt (s : State) : (query : Query) → Views query → Prop
  | .single nfa, view => WordAt s.bytes (acceptAddress view) nfa.accept
  | .product _ left right, (a,b) =>
      WordAt s.bytes (acceptAddress a) left.accept ∧ WordAt s.bytes (acceptAddress b) right.accept

def side {rows : List String} (cert : Accepting.Certificate rows) (s : State)
    (view : NfaView) (ids : List Nat) : Option Bool := do
  let target ← NativeReceiverBytesLayout14.readWord s.bytes (acceptAddress view)
  (Accepting.run cert.plan cert.callback Accepting.arraySearch ⟨[],0,target⟩ ids).bit

theorem side_exact {rows : List String} (cert : Accepting.Certificate rows)
    {s : State} {view : NfaView} {g : RustNfaArena.Nfa} {ids : List Nat}
    (needle : WordAt s.bytes (acceptAddress view) g.accept)
    (canonical : RustNfaSubset.Canonical g.states.length ids) :
    side cert s view ids = RustNfaSubset.accepting g ids := by
  have ran := Accepting.checked_canonical_accepting cert g ids canonical
  rw [← RustNfaSubset.isAccepting_correct g ids canonical] at ran
  change (Accepting.run cert.plan cert.callback Accepting.arraySearch ⟨[],0,g.accept⟩ ids).bit =
    RustNfaSubset.accepting g ids at ran
  simpa only [side,needle.loaded,Option.bind_some,Bind.bind] using ran

def bad {rows : List String} (cert : Accepting.Certificate rows) (s : State) (table id : Nat) :
    (query : Query) → Views query → Option Bool
  | query@(.single _), view => do
    let subset ← readComponent query s table id 0
    side cert s view subset
  | query@(.product kind _ _), (a,b) => do
    let first ← readComponent query s table id 0
    let left ← side cert s a first
    let second ← readComponent query s table id 24
    let right ← side cert s b second
    return kind.bad left right

theorem bad_exact {rows : List String} (cert : Accepting.Certificate rows)
    {query : Query} {s : State} {table id : Nat} {views : Views query}
    {store : Store query} {node : Node query} (nodes : TableAt s table store)
    (selected : nodeAt store id = some node) (needles : NeedlesAt s query views)
    (valid : RustSearchMachine.Valid query node.key) :
    bad cert s table id query views = RustSearchMachine.queryBad query node.key := by
  cases query with
  | single g =>
    have loaded := NativeUseSearchKey14.single_component nodes selected
    simp [bad,loaded,side_exact cert needles valid,RustSearchMachine.queryBad]
  | product kind left right =>
    obtain ⟨a,b⟩ := views
    obtain ⟨aWord,bWord⟩ := needles
    obtain ⟨aRead,bRead⟩ := NativeUseSearchKey14.product_components nodes selected
    simp [bad,aRead,bRead,side_exact cert aWord valid.1,side_exact cert bWord valid.2,
      RustSearchMachine.queryBad]

def witnessLayout (query : Query) (table : Nat) : Layout :=
  match query with
  | .single _ => Layout.single table
  | .product _ _ _ => Layout.product table

inductive Outcome where
  | expand (block : Nat)
  | found (witness : String) (block : Nat)
  deriving DecidableEq, Repr

def expandBlock : Query → Nat
  | .single _ => 31
  | .product _ _ _ => 36

def foundBlock : Query → Nat
  | .single _ => 26
  | .product _ _ _ => 31

/-- The false branch continues to the outgoing-set iterator. The true
    branch passes the same node ID and node table to reconstruction. -/
def gate {rows} (cert : Accepting.Certificate rows) (s : State) (table id : Nat)
    (query : Query) (views : Views query) : Option Outcome := do
  let witness ← bad cert s table id query views
  if witness then
    let word ← NativeUseSearchWitness14.run (witnessLayout query table) s id
    return .found word (foundBlock query)
  else return .expand (expandBlock query)

theorem gate_exact {rows} (cert : Accepting.Certificate rows)
    {query : Query} {s : State} {table id : Nat} {views : Views query}
    {store : Store query} {node : Node query} (nodes : TableAt s table store)
    (selected : nodeAt store id = some node) (needles : NeedlesAt s query views)
    (valid : RustSearchMachine.Valid query node.key)
    (parents : NativeUseSearchWitness14.TableAt s (witnessLayout query table) store) :
    gate cert s table id query views =
      (RustSearchMachine.queryBad query node.key).bind (fun b =>
        if b then (RustSearchWitness.witnessText store id).map (fun w => .found w (foundBlock query))
        else some (.expand (expandBlock query))) := by
  rw [gate,bad_exact cert nodes selected needles valid,NativeUseSearchWitness14.witness_exact parents]
  cases RustSearchMachine.queryBad query node.key with
  | none => rfl
  | some b =>
    cases b
    · rfl
    · cases RustSearchWitness.witnessText store id <;> rfl

theorem checked_found {bytes manifest} (im : Image bytes manifest)
    {query : Query} {s : State} {table id : Nat} {views : Views query}
    {store : Store query} {node : Node query} (profile : Profile query)
    (nodes : TableAt s table store) (selected : nodeAt store id = some node)
    (needles : NeedlesAt s query views) (valid : RustSearchMachine.Valid query node.key)
    (parents : NativeUseSearchWitness14.TableAt s (witnessLayout query table) store)
    (parentOrder : RustSearchWitness.ParentWF store)
    (edges : RustSearchWitness.EdgesExact query profile store)
    (accepted : RustSearchMachine.queryBad query node.key = some true) :
    PublicPin.Bound PublicPin.pin51675 (im.search.step.raw.image.splitOn "\n") ∧
      PublicPin.Bound im.witness (im.search.step.raw.image.splitOn "\n") ∧
      ∃ word, gate im.accept s table id query views =
        some (.found (RustSearchWitness.encode word) (foundBlock query)) ∧
        RustSearchWitness.execute query profile word = some node.key := by
  obtain ⟨word,witness,replay⟩ := RustSearchWitness.reconstruct_path profile store parentOrder edges id node selected
  exact ⟨im.accept.caller,im.witnessBound,word,
    by simp [gate_exact im.accept nodes selected needles valid parents,accepted,
      RustSearchWitness.witnessText,witness],replay⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchAccept14
