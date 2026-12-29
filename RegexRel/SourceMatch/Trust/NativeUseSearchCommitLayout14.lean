module

public import RegexRel.SourceMatch.Trust.NativeUseSearchLayoutCheck14
public import RegexRel.SourceMatch.Trust.NativeUseSearchRegister14

/-! Install a fresh key using the finite reservation checks. The
    computed check replaces both the per-byte enqueue geometry and the
    visited-key frame obligations in the successor refinement. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchCommitLayout14

open NativeDomainOwners14 (State)
open NativeUseSearchAppend14 (Child)
open NativeUseSearchCommit14 (Layout Outcome)
open NativeUseSearchCommitGrowth14 (After StateAt)
open NativeUseSearchKey14 (At)
open NativeUseSearchLayoutCheck14 (check keyCells separated successorWrites)
open NativeUseSearchPublish14 (Plan)
open NativeUseSearchQueue14 (Descriptor WordAt)
open RustSearchMachine (Key Profile Query)
open RustSearchStorage (Node)
open SourceRelation.Checked
open SourceRelation.Checked.CapturedKeys14 (Image)
open VecHeader14 (Header)

def retain (query : Query) (s : State) (table queue : Nat) (plan : Plan)
    (h : Header) (q : Descriptor) (addresses : List Nat) : Bool :=
  separated (successorWrites plan query table queue h q) (keyCells query s addresses)

theorem retained {query : Query} {s : State} {table queue : Nat} {plan : Plan} {h : Header}
    {q : Descriptor} {addresses : List Nat} (checked : retain query s table queue plan h q addresses = true) :
    ∀ a ∈ addresses, ∀ p, NativeUseSearchKey14.KeyByte query s a p →
      plan.Outside query table queue h q p := by
  intro a member p seen
  exact NativeUseSearchLayoutCheck14.avoids_successor
    (NativeUseSearchLayoutCheck14.avoids_of_separated checked
      (NativeUseSearchLayoutCheck14.cell_covered member seen))

theorem commit_checked {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layout} {q : Descriptor} {h : Header}
    {cloned limit : Nat} {addresses : List Nat} {before : RustSearchInit.State query}
    {node : Node query} {key : Key query} {child : Child} {plan : Plan}
    (profile : Profile query)
    (selected : RustSearchStorage.nodeAt before.store child.parent = some node)
    (computed : RustSearchMachine.step query profile node.key child.scalar = some key)
    (original : At query s child.source key) (copy : At query s cloned key)
    (physical : StateAt s l q addresses before.store)
    (config : WordAt s.bytes l.stateLimit limit) (loaded : VecHeader14.read s.bytes l.table = some h)
    (visitedRoom : before.store.visited.length < (RustSearchStorage.forCap limit).visited)
    (queueRoom : before.store.queue.length ≤ before.store.nodes.length)
    (fresh : key ∉ before.store.visited → before.store.nodes.length < limit →
      check query s l.table l.queue plan h q child = true)
    (keep : retain query s l.table l.queue plan h q (addresses++[cloned]) = true) :
    ∃ outcome, NativeUseSearchCommitGrowth14.commit im.program service query s l addresses cloned child plan =
        some outcome ∧
      RustSearchSuccessor.attempt profile limit before child.parent child.scalar =
        some (outcome.abstract before child key) ∧ After l q plan before child key outcome :=
  NativeUseSearchCommitGrowth14.commit_refines im service profile selected computed copy physical config
    loaded visitedRoom queueRoom (fun new space =>
      NativeUseSearchLayoutCheck14.ready loaded physical.nodes original physical.ring
        (NativeUseSearchLayoutCheck14.check_sound (fresh new space))) (retained keep)

end RegexRel.SourceMatch.Trust.NativeUseSearchCommitLayout14
