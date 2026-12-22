module

public import RegexRel.SourceRelation.Checked.ReceiverSelection

/-! Execute the selection borrow in its report metadata call order. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.AnalysisRender

open RelationModel (Request)
open DispatchRoute (MetadataMethod)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Invoke the selection accessor on the same concrete receiver used by
the other metadata calls. Its copied value becomes the base report input. -/
def metadata {mir cli : String} (a : ReceiverSelection.Image mir cli)
    (receiver : ReceiverRoute.Receiver) :
    Option (AuxRoute.BackendCode × ReceiverSelection.Result) := do
  let call := a.dispatch.metadata.call a.dispatch.tables receiver
  let (.text name, _) ← call .name | none
  let (.text version, _) ← call .version | none
  let (.text orientation, _) ← call .orientation | none
  let selection ← ReceiverSelection.run a receiver 1 (.shared 0)
  let (.text order, _) ← call .witnessOrder | none
  return (⟨name,version,orientation,order⟩,selection)

def selectionView (viaCLI : Bool) : ReceiverSelection.Result :=
  ⟨none,⟨none,.shared 0⟩,if viaCLI then [.acquire 4,.clone 2,.release 4] else []⟩

theorem metadata_exact {mir cli : String} (a : ReceiverSelection.Image mir cli)
    (viaCLI : Bool) (x : Request) :
    metadata a (ReceiverRoute.expectedTrace viaCLI x).entry =
      some (AuxRoute.expectedBackend,selectionView viaCLI) := by
  unfold metadata
  rw [a.dispatch.metadataExact,a.dispatch.tablesExact]
  cases viaCLI with
  | false =>
    change (do
      let view ← ReceiverSelection.run a (.automata (ReceiverRoute.directOrigin x)) 1 (.shared 0)
      return (AuxRoute.expectedBackend,view)) = _
    rw [ReceiverSelection.default_no_cell]
    rfl
  | true =>
    change (do
      let view ← ReceiverSelection.run a (.oriented ⟨.cliPromotion,.forward,none⟩) 1 (.shared 0)
      return (AuxRoute.expectedBackend,view)) = _
    rw [ReceiverSelection.clone_releases_shared_owner a _ 1 0 (by decide)]
    rfl

end RegexRel.SourceRelation.Checked.AnalysisRender
