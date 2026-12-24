module
public import RegexRel.SourceMatch.Trust.RunComplete

/-! Reconstruct the retained objects by folding over just the paid cuts.
A report can be denied on its first request. In that case the transfer
from the worker is computed without any paid report event. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Match42

open CompilerRefusal (Policy)
open LiveBuild (Built treeOwner)
open MatchRelG3RawNfa (NativeConfig)
open Resource.FrontendLifetime.Compiler (resident)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

inductive Payload where
  | search (owners : List RunWorker.Owner)
  | report (owners : List RunReport.Allocation)

def Payload.atReport : Payload → List RunReport.Allocation
  | .search xs => (xs.filterMap asPayload).reverse
  | .report xs => xs

theorem payload_exact (actual : ForwardMatch.Worker) :
    (Payload.search (RunWorker.outputOwners actual)).atReport = RunReport.initialOwners actual := by
  change (((actual.live.report.relation.toList.map RunWorker.Owner.relation ++
    actual.live.report.witness.toList.map RunWorker.Owner.witness).filterMap asPayload).reverse) =
      actual.live.report.witness.toList.map (RunReport.textAllocation .backendWitness) ++
      actual.live.report.relation.toList.map (RunReport.textAllocation .backendRelation)
  cases actual.live.report.relation <;> cases actual.live.report.witness <;> rfl

abbrev Inventory := List LiveBuild.Owner × Payload

def commit (p : Policy) (i : Inventory) : Cut → Inventory
  | .prepare e => (e.applyOwners p i.1,i.2)
  | .search _ e =>
    let owners := match i.2 with
      | .search xs => xs
      | .report _ => []
    (i.1,.search (RunWorker.Cut.applyOwners owners e))
  | .report _ _ e => (i.1,.report (RunReport.Cut.applyOwners i.2.atReport e))
  | .notice .. => i

def inventory (p : Policy) (paid : List Cut) : Inventory :=
  paid.foldl (commit p) ([],.search [])

def builtOwners (p : Policy) (b : Built) : List LiveBuild.Owner :=
  [.arena b.graph.states,treeOwner p b.tree]

def NoticeOwners (p : Policy) (held : Nat) (xs : List LiveBuild.Owner) : Prop :=
  (held = 0 ∧ (xs = [] ∨ ∃ t, xs = [treeOwner p t])) ∨
  ∃ b, held = resident b.graph.states ∧ xs = builtOwners p b

/-- Parser requests precede publication of any tree. Either collection
itself was refused, or the paid prefix begins with the live cursor.
The corresponding Journal.Halt in LiveOwners supplies the call stack. -/
def AtCut (p : Policy) (text : String) (paid : List Cut) : Cut → Prop
  | .prepare (.parse op) =>
    let first : ParserClassTimeline.Cut := .parser ⟨.cursorCollect,text.length⟩
    inventory p paid = ([],.search []) ∧
      ((paid = [] ∧ op = first) ∨ ∃ tail, paid = .prepare (.parse first) :: tail)
  | .prepare (.build tree op) => inventory p paid = (op.owners p tree,.search [])
  | .prepare _ => False
  | .search b op => inventory p paid = (builtOwners p b,.search op.owners)
  | .report b _ op =>
    (inventory p paid).1 = builtOwners p b ∧ (inventory p paid).2.atReport = op.owners
  | .notice held _ => NoticeOwners p held (inventory p paid).1 ∧ (inventory p paid).2 = .search []

private theorem prep (p : Policy) (es : List LiveBuild.Event) (xs : List LiveBuild.Owner) :
    (es.map Cut.prepare).foldl (commit p) (xs,.search []) =
      (es.foldl (LiveBuild.Event.applyOwners p) xs,.search []) := by
  induction es generalizing xs with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem work (p : Policy) (b : Built) (es : List RunWorker.Cut)
    (xs : List LiveBuild.Owner) (ys : List RunWorker.Owner) :
    (es.map (Cut.search b)).foldl (commit p) (xs,.search ys) =
      (xs,.search (es.foldl RunWorker.Cut.applyOwners ys)) := by
  induction es generalizing ys with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem publish (p : Policy) (b : Built) (a : ForwardMatch.Worker) (es : List RunReport.Cut)
    (xs : List LiveBuild.Owner) (ys : Payload) :
    let done := (es.map (Cut.report b a)).foldl (commit p) (xs,ys)
    done.1 = xs ∧ done.2.atReport = es.foldl RunReport.Cut.applyOwners ys.atReport := by
  induction es generalizing ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons e _ ih => exact ih (.report (RunReport.Cut.applyOwners ys.atReport e))

private theorem no_tree (p : Policy) (es : List ParserClassTimeline.Cut) :
    (es.map LiveBuild.Event.parse).foldl (LiveBuild.Event.applyOwners p) [] = [] := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem post (p : Policy) (es : List LiveBuild.Event) (v : Front)
    (prior : FrontInventory p es v) {tail cut} (held : LocalOwners v tail cut) (text : String) :
    AtCut p text (es.map Cut.prepare ++ tail) cut := by
  cases held with
  | notice n _ eq =>
    simp only [AtCut,inventory,List.append_nil,prep]
    refine ⟨?_,True.intro⟩
    cases v with
    | syntaxResult _ => exact .inl ⟨eq,.inl prior⟩
    | sizeResult _ => exact .inl ⟨eq,.inr prior⟩
    | ready _ b => exact .inr ⟨b,eq,prior⟩
  | search _ b xs e entered owned =>
    subst v
    simp only [AtCut,inventory,List.foldl_append,prep,work,owned]
    exact congrArg (fun z => (z,Payload.search e.owners)) prior
  | report _ b a xs ys e entered moved _ owned =>
    subst v
    simp only [AtCut,inventory,List.foldl_append,prep,work,moved]
    obtain ⟨kept,current⟩ := publish p b a ys (es.foldl (LiveBuild.Event.applyOwners p) [])
      (.search (RunWorker.outputOwners a))
    rw [payload_exact,owned] at current
    exact ⟨kept.trans prior,current⟩

theorem inventory_exact {files : PublicPin.Files} (c : Live.Certificate files) (limits : Site → Nat)
    (bytes : Nat) (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64)
    {paid cut} (h : LiveOwners c limits bytes cfg text paid cut) :
    AtCut (policy cfg bytes) text paid cut := by
  rcases h with ⟨es,op,rfl,rfl,before⟩ | ⟨es,v,tail,_,_,prior,rfl,held⟩
  · cases op with
    | parse op =>
      obtain ⟨prefixCuts,f,ran,rfl,rfl⟩ := before
      refine ⟨?_,?_⟩
      · rw [inventory,prep,no_tree]
      · rw [Live.enter,dite_eq_left width,Live.Step.issue] at ran
        split at ran
        · cases ran
          exact .inl ⟨rfl,rfl⟩
        · simp only [Journal.Receipt.prepend,List.singleton_append] at ran
          exact .inr ⟨_,congrArg (fun xs => (xs.map LiveBuild.Event.parse).map Cut.prepare)
            (congrArg Journal.Receipt.admitted ran.symm)⟩
    | build tree op =>
      rw [AtCut,inventory,prep,before.2.2.2.2]
    | tree | size | openArena => exact False.elim before
  · exact post _ es v prior held text

end RegexRel.SourceMatch.Trust.Match42
