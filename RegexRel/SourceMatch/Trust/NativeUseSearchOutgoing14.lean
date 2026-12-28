module

public import RegexRel.SourceMatch.Trust.NativeUseSearchFrames14
public import RegexRel.RustSearchExpand

/-! Nfa::outgoing_sets follows the popped node's subset into the graph
and returns inline CharSet projections. The collection preserves state
and edge order, including repeated projections in the product chain. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchOutgoing14

open NativeDomainOwners14 (State)
open NativeLoan14 (Place)
open NativeUseAdvance14 (stride)
open NativeUseScan14 (RowAt)
open NativeUseBorrow14 (Restored)
open NativeUseStep14 (GraphAt NfaView readRow)
open NativeUseSearchNext14 (Views GraphsAt)
open NativeUseSearchKey14 (TableAt readComponent)
open RustAstAdapter (CheckedSet)
open RustNfaArena (Nfa Transition readState)
open RustSearchMachine (Query Key)
open RustSearchStorage (Store Node nodeAt)

structure LabelAt (s : State) (places : List Place) (p : Place) (set : CheckedSet) : Prop where
  tracked : p ∈ places
  owner : NativeClassEntry14.Owned s.owners p
  read : s.read p = some set.val
  normalized : RustIntervals.Normalized set.val

theorem LabelAt.later {s t : State} {places : List Place} {p : Place}
    {set : CheckedSet} {limit : Nat} (label : LabelAt s places p set)
    (restored : Restored s t places limit) : LabelAt t places p set :=
  ⟨label.tracked,restored.unborrowed _ label.owner,(restored.reads _).trans label.read,label.normalized⟩

inductive LabelsAt (s : State) (places : List Place) : List Place → List CheckedSet → Prop
  | nil : LabelsAt s places [] []
  | cons {p : Place} {label : CheckedSet} {ps : List Place} {labels : List CheckedSet} :
      LabelAt s places p label → LabelsAt s places ps labels →
      LabelsAt s places (p::ps) (label::labels)

theorem LabelsAt.later {s t : State} {places ps : List Place} {labels : List CheckedSet}
    {limit : Nat} (ls : LabelsAt s places ps labels) (restored : Restored s t places limit) :
    LabelsAt t places ps labels := by
  induction ls with
  | nil => exact .nil
  | cons first _ ih => exact .cons (first.later restored) ih

theorem LabelsAt.append {s : State} {places a b : List Place} {first second : List CheckedSet}
    (left : LabelsAt s places a first) (right : LabelsAt s places b second) :
    LabelsAt s places (a++b) (first++second) := by
  induction left with
  | nil => exact right
  | cons here _ ih => exact .cons here ih

def row (s : State) (base : Nat) : (count index : Nat) → Option (List Place)
  | 0, _ => some []
  | n+1, i => do
    let p ← NativeUseAdvance14.label s (base+stride*i)
    return p :: (← row s base n (i+1))

theorem row_exact {s : State} {places : List Place} {base index : Nat} {edges : List Transition}
    (atRow : RowAt s places base index edges) :
    ∃ ps, row s base edges.length index = some ps ∧ LabelsAt s places ps (edges.map Transition.label) := by
  induction atRow with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons first _ ih =>
    obtain ⟨ps,ran,refs⟩ := ih
    exact ⟨_,by simp [row,first.label,ran],
      .cons ⟨first.tracked,first.owner,first.bytes,first.normalized⟩ refs⟩

def collect (s : State) (view : NfaView) : List Nat → Option (List Place)
  | [] => some []
  | id::ids => do
    let r ← readRow view s id
    let here ← row s r.base r.remaining r.index
    let there ← collect s view ids
    return here++there

theorem collect_exact {s : State} {places : List Place} {view : NfaView}
    {g : Nfa} {ids : List Nat}
    (graph : GraphAt s places view g) :
    match RustNfaOutgoing.outgoing g ids with
    | none => collect s view ids = none
    | some labels => ∃ ps, collect s view ids = some ps ∧ LabelsAt s places ps labels := by
  induction ids with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons id ids ih =>
    cases selected : readState g.states id with
    | none =>
      simp [RustNfaOutgoing.outgoing,RustNfaOutgoing.selectedRows,selected,collect,graph.miss selected]
    | some state =>
      obtain ⟨start,loaded,entries⟩ := graph.row id state selected
      obtain ⟨head,ran,refs⟩ := row_exact entries
      cases later : RustNfaOutgoing.selectedRows g.states ids with
      | none =>
        simp [RustNfaOutgoing.outgoing,later] at ih
        simp [RustNfaOutgoing.outgoing,RustNfaOutgoing.selectedRows,selected,later,collect,loaded,ih]
      | some rows =>
        have suffix : ∃ ps, collect s view ids = some ps ∧
            LabelsAt s places ps (RustNfaOutgoing.labels rows) := by
          simpa [RustNfaOutgoing.outgoing,later] using ih
        obtain ⟨tail,following,tailRefs⟩ := suffix
        simp only [RustNfaOutgoing.outgoing,RustNfaOutgoing.selectedRows,selected,later]
        refine ⟨head++tail,?_,?_⟩
        · simp [collect,loaded,ran,following]
        · exact refs.append tailRefs

def run (s : State) (table id : Nat) : (query : Query) → Views query → Option (List Place)
  | query@(.single _), view => do
    let ids ← readComponent query s table id 0
    collect s view ids
  | query@(.product _ _ _), (a,b) => do
    let first ← readComponent query s table id 0
    let left ← collect s a first
    let second ← readComponent query s table id 24
    let right ← collect s b second
    return left++right

theorem from_node {s : State} {places : List Place} {query : Query} {views : Views query}
    {table id : Nat} {store : Store query} {node : Node query}
    (graph : GraphsAt s places query views) (nodes : TableAt s table store)
    (selected : nodeAt store id = some node) :
    match RustSearchExpand.outgoing query node.key with
    | none => run s table id query views = none
    | some labels => ∃ ps, run s table id query views = some ps ∧ LabelsAt s places ps labels := by
  cases query with
  | single g =>
    simpa [run,RustSearchExpand.outgoing,NativeUseSearchKey14.single_component nodes selected] using
      collect_exact (ids := node.key) graph
  | product kind left right =>
    obtain ⟨a,b⟩ := views
    obtain ⟨ga,gb⟩ := graph
    obtain ⟨first,second⟩ := NativeUseSearchKey14.product_components nodes selected
    have aRan := collect_exact (ids := node.key.1) ga
    have bRan := collect_exact (ids := node.key.2) gb
    cases labelA : RustNfaOutgoing.outgoing left node.key.1 with
    | none =>
      have missing : collect s a node.key.1 = none := by simpa [labelA] using aRan
      simp [run,RustSearchExpand.outgoing,RustNfaOutgoing.product,first,labelA,missing]
    | some asets =>
      obtain ⟨aps,aLoaded,aRefs⟩ := show ∃ ps, collect s a node.key.1 = some ps ∧
        LabelsAt s places ps asets by simpa [labelA] using aRan
      cases labelB : RustNfaOutgoing.outgoing right node.key.2 with
      | none =>
        have missing := show collect s b node.key.2 = none by simpa [labelB] using bRan
        simp [run,RustSearchExpand.outgoing,RustNfaOutgoing.product,first,second,labelA,labelB,missing]
      | some bsets =>
        obtain ⟨bps,bLoaded,bRefs⟩ := show ∃ ps, collect s b node.key.2 = some ps ∧
          LabelsAt s places ps bsets by simpa [labelB] using bRan
        simp only [RustSearchExpand.outgoing,RustNfaOutgoing.product,labelA,labelB]
        exact ⟨aps++bps,by simp [run,first,second,aLoaded,bLoaded],aRefs.append bRefs⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchOutgoing14
