module

public import RegexRel.SourceMatch.Trust.NativeUseSearchOutgoing14
public import RegexRel.SourceMatch.Trust.NativeUseRepresentatives14

/-! At expansion, read the node and project the label owners from its
selected rows. Derive the endpoint bound from the profile and the validity
of the key from the synchronized search store. The representative generator
does not receive a list of logical labels or letters. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchAlphabet14

open NativeParserStore14 (Arena)
open NativeLoan14 (Place)
open NativeDomainOwners14 (State)
open NativeUseBorrow14 (Restored)
open NativeUseBoundary14 (Labels)
open NativeUseSearchNext14 (Views GraphsAt)
open NativeUseSearchKey14 (TableAt)
open NativeUseSearchOutgoing14 (LabelsAt)
open RustAstAdapter (CheckedSet)
open RustNfaArena (Nfa labelAdmitted)
open RustSearchMachine (Query Key Profile Valid Side)
open RustSearchStorage (Store Node nodeAt)
open RustSearchExpand (outgoing representatives)

theorem admitted_side {g : Nfa} (profile : Side g) (ids : List Nat)
    (valid : RustNfaSubset.Canonical g.states.length ids) :
    ∃ xs, RustNfaOutgoing.outgoing g ids = some xs ∧ ∀ x ∈ xs, labelAdmitted x = true := by
  obtain ⟨rows,_,ran,_,spec⟩ := RustNfaOutgoing.outgoing_contract g ids valid
  refine ⟨_,ran,?_⟩
  intro x mem
  obtain ⟨i,_,row,read,edge,has,rfl⟩ := (spec x).mp mem
  exact profile.wellFormed.labels row (List.mem_of_getElem? read) edge has

theorem admitted {q : Query} (profile : Profile q) (key : Key q) (valid : Valid q key) :
    ∃ xs, outgoing q key = some xs ∧ ∀ x ∈ xs, labelAdmitted x = true := by
  cases q with
  | single g => exact admitted_side profile key valid
  | product kind g h =>
    obtain ⟨xs,first,left⟩ := admitted_side profile.1 key.1 valid.1
    obtain ⟨ys,last,right⟩ := admitted_side profile.2 key.2 valid.2
    refine ⟨xs++ys,RustNfaOutgoing.product_order g h _ _ _ _ first last,?_⟩
    intro x mem
    exact (List.mem_append.mp mem).elim (left x) (right x)

theorem translate {a : Arena} {ps xs} (image : LabelsAt a.u a.kept ps xs)
    (bounded : ∀ x ∈ xs, labelAdmitted x = true) : Labels a ps xs := by
  induction image with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons ⟨h.tracked,h.owner,h.read,h.normalized,bounded _ (by simp)⟩
      (ih fun x hx => bounded x (List.mem_cons_of_mem _ hx))

theorem projected (xs : List CheckedSet) :
    (representatives xs).map Subtype.val = RustNfaRepresentatives.representatives xs := by
  simp [representatives,List.map_map,Function.comp_def]

def run (a : Arena) (table id : Nat) (q : Query) (views : Views q) :
    Option (List Nat × State) := do
  let ps ← NativeUseSearchOutgoing14.run a.u table id q views
  NativeUseRepresentatives14.run a ps

theorem from_key {a : Arena} {q : Query} {views : Views q} {table id : Nat}
    {store : Store q} {node : Node q} (profile : Profile q)
    (v : a.Valid) (space : NativeUseCapture14.address a+4 ≤ 2^64)
    (graph : GraphsAt a.u a.kept q views) (nodes : TableAt a.u table store)
    (selected : nodeAt store id = some node) (valid : Valid q node.key) :
    ∃ xs t, outgoing q node.key = some xs ∧
      run a table id q views = some ((representatives xs).map Subtype.val,t) ∧
      Restored a.u t a.kept a.limit := by
  obtain ⟨xs,actual,bounds⟩ := admitted profile node.key valid
  have read := NativeUseSearchOutgoing14.from_node graph nodes selected
  rw [actual] at read
  obtain ⟨ps,places,owned⟩ := read
  obtain ⟨t,ran,post⟩ := NativeUseRepresentatives14.exact_run v (translate owned bounds) space
  exact ⟨xs,t,actual,by rw [projected,run,places]; exact ran,post⟩

theorem from_store {a : Arena} {q : Query} {views : Views q} {table id cap : Nat}
    {before : RustSearchInit.State q} {node : Node q} (profile : Profile q)
    (v : a.Valid) (space : NativeUseCapture14.address a+4 ≤ 2^64)
    (graph : GraphsAt a.u a.kept q views) (nodes : TableAt a.u table before.store)
    (ready : RustSearchExpand.Ready profile cap before)
    (selected : nodeAt before.store id = some node) :
    ∃ xs t, outgoing q node.key = some xs ∧
      run a table id q views = some ((representatives xs).map Subtype.val,t) ∧
      Restored a.u t a.kept a.limit ∧ (NativeJointScoped14.replace a t).Valid ∧
      (representatives xs).length ≤ 2 + 2 * RustNfaOutgoing.intervals xs := by
  have available := List.mem_of_getElem? selected
  have valid : Valid q node.key := ready.store.admitted node.key
    ((ready.store.synchronized node.key).mpr (Or.inl (List.mem_map_of_mem available)))
  obtain ⟨xs,t,labels,ran,post⟩ := from_key profile v space graph nodes selected valid
  exact ⟨xs,t,labels,ran,post,(NativeJointRestore14.carries v post).valid,
    RustSearchExpand.length_bound xs⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchAlphabet14
