import RegexRel.OneReader.RelationAlphabetService

/-! Discharge alphabet interpreter word-width conditions from the existing
NFA label invariant, rather than assuming an additional search precondition. -/
namespace RegexRel.OneReader.RelationAlphabet
open RustAstAdapter (CheckedSet)
open RustNfaArena RustIntervals
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def LabelFits (x : CheckedSet) : Prop :=
  (∀ i ∈ x.val, i.lo < 2^32 ∧ i.hi+1 < 2^32) ∧ x.val.length < 2^64

private theorem separated_length (xs : List Interval) (lower upper : Nat)
    (wf : WellFormed xs) (sep : Separated xs)
    (low : ∀ i ∈ xs, lower ≤ i.lo) (high : ∀ i ∈ xs, i.hi ≤ upper) :
    xs.length ≤ upper+1-lower := by
  induction xs generalizing lower with
  | nil => simp
  | cons i xs ih =>
    have ord := wf i (by simp)
    have hlo := low i (by simp)
    have hhi := high i (by simp)
    obtain ⟨before,after⟩ := List.pairwise_cons.mp sep
    have tail := ih (i.hi+1) (fun j hj => wf j (by simp [hj])) after
      (fun j hj => by have a := before j hj; omega)
      (fun j hj => high j (by simp [hj]))
    simp only [List.length_cons]
    omega

theorem label_fits (x : CheckedSet) (admitted : labelAdmitted x = true) : LabelFits x := by
  have hi : ∀ i ∈ x.val, i.hi ≤ 0x10FFFF := by
    intro i member
    exact of_decide_eq_true ((List.all_eq_true.mp admitted) i member)
  constructor
  · intro i member
    have ordered := x.property.1 i member
    have bound := hi i member
    omega
  · have count := separated_length x.val 0 0x10FFFF x.property.1 x.property.2 (by simp) hi
    omega

theorem selected_labels_fit {resources : Resources} {g : Nfa} (wf : NfaWF resources g)
    {ids : List Nat} {rows : List State} (selected : RustNfaOutgoing.selectedRows g.states ids = some rows) :
    ∀ x ∈ RustNfaOutgoing.labels rows, LabelFits x := by
  intro x member
  obtain ⟨row,inRows,edge,inEdges,rfl⟩ := (by
    simpa [RustNfaOutgoing.labels,List.mem_flatMap,List.mem_map] using member :
      ∃ row ∈ rows, ∃ edge ∈ row.transitions, edge.label = x)
  obtain ⟨id,_,found⟩ := (RustNfaOutgoing.row_membership selected row).mp inRows
  have rowIn : row ∈ g.states := List.mem_of_getElem? found
  exact label_fits edge.label (wf.labels row rowIn edge inEdges)

theorem outgoing_fits {resources : Resources} {g : Nfa} (wf : NfaWF resources g)
    {ids : List Nat} {xs : List CheckedSet} (out : RustNfaOutgoing.outgoing g ids = some xs) :
    ∀ x ∈ xs, LabelFits x := by
  unfold RustNfaOutgoing.outgoing at out
  cases h : RustNfaOutgoing.selectedRows g.states ids with
  | none => simp [h] at out
  | some rows =>
    have eq : RustNfaOutgoing.labels rows = xs := by simpa [h] using out
    rw [← eq]
    exact selected_labels_fit wf h

end RegexRel.OneReader.RelationAlphabet
