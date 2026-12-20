module

public import RegexRel.SourceMatch.ResidualJournal

/-!
Focused mutation witnesses. These run the recursive calls used by the
two captured workers. In particular, undoing the private memo on refusal,
checking the cap before a hit, or publishing an edge before binding its
target would change the observations below.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Residual.Controls

open MatchRelD1MirInit
open MatchRelD1MirIntern (Control pinnedControl)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalReg NormalForm Plan)
open MatchRelD2Steps (MemoKey)
open MatchRelD3MemoWalk (TermKey)
open MatchRelD2MirDerivative (recursiveMemoWithConstructs)
open MatchRelD3MirRawConstruct (inspectedMemo)
open RustDebugChar (ofChar)

def dHash : MemoKey → UInt64 := fun _ => 0
def tHash : TermKey → UInt64 := fun _ => 0
def word : Reg → UInt64 := fun _ => 0
def a := ofChar 'a'
def b := ofChar 'b'

structure Observation where
  installed : Bool
  current : Nat
  charged : Nat
  states : Nat
  ids : Nat
  transitions : Nat
  privateRows : Nat
  deriving DecidableEq

def observe {K J V : Type} (m : Move K (Memo J V)) : Observation :=
  ⟨m.installed,m.after.current,m.after.generated,m.after.store.states.length,
    m.after.store.ids.size,m.after.outer.size,m.memo.length⟩

def derivative (start : Reg) (cap : Nat) :=
  advanceTwoMaps .brzozowski reg.operations edge.operations (recursiveMemoWithConstructs dHash)
    cap (charge (seed .brzozowski reg start)) a []

def partialForm (cap : Nat) :=
  advanceTwoMaps .antimirov form.operations edge.operations (inspectedMemo tHash)
    cap (charge (seed .antimirov form (antimirovInitial .eps .eps))) a []

theorem derivative_refusal :
    (derivative .eps 1).map observe = .ok ⟨false,0,1,1,1,0,1⟩ := by
  with_unfolding_all rfl

def rowsAfter : MatchRelD3MemoWalk.FormMemo := ((inspectedMemo tHash).resolve [] (antimirovInitial .eps .eps) a).2

theorem form_step :
    (inspectedMemo tHash).resolve [] (antimirovInitial .eps .eps) a =
      (⟨[],by simp⟩,rowsAfter) := by
  apply Prod.ext
  · refine ((inspectedMemo tHash).exact [] _ a (by intro row h; cases h)).1.trans ?_
    apply Subtype.ext
    change RustAntimirovSearch.lazyVector a (antimirovInitial .eps .eps) = []
    rw [RustAntimirovSearch.lazyVector_eq]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have impossible := ((RustLinearForm.mem_canonical x _).mp hx).1
    change x ∈ [Reg.eps].flatMap (RustLinearForm.rawPartial a) at impossible
    simp [RustLinearForm.rawPartial] at impossible
  · rfl

theorem form_refusal :
    (partialForm 1).toOption.map observe = some ⟨false,0,1,1,1,0,1⟩ := by
  simp only [partialForm,advanceTwoMaps,charge,seed_eq,edge.empty,List.getElem?_cons_zero,form_step]
  with_unfolding_all rfl

theorem derivative_install :
    (derivative .eps 2).map observe = .ok ⟨true,1,1,2,2,1,1⟩ := by
  with_unfolding_all rfl

theorem form_install :
    (partialForm 2).toOption.map observe = some ⟨true,1,1,2,2,1,1⟩ := by
  simp only [partialForm,advanceTwoMaps,charge,seed_eq,edge.empty,List.getElem?_cons_zero,form_step]
  with_unfolding_all rfl

theorem hit_before_zero_cap :
    (derivative .null 0).map observe = .ok ⟨true,0,1,1,1,1,1⟩ := by
  with_unfolding_all rfl

theorem structural_collisions :
    let rows := reg.put (reg.put #[] .eps 0) .null 1
    reg.get rows .eps = some 0 ∧ reg.get rows .null = some 1 ∧
      reg.get rows (.star .eps) = none := by
  decide +kernel

theorem transition_both_fields :
    let rows := edge.put (edge.put #[] (1,a) 3) (1,b) 5
    edge.get rows (1,a) = some 3 ∧ edge.get rows (1,b) = some 5 ∧
      edge.get rows (2,a) = none := by
  decide +kernel

theorem derivative_both_fields :
    let key := derivativeKey word dHash
    let rows : Memo MemoKey Reg := [⟨0,(.eps,a),.null⟩]
    key.scan (.eps,a) rows = some .null ∧ key.scan (.eps,b) rows = none ∧
      key.scan (.null,a) rows = none := by
  decide +kernel

def planRows : Memo TermKey Plan := [⟨0,(⟨.eps,.eps⟩,a),.leaf ⟨.eps,.eps⟩⟩]

theorem term_both_fields :
    let key := termKey word tHash
    (key.scan (⟨.eps,.eps⟩,a) planRows).isSome = true ∧
      (key.scan (⟨.eps,.eps⟩,b) planRows).isSome = false ∧
      (key.scan (⟨.null,.null⟩,a) planRows).isSome = false := by
  decide +kernel

theorem wrong_index_rejected :
    let s := (seed .brzozowski reg .eps).store
    let mutant := {pinnedControl with insertValue := .cap}
    reg.get (mutant.run reg.operations s .null 3).2.ids .null = some 3 ∧
      reg.get (pinnedControl.run reg.operations s .null 3).2.ids .null = some 1 := by
  decide +kernel

theorem inclusive_guard_rejected :
    let s := (seed .brzozowski reg .eps).store
    let mutant := {pinnedControl with inclusive := false}
    (mutant.run reg.operations s .null 1).1 = some 1 ∧
      (pinnedControl.run reg.operations s .null 1).1 = none := by
  decide +kernel

abbrev Store := Tables Reg MemoKey Reg

theorem binding_needs_push {s t : Store} (w : Write reg edge dHash 2 s t)
    (changed : t.ids.size ≠ s.ids.size) :
    ∃ key id, s.states[id]? = some key ∧ t.ids = reg.put s.ids key id := by
  cases w with
  | bind _ pushed => exact ⟨_,_,pushed,rfl⟩
  | _ => exact (changed rfl).elim

theorem publishing_needs_target {s t : Store} (w : Write reg edge dHash 2 s t)
    (changed : t.transitions.size ≠ s.transitions.size) :
    ∃ key id pair, reg.get s.ids key = some id ∧
      t.transitions = edge.put s.transitions pair id := by
  cases w with
  | publish _ found => exact ⟨_,_,_,found,rfl⟩
  | _ => exact (changed rfl).elim

def start : Store := tables (seed .brzozowski reg .eps) []
def pushed : Store := {start with states := [.eps,.null]}

theorem binding_before_push_rejected :
    ¬ Write reg edge dHash 2 start {start with ids := reg.put start.ids .null 1} := by
  intro wrong
  obtain ⟨key,id,present,same⟩ := binding_needs_push wrong (by decide +kernel)
  have read := congrArg (fun rows => reg.get rows .null) same
  have missing : reg.get start.ids .null = none := by decide +kernel
  simp only [Key.put_get,ite_true,missing] at read
  split at read
  · cases Option.some.inj read
    change [Reg.eps][1]? = some key at present
    cases present
  · cases read

theorem publishing_before_binding_rejected :
    ¬ Write reg edge dHash 2 pushed
      {pushed with transitions := edge.put pushed.transitions (0,a) 1} := by
  intro wrong
  obtain ⟨key,id,pair,found,same⟩ := publishing_needs_target wrong (by decide +kernel)
  have read := congrArg (fun rows => edge.get rows (0,a)) same
  have missing : edge.get pushed.transitions (0,a) = none := rfl
  simp only [Key.put_get,ite_true,missing] at read
  split at read
  · cases Option.some.inj read
    change reg.get (reg.put #[] .eps 0) key = some 1 at found
    rw [Key.put_get] at found
    split at found
    · cases found
    · cases found
  · cases read

end RegexRel.SourceMatch.Residual.Controls
