import RegexRel.OneReader.LiveRelationAbsent

/-! Both checked witness validators retire the string at the exact field
borrowed from the live report. The observer records the argument passed to
that completed destructor, and the ordinary drop clears the same field. -/
namespace RegexRel.OneReader.LiveRelation
open LiveRelationJournal
open ValueMemory (Frame)

set_option maxRecDepth 18000
set_option maxHeartbeats 3400000
set_option linter.unusedSimpArgs false

inductive Validator where
  | empty | binary

def Validator.name : Validator → String
  | .empty => "validate_empty_witness"
  | .binary => "validate_binary_witness"

def Validator.code : Validator → List Code
  | .empty => RelationValidator.emptyCode
  | .binary => RelationValidator.binaryCode

def Validator.borrowLocal : Validator → Nat
  | .empty => 3
  | .binary => 5

def Validator.retireBlock : Validator → Nat
  | .empty => 13
  | .binary => 18

def Validator.relationPlace (v : Validator) : Loc := ⟨v.borrowLocal,[.deref,.field 1]⟩

def Validator.retireCode (v : Validator) : Code :=
  ⟨[],.drop v.relationPlace (v.retireBlock+1)⟩

theorem Validator.retireCode_exact (v : Validator) :
    v.code[v.retireBlock]? = some v.retireCode := by cases v <;> rfl

theorem Validator.observed (v : Validator) : kind v.name = some .validation := by cases v <;> rfl

private theorem clear_exists (report : Val) (path : List Nat) (old : Val)
    (held : sub report path = some old) : ∃ cleared, put .released report path = some cleared := by
  induction path generalizing report with
  | nil => exact ⟨.released,rfl⟩
  | cons index path ih =>
    cases report <;> try contradiction
    case node label fields =>
      obtain ⟨field,found,held⟩ := Option.bind_eq_some_iff.mp held
      obtain ⟨cleared,clearedField⟩ := ih field held
      exact ⟨.node label (fields.set index cleared),by simp [put,found,clearedField]⟩

theorem Validator.retirement_step (v : Validator) (base : World) (s : Store)
    (owner : Nat) (old : String) (separate : owner ≠ retirementSlot)
    (report : s 1 = .ref owner []) (borrow : s v.borrowLocal = .ref owner [5,0])
    (held : sub (s owner) [5,0,1] = some (.str old))
    (drop : base.call "@drop" [.ref owner [5,0,1],.str old] s = some (.node "()" [],s)) :
    ∃ cleared, put .released (s owner) [5,0,1] = some cleared ∧
      advance (observeWorld v.name base) v.retireCode s =
        some (v.retireBlock+1,(s.set retirementSlot (.node "retired" [.str old])).set owner cleared) := by
  obtain ⟨cleared,clears⟩ := clear_exists (s owner) [5,0,1] (.str old) held
  refine ⟨cleared,clears,?_⟩
  have dst : locate s v.relationPlace = some (owner,[5,0,1]) := by
    simp [Validator.relationPlace,locate,walk,sub,borrow]
  have recorded := successfulOutside v.observed drop
  rw [record_retirement s s owner old report] at recorded
  have h : (s.set retirementSlot (.node "retired" [.str old])) owner = s owner := by
    simp [Store.set,separate]
  simp [advance,Validator.retireCode,assignAll,End.next,dropArgs,finishDrop,dst,held,recorded,h,clears]

theorem Validator.retirement_run (v : Validator) (base : World) (s : Store)
    (owner gas : Nat) (old : String) (separate : owner ≠ retirementSlot)
    (report : s 1 = .ref owner []) (borrow : s v.borrowLocal = .ref owner [5,0])
    (held : sub (s owner) [5,0,1] = some (.str old))
    (drop : base.call "@drop" [.ref owner [5,0,1],.str old] s = some (.node "()" [],s)) :
    ∃ cleared, put .released (s owner) [5,0,1] = some cleared ∧
      run (observeWorld v.name base) v.code (gas+1) v.retireBlock s =
        run (observeWorld v.name base) v.code gas (v.retireBlock+1)
          ((s.set retirementSlot (.node "retired" [.str old])).set owner cleared) := by
  obtain ⟨cleared,clears,stepped⟩ := v.retirement_step base s owner old separate report borrow held drop
  change (End.drop v.relationPlace (v.retireBlock+1)).next (observeWorld v.name base) s = _ at stepped
  exact ⟨cleared,clears,by simp [run,v.retireCode_exact,Validator.retireCode,assignAll,stepped]⟩

theorem Validator.retired_return (v : Validator) (f : Frame) (s final caller : Store) (result : Val)
    (old : String) (ordinary : f.finish final = some (result,caller))
    (recorded : final retirementSlot = .node "retired" [.str old]) :
    (observeFrame v.name s f).finish final = some (result,caller.set validationJournalSlot
      (.node "retired" [.str old,caller validationJournalSlot])) := by
  rw [observeFrame_finish v.observed,ordinary,Option.map_some]
  change some (result,finishStore .validation final caller) = _
  rw [return_retirement final caller old recorded]

end RegexRel.OneReader.LiveRelation
