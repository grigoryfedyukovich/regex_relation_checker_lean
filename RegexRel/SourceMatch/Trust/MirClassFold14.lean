module

public import RegexRel.SourceMatch.Trust.MirSetTransfer14
public import RegexRel.SourceMatch.Trust.ClassSetBridge13

/-! The class accumulation loop consumes actual typed union returns.
The input owner and the operand owner are retired after each union.
A single bound on the total supplied interval count discharges all
intermediate 64-bit length checks; there is no independent bound for
each iteration. The parser lowering that supplies the items is separate. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirClassFold14

open MirNormalization14 (WordInterval Vector project)
open MirBorrow14 (fresh borrow push handle)
open RustCharsetNormalize (pushMerged)
open RegexSourceLanguage (ClassItem)

theorem push_length (maximum : Nat) (acc : List Interval) (i : Interval) :
    (pushMerged maximum acc i).length ≤ acc.length+1 := by
  cases acc with
  | nil => simp [pushMerged]
  | cons last rest =>
    by_cases touch : i.lo ≤ RustCharsetNormalize.saturatingSuccessor maximum last.hi <;>
      simp [pushMerged,touch]

theorem fold_length (maximum : Nat) (acc todo : List Interval) :
    (todo.foldl (pushMerged maximum) acc).length ≤ acc.length+todo.length := by
  induction todo generalizing acc with
  | nil => simp
  | cons i rest ih =>
    have step := ih (pushMerged maximum acc i)
    have bound := push_length maximum acc i
    simp only [List.foldl_cons,List.length_cons]
    omega

theorem union_length (maximum : Nat) (xs ys : List Interval) :
    (RustCharsetUnion.union maximum xs ys).length ≤ xs.length+ys.length := by
  have h := fold_length maximum [] (RustCharsetUnion.selected xs ys)
  have length := (RustCharsetUnion.selected_perm xs ys).length_eq
  simpa [RustCharsetUnion.union,length] using h

abbrev Items := List (ClassItem × List WordInterval)
def projectItems (items : Items) : List (ClassItem × List Interval) :=
  items.map (fun item => (item.1,item.2.map project))

def count : Items → Nat
  | [] => 0
  | item::rest => item.2.length + count rest

structure Step where
  leftDead : Vector
  rightDead : Vector
  output : Vector
  value : List WordInterval

def step (p : ClassCompilation.Program) (owner : Nat) (acc : List WordInterval)
    (item : ClassItem) (values : List WordInterval) : Option Step := do
  let (callee,isRange) := ClassCompilation.frame p item
  guard (callee.owned isRange)
  let (l,left) ← borrow (fresh owner acc) .shared
  let (r,right) ← borrow (fresh (owner+1) values) .shared
  let result ← MirUnion14.body left right l r
  let deadL ← MirAlphabet14.dropTemporary left l
  let deadR ← MirAlphabet14.dropTemporary right r
  return ⟨deadL,deadR,result.output,result.value⟩

theorem step_exact {mir : String} (p : ClassCompilation.Image mir) (owner : Nat)
    (acc : List WordInterval) (item : ClassItem) (values : List WordInterval)
    (width : acc.length+values.length < 2^64) :
    ∃ result, step p.program owner acc item values = some result ∧
      result.leftDead.contents = none ∧ result.rightDead.contents = none ∧ result.output.contents = none ∧
      result.value.map project = RustCharsetUnion.union RustCharsetPrimitives.u32Max (acc.map project) (values.map project) ∧
      result.value.length ≤ acc.length+values.length := by
  let left := fresh owner acc
  let right := fresh (owner+1) values
  obtain ⟨receipt,ran,dead,projected⟩ := MirUnion14.body_exact
    (push left .shared) (push right .shared) (handle left .shared) (handle right .shared)
    acc values (MirAlphabet14.read_fresh _ _) (MirAlphabet14.read_fresh _ _) width
  let deadL : Vector := {left with next := 1, epoch := 1, contents := none}
  let deadR : Vector := {right with next := 1, epoch := 1, contents := none}
  refine ⟨⟨deadL,deadR,receipt.output,receipt.value⟩,?_,rfl,rfl,dead,projected,?_⟩
  · rw [p.expected]
    have owned := show (ClassCompilation.frame ClassCompilation.canonical item).1.owned
        (ClassCompilation.frame ClassCompilation.canonical item).2 = true by cases item <;> rfl
    unfold step
    simp only [owned,guard,if_true,Bind.bind,Option.bind_some]
    rw [show borrow left .shared = some (handle left .shared,push left .shared) from MirBorrow14.borrow_fresh _ _ _]
    simp only [Option.bind_some]
    rw [show borrow right .shared = some (handle right .shared,push right .shared) from MirBorrow14.borrow_fresh _ _ _]
    simp only [Option.bind_some]
    rw [ran,MirAlphabet14.drop_exact,MirAlphabet14.drop_exact]
    rfl
  · have len := union_length RustCharsetPrimitives.u32Max (acc.map project) (values.map project)
    rw [← projected] at len
    simpa using len

structure Run where
  value : List WordInterval
  steps : List Step

def run (p : ClassCompilation.Program) : Nat → List WordInterval → Items → Option Run
  | _,acc,[] => some ⟨acc,[]⟩
  | owner,acc,(item,values)::rest => do
    let current ← step p owner acc item values
    let next ← run p (owner+3) current.value rest
    return ⟨next.value,current::next.steps⟩

theorem run_exact {mir : String} (p : ClassCompilation.Image mir) (code : CharsetAdmission12.Program)
    (owner : Nat) (acc : List WordInterval) (items : Items)
    (width : acc.length+count items < 2^64) :
    ∃ result, run p.program owner acc items = some result ∧
      (∀ step ∈ result.steps, step.leftDead.contents = none ∧ step.rightDead.contents = none ∧ step.output.contents = none) ∧
      ClassSetBridge13.accumulate p.program code (acc.map project) (projectItems items) = some (.ok (result.value.map project)) ∧
      result.value.length ≤ acc.length+count items := by
  induction items generalizing owner acc with
  | nil => exact ⟨⟨acc,[]⟩,rfl,by simp,rfl,by simp [count]⟩
  | cons head rest ih =>
    obtain ⟨item,values⟩ := head
    have firstWidth : acc.length+values.length < 2^64 := by
      simp only [count] at width
      omega
    obtain ⟨current,ran,deadL,deadR,deadOut,projected,len⟩ := step_exact p owner acc item values firstWidth
    have remaining : current.value.length+count rest < 2^64 := by
      simp only [count] at width
      omega
    obtain ⟨next,ranRest,allDead,projection,finalLen⟩ := ih (owner+3) current.value remaining
    refine ⟨⟨next.value,current::next.steps⟩,?_,?_,?_,?_⟩
    · rw [run,ran]
      change (run p.program (owner+3) current.value rest).bind _ = _
      rw [ranRest]
      rfl
    · intro x member
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨deadL,deadR,deadOut⟩
      · exact allDead x tail
    · rw [projectItems,List.map_cons,ClassSetBridge13.accumulate,code.union_exact]
      have owns := show ((ClassCompilation.frame p.program item).1.owned
          (ClassCompilation.frame p.program item).2) = true by rw [p.expected]; cases item <;> rfl
      have union : MatchRelA3Charset.pinnedUnion.run (acc.map project) (values.map project) =
          .ok (RustCharsetUnion.union RustCharsetPrimitives.u32Max (acc.map project) (values.map project)) :=
        MatchRelA3Charset.pinned_union_exact _ _ (by simpa using firstWidth)
      simp only [owns,guard,if_true,Bind.bind,Option.bind_some,union,← projected]
      exact projection
    · simp only [count]
      omega

end RegexRel.SourceMatch.Trust.MirClassFold14
