module

public import RegexRel.SourceMatch.Trust.MirClassPublish14

/-! Eliminate the total supplied interval-count premise at the class
boundary. The actual accumulated vector remains normalized and bounded
after each typed union. Each normalized vector has at most 2^32 distinct
low endpoints; hence the next union and final publication fit usize
independently of how many class items have already been processed. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirClassFoldBound14

open MirNormalization14 (WordInterval project)
open MirClassFold14 (Items count projectItems)
open RustCharsetNormalize (Bounded)
open RustIntervals (Normalized)
open RustCharsetPrimitives (u32Max)

def Ready (xs : List WordInterval) : Prop := Bounded u32Max (xs.map project) ∧ Normalized (xs.map project)

theorem count_bound (xs : List WordInterval) (ready : Ready xs) : xs.length ≤ 2^32 := by
  have bound := MatchRelA3Charset.normalized_interval_count _ ready.1 ready.2
  simpa using bound

theorem width (xs ys : List WordInterval) (left : Ready xs) (right : Ready ys) :
    xs.length+ys.length < 2^64 := by
  have l := count_bound xs left
  have r := count_bound ys right
  omega

theorem run_exact {mir : String} (p : ClassCompilation.Image mir) (code : CharsetAdmission12.Program)
    (owner : Nat) (acc : List WordInterval) (items : Items)
    (ready : Ready acc) (incoming : ∀ item ∈ items, Ready item.2) :
    ∃ result, MirClassFold14.run p.program owner acc items = some result ∧
      (∀ step ∈ result.steps, step.leftDead.contents = none ∧ step.rightDead.contents = none ∧ step.output.contents = none) ∧
      ClassSetBridge13.accumulate p.program code (acc.map project) (projectItems items) =
        some (.ok (result.value.map project)) ∧ Ready result.value := by
  induction items generalizing owner acc with
  | nil => exact ⟨⟨acc,[]⟩,rfl,by simp,rfl,ready⟩
  | cons head rest ih =>
    obtain ⟨item,values⟩ := head
    have right := incoming (item,values) (by simp)
    have fits := width acc values ready right
    obtain ⟨current,ran,deadL,deadR,deadOut,projected,_⟩ :=
      MirClassFold14.step_exact p owner acc item values fits
    obtain ⟨bound,normal,_,_,_,_⟩ := RustCharsetUnion.union_contract u32Max
      (acc.map project) (values.map project) ready.1 right.1 ready.2 right.2
    have readyNext : Ready current.value := by rw [Ready,projected]; exact ⟨bound,normal⟩
    obtain ⟨next,ranNext,allDead,exactNext,finalReady⟩ := ih (owner+3) current.value readyNext
      (fun x member => incoming x (List.mem_cons_of_mem _ member))
    refine ⟨⟨next.value,current::next.steps⟩,?_,?_,?_,finalReady⟩
    · rw [MirClassFold14.run,ran]
      change (MirClassFold14.run p.program (owner+3) current.value rest).bind _ = _
      rw [ranNext]
      rfl
    · intro x member
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨deadL,deadR,deadOut⟩
      · exact allDead x tail
    · rw [projectItems,List.map_cons,ClassSetBridge13.accumulate,code.union_exact]
      have owns := show ((ClassCompilation.frame p.program item).1.owned
          (ClassCompilation.frame p.program item).2) = true by rw [p.expected]; cases item <;> rfl
      have union : MatchRelA3Charset.pinnedUnion.run (acc.map project) (values.map project) =
          .ok (RustCharsetUnion.union u32Max (acc.map project) (values.map project)) :=
        MatchRelA3Charset.pinned_union_exact _ _ (by simpa using fits)
      simp only [owns,guard,if_true,Bind.bind,Option.bind_some,union,← projected]
      exact exactNext

theorem execute_exact {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (owner : Nat) (mode : Alphabet) (invert : Bool) (items : Items)
    (incoming : ∀ item ∈ items, Ready item.2) :
    ∃ result, MirClassPublish14.execute sets.norm.classes.program owner mode invert items = some result ∧
      (∀ step ∈ result.folded.steps, step.leftDead.contents = none ∧ step.rightDead.contents = none ∧ step.output.contents = none) ∧
      result.published.accumulator.contents = none ∧ result.published.universeDead.contents = none ∧ result.published.output.contents = none ∧
      ClassSetBridge13.execute sets code mode invert (projectItems items) =
        some (.ok (result.published.value.map project)) := by
  have empty : Ready [] := by simp [Ready,Bounded,Normalized,RustIntervals.WellFormed]
  obtain ⟨folded,ran,dead,projected,ready⟩ := run_exact sets.norm.classes code owner [] items empty incoming
  have count := count_bound folded.value ready
  have bound : folded.value.length < 2^64 := by omega
  obtain ⟨published,ranP,deadA,deadU,deadO,exactP⟩ :=
    MirClassPublish14.transfer sets code (owner+3*items.length) mode invert folded.value bound
  refine ⟨⟨folded,published⟩,?_,dead,deadA,deadU,deadO,?_⟩
  · rw [MirClassPublish14.execute,ran]
    change (MirClassPublish14.publish sets.norm.classes.program (owner+3*items.length) mode invert folded.value).bind _ = _
    rw [ranP]
    rfl
  · have init : sets.norm.classes.program.init = 9 ∧ sets.norm.classes.program.initEdge = 10 := by
      rw [sets.norm.classes.expected]
      exact ⟨rfl,rfl⟩
    unfold ClassSetBridge13.execute
    simp only [init,guard,if_true,Bind.bind,Option.bind_some,Bool.and_true,beq_self_eq_true]
    rw [show ([] : List Interval) = ([] : List WordInterval).map project from rfl,projected]
    change (ClassSetBridge13.publish sets code mode invert (folded.value.map project)).map
      (Except.mapError MatchRelA3Charset.ClassFault.finish) = _
    rw [exactP]
    rfl

end RegexRel.SourceMatch.Trust.MirClassFoldBound14
