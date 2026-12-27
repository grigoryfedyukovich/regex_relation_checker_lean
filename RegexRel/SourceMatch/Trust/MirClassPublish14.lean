module

public import RegexRel.SourceMatch.Trust.MirClassFold14

/-! The class finish switch now invokes the typed complement or clipping
body on the actual accumulated interval vector. The old accumulator and
temporary universe are retired before the projected result escapes. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirClassPublish14

open MirNormalization14 (WordInterval Vector project)
open MirBorrow14 (fresh borrow push handle)

structure Receipt where
  accumulator : Vector
  universeDead : Vector
  output : Vector
  value : List WordInterval

def applyAction (action : MatchRelA3Charset.ClassAction) (owner : Nat)
    (mode : Alphabet) (xs : List WordInterval) : Option Receipt := do
  let (r,root) ← borrow (fresh owner xs) .shared
  let result ← match action with
    | .complement => MirAlphabet14.complement root r mode
    | .clip => MirAlphabet14.clipped root r mode
  let dead ← MirAlphabet14.dropTemporary root r
  return ⟨dead,result.universeOwner,result.resultOwner,result.value⟩

def publish (p : ClassCompilation.Program) (owner : Nat) (mode : Alphabet) (invert : Bool)
    (xs : List WordInterval) : Option Receipt := do
  let target ← Parser.branchTarget p.finishTest (if invert then "otherwise" else "0")
  let (_,op) ← p.publish.find? (·.1 == target)
  guard op.live
  applyAction op.action owner mode xs

theorem action_exact (owner : Nat) (mode : Alphabet) (xs : List WordInterval) (invert : Bool)
    (width : xs.length < 2^64) :
    ∃ receipt, applyAction (if invert then .complement else .clip) owner mode xs = some receipt ∧
      receipt.accumulator.contents = none ∧ receipt.universeDead.contents = none ∧ receipt.output.contents = none ∧
      receipt.value.map project = if invert then RustCharsetAlphabet.complement mode (xs.map project)
        else RustCharsetAlphabet.clipped mode (xs.map project) := by
  let root := fresh owner xs
  let dead : Vector := {root with next := 1,epoch := 1,contents := none}
  cases invert
  · obtain ⟨result,ran,deadU,deadO,projected⟩ := MirAlphabet14.clipped_exact
      (push root .shared) (handle root .shared) mode xs (MirAlphabet14.read_fresh _ _) width
    refine ⟨⟨dead,result.universeOwner,result.resultOwner,result.value⟩,?_,rfl,deadU,deadO,projected⟩
    unfold applyAction
    rw [show borrow root .shared = some (handle root .shared,push root .shared) from MirBorrow14.borrow_fresh _ _ _]
    simp only [Bind.bind,Option.bind_some,Bool.false_eq_true,if_false]
    rw [ran]
    simp only [Option.bind_some]
    rw [MirAlphabet14.drop_exact]
    rfl
  · obtain ⟨result,ran,deadU,deadO,projected⟩ := MirAlphabet14.complement_exact
      (push root .shared) (handle root .shared) mode xs (MirAlphabet14.read_fresh _ _)
    refine ⟨⟨dead,result.universeOwner,result.resultOwner,result.value⟩,?_,rfl,deadU,deadO,projected⟩
    unfold applyAction
    rw [show borrow root .shared = some (handle root .shared,push root .shared) from MirBorrow14.borrow_fresh _ _ _]
    simp only [Bind.bind,Option.bind_some,if_true]
    rw [ran]
    simp only [Option.bind_some]
    rw [MirAlphabet14.drop_exact]
    rfl

theorem publish_action {mir : String} (p : ClassCompilation.Image mir) (owner : Nat)
    (mode : Alphabet) (invert : Bool) (xs : List WordInterval) :
    publish p.program owner mode invert xs =
      applyAction (if invert then .complement else .clip) owner mode xs := by
  rw [p.expected]
  cases invert <;> rfl

theorem transfer {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (owner : Nat) (mode : Alphabet) (invert : Bool) (xs : List WordInterval)
    (width : xs.length < 2^64) :
    ∃ receipt, publish sets.norm.classes.program owner mode invert xs = some receipt ∧
      receipt.accumulator.contents = none ∧ receipt.universeDead.contents = none ∧ receipt.output.contents = none ∧
      ClassSetBridge13.publish sets code mode invert (xs.map project) = some (.ok (receipt.value.map project)) := by
  obtain ⟨receipt,ran,deadA,deadU,deadO,projected⟩ := action_exact owner mode xs invert width
  refine ⟨receipt,?_,deadA,deadU,deadO,?_⟩
  · rw [publish_action sets.norm.classes,ran]
  · rw [ClassSetBridge13.publish_exact,CharsetMatch.publish_captured,projected]
    cases invert
    · simp [MatchRelA3Charset.captured_clip_exact mode (xs.map project) (by simpa using width)]
    · simp [MatchRelA3Charset.captured_complement_exact]

structure Run where
  folded : MirClassFold14.Run
  published : Receipt

def execute (p : ClassCompilation.Program) (owner : Nat) (mode : Alphabet) (invert : Bool)
    (items : MirClassFold14.Items) : Option Run := do
  let folded ← MirClassFold14.run p owner [] items
  let published ← publish p (owner+3*items.length) mode invert folded.value
  return ⟨folded,published⟩

theorem execute_exact {mir : String} (sets : CharsetMatch.Image mir) (code : CharsetAdmission12.Program)
    (owner : Nat) (mode : Alphabet) (invert : Bool) (items : MirClassFold14.Items)
    (width : MirClassFold14.count items < 2^64) :
    ∃ result, execute sets.norm.classes.program owner mode invert items = some result ∧
      (∀ step ∈ result.folded.steps, step.leftDead.contents = none ∧ step.rightDead.contents = none ∧ step.output.contents = none) ∧
      result.published.accumulator.contents = none ∧ result.published.universeDead.contents = none ∧ result.published.output.contents = none ∧
      ClassSetBridge13.execute sets code mode invert (MirClassFold14.projectItems items) =
        some (.ok (result.published.value.map project)) := by
  obtain ⟨folded,ran,dead,projected,len⟩ :=
    MirClassFold14.run_exact sets.norm.classes code owner [] items (by simpa using width)
  have bound : folded.value.length < 2^64 := by simp only [List.length_nil,Nat.zero_add] at len; omega
  obtain ⟨published,ranP,deadA,deadU,deadO,exactP⟩ :=
    transfer sets code (owner+3*items.length) mode invert folded.value bound
  refine ⟨⟨folded,published⟩,?_,dead,deadA,deadU,deadO,?_⟩
  · rw [execute,ran]
    change (publish sets.norm.classes.program (owner+3*items.length) mode invert folded.value).bind _ = _
    rw [ranP]
    rfl
  · have init : sets.norm.classes.program.init = 9 ∧ sets.norm.classes.program.initEdge = 10 := by
      rw [sets.norm.classes.expected]
      exact ⟨rfl,rfl⟩
    unfold ClassSetBridge13.execute
    simp only [init,guard,if_true,Bind.bind,Option.bind_some,Bool.and_true,beq_self_eq_true]
    rw [show ([] : List Interval) = ([] : List WordInterval).map project from rfl,projected]
    change (ClassSetBridge13.publish sets code mode invert (folded.value.map project)).map (Except.mapError MatchRelA3Charset.ClassFault.finish) = _
    rw [exactP]
    rfl

end RegexRel.SourceMatch.Trust.MirClassPublish14
