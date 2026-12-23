module
public import RegexRel.SourceMatch.Trust.NestedLedger
public import RegexRel.SourceMatch.Trust.ClassFrames
public import RegexRel.SourceMatch.Trust.ClassFramesInventory

/-! Accounting for class failure, replacement and publication. The
induction applies to arbitrary union gates, including a gate that stops
before the first replacement. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedLedger
open ParserReleases (canonical)
open ClassFramesCore (Scan Pending walk replace merge)
open ClassFramesInventory (FailureSite)
open ClassUnionStorage (Buffer)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
variable {mir : String}
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def scan_valid (out : Option Scan) : Prop := ∀ r, out = some r → Aligned r.trace

private theorem empty_scan (ending : ClassFramesCore.Ending) :
    scan_valid (some (Scan.empty ending)) := by
  intro r found
  cases found
  exact .empty

private theorem scan_bind (out : Option α) (f : α → Option Scan)
    (h : ∀ a, scan_valid (f a)) : scan_valid (out >>= f) := by
  cases out with
  | none => intro r found; contradiction
  | some a => exact h a

private theorem failure_scan (start pc count : Nat) (acc : Buffer) (issue : ClassEntry.Issue)
    (owned : ClassEntry.Owned) (ds : List (Nat × Nat)) (ok : FailureSite pc owned ds) :
    scan_valid (ClassFramesCore.refusedFailure canonical start pc count acc issue owned) := by
  rw [ClassFramesInventory.failure _ _ _ _ _ _ _ ok]
  intro r found
  cases found
  cases ok <;> exact Aligned.row rfl rfl (by simp)

private theorem replaced (start count : Nat) (req : Pending) (next : Buffer)
    (m : ClassEntry.Member) (site : ClassEntry.Reached (.commit m)) :
    ∃ history, replace canonical start count req m next = some (next,history) ∧ Aligned history := by
  cases site
  · exact ⟨_,ClassFramesInventory.replace_unit _ _ _ _ _ _ _,Aligned.row rfl rfl (by simp)⟩
  · exact ⟨_,ClassFramesInventory.replace_range _ _ _ _ _ _ _ _ _ _,Aligned.row rfl rfl (by simp)⟩

theorem class_walk (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (gate : Pending → Bool) (start fuel : Nat) (seen : Bool)
    (i count : Nat) (acc : Buffer) :
    scan_valid (walk canonical im a policy s gate start fuel seen i count acc) := by
  induction fuel generalizing seen i count acc with
  | zero => exact empty_scan _
  | succ n ih =>
    let esc := im.norm.classes.sh.esc
    have head : im.norm.classes.sh.esc.cls.program.headPeek = 15 := by
      rw [im.norm.classes.sh.esc.cls.expected]
      rfl
    rw [walk]
    simp only [head,ite_true]
    split
    · exact failure_scan _ _ _ _ _ _ _ .eof
    · split
      · split <;> exact empty_scan _
      · exact empty_scan _
    · have site := ClassEntry.select_reached im.norm.classes.sh.esc policy s seen i
      cases selected : ClassEntry.select im.norm.classes.sh.esc policy s seen i with
      | error pc issue owned =>
        rw [selected] at site
        obtain ⟨ds,valid⟩ := ClassFramesInventory.failure_reached issue pc owned site
        exact failure_scan _ _ _ _ _ _ _ valid
      | commit m =>
        rw [selected] at site
        dsimp only
        split
        · intro r found; contradiction
        · rename_i tok rows lowered
          split
          · apply scan_bind
            intro merged
            obtain ⟨log,ran,valid⟩ := replaced start count
              (ClassFramesCore.pending i tok acc rows) merged m site
            simp only [ran,Bind.bind,Option.bind_some]
            intro r found
            obtain ⟨rest,inner,last⟩ := Option.bind_eq_some_iff.mp found
            cases (Option.some.inj last).symm
            exact .join valid (ih _ _ _ _ rest inner)
          · exact empty_scan _
    · exact empty_scan _

theorem class_scan (im : CharsetMatch.Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (gate : Pending → Bool) (i : Nat) (inv : Bool) (out : Scan)
    (ran : ClassFrames.scan canonical im a p s gate i = some (inv,out)) : Aligned out.trace := by
  unfold ClassFrames.scan at ran
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp ran
  split at step
  · cases step; exact .empty
  · obtain ⟨r,read,last⟩ := Option.bind_eq_some_iff.mp step
    cases (Option.some.inj last).symm
    exact class_walk _ _ _ _ _ _ _ _ _ _ _ _ read

theorem class_run (cl : ClassCleanup.Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    Valid (ClassFrames.run canonical cl a p s i) := by
  unfold ClassFrames.run
  rcases read : ClassFrames.scan canonical cl.base a p s ClassLoopFrames.always i with _|⟨inv,out⟩
  · exact vacant
  · have valid := class_scan _ _ _ _ _ _ _ _ read
    dsimp only [Bind.bind,Option.bind_some]
    cases out.ending with
    | error e f => exact recorded valid
    | refused req => exact vacant
    | closed stop count acc =>
      apply valid_before valid
      unfold ClassFrames.finish
      split
      · unfold ClassFrames.closeTree
        apply valid_bind
        intro tree
        exact recorded (Aligned.row rfl rfl (by simp))
      · exact vacant
end RegexRel.SourceMatch.Trust.NestedLedger
