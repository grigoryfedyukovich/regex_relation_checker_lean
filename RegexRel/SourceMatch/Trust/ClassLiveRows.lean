module

public import RegexRel.SourceMatch.Trust.ClassLiveSlots
public import RegexRel.SourceMatch.Trust.ClassFrames

/-! Each committed member contributes its actual union frame to the
meter. A later scanner error preserves all completed meter entries. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLiveRows

open ClassFramesCore (Scan Ending walk pending merge replace)
open ClassLoopFrames (always)
open ClassUnionStorage (Buffer ready)
open ClassUnionBudget (makeFrame)
open MatchRelB2MirEndpoint (Address)
open NestedParserStorage (ceiling)
open RegexSourceLanguage (Policy)

theorem select_typed (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (seen : Bool) (i : Nat) (member : ClassEntry.Member)
    (read : ClassEntry.select im policy s seen i = .commit member) :
    ClassScannerStorage.Typed policy member.entry :=
  ClassEntry.select_typed im policy s seen i member read

def retains (final : Buffer) : Ending → Prop
  | .closed _ _ acc => final = acc
  | _ => True

private theorem error_scan (prog : ParserReleases.Program) (start pc count : Nat)
    (acc : Buffer) (issue : ClassEntry.Issue) (owned : ClassEntry.Owned) (full : Scan)
    (ran : ClassFramesCore.refusedFailure prog start pc count acc issue owned = some full) :
    full.members = [] ∧ full.unions = [] ∧ retains acc full.ending := by
  unfold ClassFramesCore.refusedFailure at ran
  dsimp only at ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · cases Option.some.inj ran
    exact ⟨rfl,rfl,trivial⟩
  · contradiction

theorem walk_meters (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (start fuel : Nat) (seen : Bool) (i count : Nat) (acc : Buffer)
    (out : Scan) (shape : ready acc.rows) (capacity : acc.capacity ≤ 2^33)
    (ran : walk ParserReleases.canonical im.base.base a policy s always start fuel seen i count acc = some out) :
    ∃ final,
      ClassUnionBudget.meter (ClassUnionBudget.step im a policy (ceiling-1)) acc out.members =
        ⟨out.unions.map (·.frame),final,.ok ()⟩ ∧
      retains final out.ending := by
  let esc := im.base.base.norm.classes.sh.esc
  induction fuel generalizing seen i count acc out with
  | zero =>
    rw [walk] at ran
    cases Option.some.inj ran
    exact ⟨acc,rfl,trivial⟩
  | succ n ih =>
    rw [walk] at ran
    dsimp only at ran
    have head : im.base.base.norm.classes.sh.esc.cls.program.headPeek = 15 := by rw [im.base.base.norm.classes.sh.esc.cls.expected]; rfl
    have bump : im.base.base.norm.classes.sh.esc.cls.program.closeBump = 20 := by rw [im.base.base.norm.classes.sh.esc.cls.expected]; rfl
    simp only [head,ite_true,ClassRoute.controls_exact,ClassRoute.peek_exact] at ran
    cases peeked : RustParserStream.peek s.state.input i with
    | none =>
      rw [peeked] at ran
      obtain ⟨members,unions,retained⟩ := error_scan _ _ _ _ _ _ _ _ ran
      exact ⟨acc,by rw [members,unions]; rfl,retained⟩
    | some entry =>
      rw [peeked,ClassLoop.head_present] at ran
      by_cases closed : (seen && entry.character == ']') = true
      · rw [ite_eq_left closed,ClassRoute.take_exact,peeked] at ran
        simp only [bump,ite_true] at ran
        cases Option.some.inj ran
        exact ⟨acc,rfl,rfl⟩
      · rw [ite_eq_right closed] at ran
        cases got : ClassEntry.select esc policy s seen i with
        | error pc issue owned =>
          rw [got] at ran
          obtain ⟨members,unions,retained⟩ := error_scan _ _ _ _ _ _ _ _ ran
          exact ⟨acc,by rw [members,unions]; rfl,retained⟩
        | commit m =>
          have reached := ClassEntry.select_reached esc policy s seen i
          rw [got] at reached ran
          have typed := select_typed esc policy s seen i m got
          obtain ⟨incoming,lowered,fresh⟩ := ClassScannerStorage.lower_typed im.base.base a policy m.entry typed
          let frame := makeFrame m.entry.1 acc incoming
          let req := pending i m.entry.1 acc incoming
          have merged := ClassFramesRows.merge_rows im.base.base i m.entry.1 acc incoming shape fresh
          obtain ⟨history,replaced,_,_,_⟩ :=
            ClassFramesInventory.replacement start count req frame.after m reached
          dsimp only [req,frame] at replaced
          simp only [lowered,always,ite_true,merged,replaced,Bind.bind,Option.bind_some,Pure.pure] at ran
          obtain ⟨rest,walked,equal⟩ := Option.bind_eq_some_iff.mp ran
          cases Option.some.inj equal
          have bounds := ClassLiveSlots.frame_fits m.entry.1 acc incoming shape fresh capacity
          obtain ⟨final,meter,retained⟩ := ih true m.next (count+1) frame.after rest
            (ClassUnionStorage.union_ready shape fresh) bounds.1 walked
          refine ⟨final,?_,retained⟩
          have fits := ClassUnionBudget.slot_layout acc m.entry.1 incoming shape fresh
          have noLayout : ¬ 2^63 ≤ frame.after.bytes := Nat.not_le.mpr fits.2.2.1
          have noOverlap : ¬ ceiling-1 < frame.liveBytes := Nat.not_lt.mpr bounds.2
          have admitted : ClassUnionBudget.step im a policy (ceiling-1) acc m.entry = .ok frame := by
            simp only [ClassUnionBudget.step,ClassUnionBudget.prepare,lowered,Except.mapError,Bind.bind,
              Except.bind,Pure.pure,Except.pure,show makeFrame m.entry.1 acc incoming = frame from rfl]
            rw [ite_eq_right noLayout,ite_eq_right noOverlap]
          change ClassUnionBudget.meter (ClassUnionBudget.step im a policy (ceiling-1)) acc
            (m.entry :: rest.members) = ⟨frame :: rest.unions.map (·.frame),final,.ok ()⟩
          rw [ClassUnionBudget.meter,admitted]
          exact congrArg (fun (tail : ClassUnionBudget.Meter) =>
            (⟨frame :: tail.accepted,tail.retained,tail.result⟩ : ClassUnionBudget.Meter)) meter

end RegexRel.SourceMatch.Trust.ClassLiveRows
