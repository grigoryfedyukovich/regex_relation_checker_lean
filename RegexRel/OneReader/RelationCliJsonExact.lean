import RegexRel.OneReader.RelationCliJsonPatches

/-! The 22 actual successful JSON caller transitions, with live serde
draft, clock, typed refresh, two checked byte-edit calls, publication,
and original String drop. -/
namespace RegexRel.OneReader.RelationCliJson
open RelationCli (runnerBody runnerCode)
open MatchWorkerBoundary (runUntil)
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

def s106 (s : Store) (text : String) : Store :=
  s |>.set 169 (.ref 138 []) |>.set 168 (.node "," [.ref 138 []]) |>.set 211 (.ref 138 []) |>.set 171 (.node "Display" [.str text])
def s107 (s : Store) (text : String) : Store :=
  s |>.set 170 (.node "[]" [.node "Display" [.str text]]) |>.set 172 (.str lineFmt) |>.set 173 (.ref 170 []) |>.set 167 (.node "Arguments" [.str (text ++ "\n")])
def s108 (s : Store) (text : String) : Store := (s.set stdoutSlot (.str (text ++ "\n"))).set 166 unitVal
def published (s : Store) (text : String) : Store :=
  RelationCliExit.retireOne (s108 (s107 (s106 s text) text) text) 138

theorem publish_exact (cli img : Array String) (svc : Services) (s : Store) (old new prior total : Nat)
    (mid final : String) :
    runUntil (world cli img svc) runnerCode 125 6 104 (afterPatch s old new prior total mid final) =
      some (published (afterPatch s old new prior total mid final) final) := by
  let w := world cli img svc
  let k104 := afterPatch s old new prior total mid final
  let k106 := s106 k104 final
  let k107 := s107 k106 final
  let k108 := s108 k107 final
  have m104 : advance w runnerCode[104] k104 = some (106,k106) := rfl
  rw [until_step (code:=runnerCode) (p:=104) (fuel:=5) (by decide) rfl m104]
  have m106 : advance w runnerCode[106] k106 = some (107,k107) := rfl
  rw [until_step (code:=runnerCode) (p:=106) (fuel:=4) (by decide) rfl m106]
  have m107 : advance w runnerCode[107] k107 = some (108,k108) := rfl
  rw [until_step (code:=runnerCode) (p:=107) (fuel:=3) (by decide) rfl m107]
  have m108 : advance w runnerCode[108] k108 = some (125,RelationCliExit.retireOne k108 138) := rfl
  rw [until_step (code:=runnerCode) (p:=108) (fuel:=2) (by decide) rfl m108]
  rfl

def finalFrame (s : Store) (r : Shell) (a b c d e old prior : Nat) (draft mid final : String) (svc : Services) : Store :=
  published (afterPatch (s97 (afterClock s r a b c d e old prior draft svc) r a b c d e svc)
    old (rendering svc) prior (Refresh.total a b c d e (rendering svc)) mid final) final

theorem exact {cli img : Array String} (svc : Services) (s : Store) (r : Shell)
    (a b c d e old prior : Nat) (draft mid final : String)
    (runner : runnerBody.check cli = true)
    (report : s 102 = ok (r.packet (beforeTime a b c d e old prior)))
    (json : sub (s 1) [6] = some (.bool true))
    (serialized : svc.serialize (r.packet (beforeTime a b c d e old prior)) = some draft)
    (ordered : svc.start ≤ svc.finish)
    (layout : BaseReport.refreshLayout img = true) (capture : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (totalFit : Refresh.total a b c d e (rendering svc) < 2^128)
    (gate : RelationCliPatch.check cli = true)
    (first : PatchInput draft "rendering_ms" old (rendering svc) mid)
    (second : PatchInput mid "total_ms" prior (Refresh.total a b c d e (rendering svc)) final) :
    render cli img svc s = some (finalFrame s r a b c d e old prior draft mid final svc) := by
  simp only [render,runner,guard,ite_true,ReportHelpers.CheckedBody.compiled runner,Bind.bind,Option.bind_some]
  change runUntil (world cli img svc) runnerCode 125 24 83 s = _
  rw [prelude_exact cli img svc s _ report json]
  change runUntil (world cli img svc) runnerCode 125 20 88 (s88 s r a b c d e old prior) = _
  rw [clock_exact cli img svc s r a b c d e old prior draft serialized ordered first.newFit]
  rw [until_step (code:=runnerCode) (p:=96) (fuel:=12) (by decide) rfl
    (refresh_step cli img svc s r a b c d e old prior draft layout capture typed totalFit)]
  rw [patch_steps cli img svc s r a b c d e old prior draft mid final gate first second]
  rw [publish_exact]
  rfl

theorem observed_exact (s : Store) (r : Shell) (a b c d e old prior : Nat) (draft mid final : String) (svc : Services) :
    let t := finalFrame s r a b c d e old prior draft mid final svc
    t 99 = r.packet (newTime a b c d e svc) ∧
    t stdoutSlot = .str (final ++ "\n") ∧
    t clockSlot = .node "RenderFinish" [.nat svc.finish,.node "RenderStart" [.nat svc.start,s clockSlot]] ∧
    t patchSlot = .node "PatchReceipt" [RelationCliPatch.dropReceipt "total_ms" prior (Refresh.total a b c d e (rendering svc)),
      .node "PatchReceipt" [RelationCliPatch.dropReceipt "rendering_ms" old (rendering svc),s patchSlot]] ∧
    t RelationCliExit.cliJournal = RelationCliExit.record (s RelationCliExit.cliJournal) 138 (.str final) ∧
    t 138 = .released ∧ t 1 = s 1 ∧ t 2 = s 2 ∧ t 94 = s 94 := by
  dsimp only
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RegexRel.OneReader.RelationCliJson
