import RegexRel.OneReader.RelationCliJsonRefresh
import RegexRel.OneReader.RelationCliPatchExact
namespace RegexRel.OneReader.RelationCliJson
open RelationCli (runnerBody runnerCode)
open MatchWorkerBoundary (runUntil)
open SourceMatch.JsonOut
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

/-- Well-formed E3 serializer output supplies successful model byte edits,
not interpreter answers. Nested calls compute both changes from the live String. -/
structure PatchInput (draft field : String) (old new : Nat) (updated : String) : Prop where
  oldFit : old < 2^128
  newFit : new < 2^128
  sizeFit : draft.toByteArray.size < 2^64
  edit : edit field old new draft.toByteArray = some (.ok updated.toByteArray)

theorem patch_exec {cli draft field old new updated} (gate : RelationCliPatch.check cli = true)
    (fieldOk : (field == "rendering_ms" || field == "total_ms") = true)
    (input : PatchInput draft field old new updated) :
    RelationCliPatch.invoke cli draft field old new =
      some (ok unitVal,.str updated,RelationCliPatch.dropReceipt field old new) := by
  rw [RelationCliPatch.invoke_exact gate draft field old new fieldOk input.oldFit input.newFit input.sizeFit]
  simp only [RelationCliPatch.expected,input.edit,Option.bind_some]
  have decoded : String.fromUTF8? updated.toByteArray = some updated := (MatchJSON.utf8_iff ..).mpr rfl
  simp [Bind.bind,decoded,RelationCliPatch.unitVal,unitVal,ok]

def s98 (s : Store) (old new : Nat) (mid : String) : Store :=
  let t := ((s.set 154 (.ref 138 [])).set 155 (.str "rendering_ms")).set 156 (.nat new)
  (patchRecord (t.set 138 (.str mid)) (RelationCliPatch.dropReceipt "rendering_ms" old new)).set 153 (ok unitVal)
def s99 (s : Store) : Store := s.set 152 (cont unitVal)
def s100 (s : Store) : Store := s.set 157 (.nat 0)
def s102 (s : Store) (prior total : Nat) (final : String) : Store :=
  let t := ((s.set 161 (.ref 138 [])).set 162 (.str "total_ms")).set 163 (.nat total)
  (patchRecord (t.set 138 (.str final)) (RelationCliPatch.dropReceipt "total_ms" prior total)).set 160 (ok unitVal)
def s103 (s : Store) : Store := s.set 159 (cont unitVal)
def s104 (s : Store) : Store := s.set 164 (.nat 0)
def afterPatch (s : Store) (old new prior total : Nat) (mid final : String) : Store :=
  s104 (s103 (s102 (s100 (s99 (s98 s old new mid))) prior total final))

theorem patch_steps (cli img : Array String) (svc : Services) (s : Store) (r : Shell)
    (a b c d e old prior : Nat) (draft mid final : String)
    (gate : RelationCliPatch.check cli = true)
    (first : PatchInput draft "rendering_ms" old (rendering svc) mid)
    (second : PatchInput mid "total_ms" prior (Refresh.total a b c d e (rendering svc)) final) :
    runUntil (world cli img svc) runnerCode 125 12 97
      (s97 (afterClock s r a b c d e old prior draft svc) r a b c d e svc) =
    runUntil (world cli img svc) runnerCode 125 6 104
      (afterPatch (s97 (afterClock s r a b c d e old prior draft svc) r a b c d e svc)
        old (rendering svc) prior (Refresh.total a b c d e (rendering svc)) mid final) := by
  let w := world cli img svc
  let k97 := s97 (afterClock s r a b c d e old prior draft svc) r a b c d e svc
  let k98 := s98 k97 old (rendering svc) mid
  let k99 := s99 k98
  let k100 := s100 k99
  let total := Refresh.total a b c d e (rendering svc)
  let k102 := s102 k100 prior total final
  let k103 := s103 k102
  let k104 := s104 k103
  have m97 : advance w runnerCode[97] k97 = some (98,k98) := by
    let t := ((k97.set 154 (.ref 138 [])).set 155 (.str "rendering_ms")).set 156 (.nat (rendering svc))
    have assigned : assignAll w k97 runnerCode[97].body = some t := rfl
    unfold advance
    rw [assigned]
    have callEq : w.call "patch_json_number" [.ref 138 [],.str "rendering_ms",.nat old,.nat (rendering svc)] t =
        some (ok unitVal,patchRecord (t.set 138 (.str mid)) (RelationCliPatch.dropReceipt "rendering_ms" old (rendering svc))) := by
      change (do
        let (v,next,receipt) ← RelationCliPatch.invoke cli draft "rendering_ms" old (rendering svc)
        return (v,patchRecord (t.set 138 next) receipt)) = _
      rw [patch_exec gate (by decide) first]
      rfl
    change (w.call "patch_json_number" [.ref 138 [],.str "rendering_ms",.nat old,.nat (rendering svc)] t).bind _ = _
    rw [callEq]
    rfl
  rw [until_step (code:=runnerCode) (p:=97) (fuel:=11) (by decide) rfl m97]
  have m98 : advance w runnerCode[98] k98 = some (99,k99) := rfl
  rw [until_step (code:=runnerCode) (p:=98) (fuel:=10) (by decide) rfl m98]
  have m99 : advance w runnerCode[99] k99 = some (100,k100) := rfl
  rw [until_step (code:=runnerCode) (p:=99) (fuel:=9) (by decide) rfl m99]
  have m100 : advance w runnerCode[100] k100 = some (102,k102) := by
    let t := ((k100.set 161 (.ref 138 [])).set 162 (.str "total_ms")).set 163 (.nat total)
    have assigned : assignAll w k100 runnerCode[100].body = some t := rfl
    unfold advance
    rw [assigned]
    have callEq : w.call "patch_json_number" [.ref 138 [],.str "total_ms",.nat prior,.nat total] t =
        some (ok unitVal,patchRecord (t.set 138 (.str final)) (RelationCliPatch.dropReceipt "total_ms" prior total)) := by
      change (do
        let (v,next,receipt) ← RelationCliPatch.invoke cli mid "total_ms" prior total
        return (v,patchRecord (t.set 138 next) receipt)) = _
      rw [patch_exec gate (by decide) second]
      rfl
    change (w.call "patch_json_number" [.ref 138 [],.str "total_ms",.nat prior,.nat total] t).bind _ = _
    rw [callEq]
    rfl
  rw [until_step (code:=runnerCode) (p:=100) (fuel:=8) (by decide) rfl m100]
  have m102 : advance w runnerCode[102] k102 = some (103,k103) := rfl
  rw [until_step (code:=runnerCode) (p:=102) (fuel:=7) (by decide) rfl m102]
  have m103 : advance w runnerCode[103] k103 = some (104,k104) := rfl
  rw [until_step (code:=runnerCode) (p:=103) (fuel:=6) (by decide) rfl m103]
  rfl
end RegexRel.OneReader.RelationCliJson
