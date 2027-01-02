import RegexRel.OneReader.RelationCliDispatch

/-! Universal execution equality for all four relation branches of the
actual CLI runner, including the String loans and the actual nested core
call. A failed checked core execution remains a failure. -/
namespace RegexRel.OneReader.RelationCliDispatch
open RelationCli (runnerBody runnerCode)
open RelationDispatch
open RelationCliMetadata (orientedOwner)
open MatchWorkerBoundary (runUntil)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

private theorem until_step {w code target pc next fuel s t c}
    (notAt : pc ≠ target) (at_ : code[pc]? = some c)
    (moved : advance w c s = some (next,t)) :
    runUntil w code target (fuel+1) pc s = runUntil w code target fuel next t := by
  simp [runUntil,notAt,at_,moved]

private theorem until_last {w code target pc fuel s c} (notAt : pc ≠ target)
    (at_ : code[pc]? = some c) (call : Option (Val × Store))
    (moved : advance w c s = call.map (fun ans => (target,ans.2.set 102 ans.1))) :
    runUntil w code target (fuel+1) pc s = call.map (fun ans => ans.2.set 102 ans.1) := by
  rw [runUntil]
  simp only [notAt,ite_false,at_]
  change (advance w c s).bind (fun z => runUntil w code target fuel z.1 z.2) = _
  rw [moved]
  cases call <;> cases fuel <;> simp [runUntil]

theorem empty_exact (img : Array String) (core : World) (fuel : Nat)
    (s : Store) (x : CliFields) (p : String) (cfg inner : Val) :
    runUntil (world img core fuel) runnerCode 83 4 67 (at67 s x (.empty p) cfg (orientedOwner inner)) =
      expected img core fuel (at67 s x (.empty p) cfg (orientedOwner inner)) (.empty p) cfg := by
  let w := world img core fuel
  let a := at67 s x (.empty p) cfg (orientedOwner inner)
  let b := after67 a (.empty p)
  let c := (b.set 104 (.ref 1 [17,0,0])).set 105 (.str p)
  let t := beforeCall a (.empty p)
  change runUntil w runnerCode 83 4 67 a = _
  have first : advance w runnerCode[67] a = some (73,b) := switch_exact img core fuel s x (.empty p) cfg inner
  have deref : advance w runnerCode[73] b = some (74,c) := rfl
  rw [until_step (code:=runnerCode) (pc:=67) (fuel:=3) (by decide) rfl first]
  rw [until_step (code:=runnerCode) (pc:=73) (fuel:=2) (by decide) rfl deref]
  let call := invokeCore img core fuel t cliReceiver none p none cfg
  have step : advance w runnerCode[74] c = call.map (fun ans => (83,ans.2.set 102 ans.1)) := by
    change call.bind (fun ans => some (83,ans.2.set 102 ans.1)) = _
    cases call <;> rfl
  exact until_last (code:=runnerCode) (pc:=74) (target:=83) (fuel:=1) (by decide) rfl call step

theorem overlap_exact (img : Array String) (core : World) (fuel : Nat)
    (s : Store) (x : CliFields) (l r : String) (cfg inner : Val) :
    runUntil (world img core fuel) runnerCode 83 4 67 (at67 s x (.binary .overlap l r) cfg (orientedOwner inner)) =
      expected img core fuel (at67 s x (.binary .overlap l r) cfg (orientedOwner inner)) (.binary .overlap l r) cfg := by
  let w := world img core fuel
  let a := at67 s x (.binary .overlap l r) cfg (orientedOwner inner)
  let b := after67 a (.binary .overlap l r)
  let c := (((b.set 112 (.ref 1 [17,0,0])).set 113 (.ref 1 [17,0,1])).set 114 (.node "Overlap" [])).set 115 (.str l)
  let d := c.set 116 (.str r)
  let t := beforeCall a (.binary .overlap l r)
  change runUntil w runnerCode 83 4 67 a = _
  have first : advance w runnerCode[67] a = some (71,b) := switch_exact img core fuel s x (.binary .overlap l r) cfg inner
  have left : advance w runnerCode[71] b = some (77,c) := rfl
  have right : advance w runnerCode[77] c = some (78,d) := rfl
  rw [until_step (code:=runnerCode) (pc:=67) (fuel:=3) (by decide) rfl first]
  rw [until_step (code:=runnerCode) (pc:=71) (fuel:=2) (by decide) rfl left]
  rw [until_step (code:=runnerCode) (pc:=77) (fuel:=1) (by decide) rfl right]
  let call := invokeCore img core fuel t cliReceiver (some (.node "Overlap" [])) l (some r) cfg
  have step : advance w runnerCode[78] d = call.map (fun ans => (83,ans.2.set 102 ans.1)) := by
    change call.bind (fun ans => some (83,ans.2.set 102 ans.1)) = _
    cases call <;> rfl
  exact until_last (code:=runnerCode) (pc:=78) (target:=83) (fuel:=0) (by decide) rfl call step

theorem includes_exact (img : Array String) (core : World) (fuel : Nat)
    (s : Store) (x : CliFields) (l r : String) (cfg inner : Val) :
    runUntil (world img core fuel) runnerCode 83 4 67 (at67 s x (.binary .inclusion l r) cfg (orientedOwner inner)) =
      expected img core fuel (at67 s x (.binary .inclusion l r) cfg (orientedOwner inner)) (.binary .inclusion l r) cfg := by
  let w := world img core fuel
  let a := at67 s x (.binary .inclusion l r) cfg (orientedOwner inner)
  let b := after67 a (.binary .inclusion l r)
  let c := (((b.set 118 (.ref 1 [17,0,0])).set 119 (.ref 1 [17,0,1])).set 120 (.node "Includes" [])).set 121 (.str l)
  let d := c.set 122 (.str r)
  let t := beforeCall a (.binary .inclusion l r)
  change runUntil w runnerCode 83 4 67 a = _
  have first : advance w runnerCode[67] a = some (70,b) := switch_exact img core fuel s x (.binary .inclusion l r) cfg inner
  have left : advance w runnerCode[70] b = some (79,c) := rfl
  have right : advance w runnerCode[79] c = some (80,d) := rfl
  rw [until_step (code:=runnerCode) (pc:=67) (fuel:=3) (by decide) rfl first]
  rw [until_step (code:=runnerCode) (pc:=70) (fuel:=2) (by decide) rfl left]
  rw [until_step (code:=runnerCode) (pc:=79) (fuel:=1) (by decide) rfl right]
  let call := invokeCore img core fuel t cliReceiver (some (.node "Includes" [])) l (some r) cfg
  have step : advance w runnerCode[80] d = call.map (fun ans => (83,ans.2.set 102 ans.1)) := by
    change call.bind (fun ans => some (83,ans.2.set 102 ans.1)) = _
    cases call <;> rfl
  exact until_last (code:=runnerCode) (pc:=80) (target:=83) (fuel:=0) (by decide) rfl call step

theorem equivalent_exact (img : Array String) (core : World) (fuel : Nat)
    (s : Store) (x : CliFields) (l r : String) (cfg inner : Val) :
    runUntil (world img core fuel) runnerCode 83 4 67 (at67 s x (.binary .equivalence l r) cfg (orientedOwner inner)) =
      expected img core fuel (at67 s x (.binary .equivalence l r) cfg (orientedOwner inner)) (.binary .equivalence l r) cfg := by
  let w := world img core fuel
  let a := at67 s x (.binary .equivalence l r) cfg (orientedOwner inner)
  let b := after67 a (.binary .equivalence l r)
  let c := (((b.set 124 (.ref 1 [17,0,0])).set 125 (.ref 1 [17,0,1])).set 126 (.node "Equivalent" [])).set 127 (.str l)
  let d := c.set 128 (.str r)
  let t := beforeCall a (.binary .equivalence l r)
  change runUntil w runnerCode 83 4 67 a = _
  have first : advance w runnerCode[67] a = some (69,b) := switch_exact img core fuel s x (.binary .equivalence l r) cfg inner
  have left : advance w runnerCode[69] b = some (81,c) := rfl
  have right : advance w runnerCode[81] c = some (82,d) := rfl
  rw [until_step (code:=runnerCode) (pc:=67) (fuel:=3) (by decide) rfl first]
  rw [until_step (code:=runnerCode) (pc:=69) (fuel:=2) (by decide) rfl left]
  rw [until_step (code:=runnerCode) (pc:=81) (fuel:=1) (by decide) rfl right]
  let call := invokeCore img core fuel t cliReceiver (some (.node "Equivalent" [])) l (some r) cfg
  have step : advance w runnerCode[82] d = call.map (fun ans => (83,ans.2.set 102 ans.1)) := by
    change call.bind (fun ans => some (83,ans.2.set 102 ans.1)) = _
    cases call <;> rfl
  exact until_last (code:=runnerCode) (pc:=82) (target:=83) (fuel:=0) (by decide) rfl call step

theorem exact {cli img core fuel} (gate : runnerBody.check cli = true)
    (s : Store) (x : CliFields) (cmd : Command) (cfg inner : Val) :
    dispatch cli img core fuel (at67 s x cmd cfg (orientedOwner inner)) =
      expected img core fuel (at67 s x cmd cfg (orientedOwner inner)) cmd cfg := by
  rw [dispatch_checked gate]
  cases cmd with
  | empty p => exact empty_exact img core fuel s x p cfg inner
  | binary q l r =>
    cases q
    · exact overlap_exact img core fuel s x l r cfg inner
    · exact includes_exact img core fuel s x l r cfg inner
    · exact equivalent_exact img core fuel s x l r cfg inner

end RegexRel.OneReader.RelationCliDispatch
