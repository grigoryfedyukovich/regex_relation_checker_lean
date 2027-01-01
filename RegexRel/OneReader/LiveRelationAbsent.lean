import RegexRel.OneReader.LiveRelationMachine
import RegexRel.OneReader.RelationValidatorCode

/-! The actual relation validators return immediately when the report
has no witness. A first-party replay answer and a witness retirement are
unnecessary on this path. The only service used is the mutable Option
borrow. The result and all caller owners are returned unchanged apart
from the addressed result place at the caller's own call terminator. -/
namespace RegexRel.OneReader.LiveRelation
open ValueMemory (Frame)
open LiveRelationJournal

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
set_option linter.unusedSimpArgs false

def okValidation : Val := .node "Ok" [.node "()" []]

def AsMutNone (w : World) : Prop :=
  ∀ (s : Store) (root : Nat), sub (s root) [5] = some (.node "None" []) →
    w.call "std::option::Option::<Witness>::as_mut" [.ref root [5]] s =
      some (.node "None" [],s)

def optionWitnessAsMut (args : List Val) (s : Store) : Option (Val × Store) := do
  let [.ref root path] := args | none
  match ← sub (s root) path with
  | .node "Some" [_] => return (.node "Some" [.ref root (path ++ [0])],s)
  | .node "None" [] => return (.node "None" [],s)
  | _ => none

theorem option_witness_none (s : Store) (root : Nat) (path : List Nat)
    (absent : sub (s root) path = some (.node "None" [])) :
    optionWitnessAsMut [.ref root path] s = some (.node "None" [],s) := by
  simp [optionWitnessAsMut,absent]

theorem option_witness_some (s : Store) (root : Nat) (path : List Nat) (witness : Val)
    (present : sub (s root) path = some (.node "Some" [witness])) :
    optionWitnessAsMut [.ref root path] s = some (.node "Some" [.ref root (path ++ [0])],s) := by
  simp [optionWitnessAsMut,present]

private def asMutBlock (borrow option : Nat) : Code :=
  ⟨[(⟨borrow,[]⟩,.ref ⟨1,[.deref,.field 5]⟩)],
    .call ⟨option,[]⟩ "std::option::Option::<Witness>::as_mut" [.at ⟨borrow,[]⟩] 1⟩

private def witnessBranch (option discriminant failure : Nat) : Code :=
  ⟨[(⟨discriminant,[]⟩,.disc ⟨option,[]⟩)],
    .switch (.at ⟨discriminant,[]⟩) [(1,2),(0,3)] (some failure)⟩

private def absentBranch (exit : Nat) : Code :=
  ⟨[(⟨0,[]⟩,.make "Ok" [.unit])],.goto exit⟩

private theorem run_step {w : World} {g : List Code} {pc next fuel : Nat} {c : Code} {s t : Store}
    (atBlock : g[pc]? = some c) (continues : c.last ≠ .ret)
    (moved : advance w c s = some (next,t)) :
    run w g (fuel+1) pc s = run w g fuel next t := by
  obtain ⟨mid,assigned,stepped⟩ := Option.bind_eq_some_iff.mp moved
  simp [run,atBlock,assigned,continues,stepped]

private theorem absent_body (w : World) (g : List Code) (s : Store)
    (root gas scratch option discriminator failure exit : Nat)
    (entry : g[0]? = some (asMutBlock scratch option))
    (branch : g[1]? = some (witnessBranch option discriminator failure))
    (absent : g[3]? = some (absentBranch exit))
    (done : g[exit]? = some ⟨[],.ret⟩)
    (report : s 1 = .ref root [])
    (missing : sub (s root) [5] = some (.node "None" []))
    (owner : root ≠ scratch) (tag : w.tagNumber "None" = 0) (call : AsMutNone w) :
    run w g (gas+4) 0 s =
      some ((((s.set scratch (.ref root [5])).set option (.node "None" [])).set discriminator (.nat 0)).set 0 okValidation) := by
  let prepared := s.set scratch (.ref root [5])
  let borrowed := prepared.set option (.node "None" [])
  let tagged := borrowed.set discriminator (.nat 0)
  have held : sub (prepared root) [5] = some (.node "None" []) := by
    simpa [prepared,Store.set,owner] using missing
  have answered := call prepared root held
  have writes : assignAll w s (asMutBlock scratch option).body = some prepared := by
    simp [asMutBlock,assignAll,Rhs.eval,locate,walk,sub,store,put,report,prepared]
  have called : advance w (asMutBlock scratch option) s = some (1,borrowed) := by
    rw [advance,writes]
    have arg : Arg.eval w prepared (.at ⟨scratch,[]⟩) = some (.ref root [5]) := by
      simp [Arg.eval,load,locate,sub,prepared,Store.set]
    simp [End.next,asMutBlock,List.mapM_cons,arg,answered,store,locate,put,borrowed]
  have discriminant : assignAll w borrowed (witnessBranch option discriminator failure).body = some tagged := by
    simp [assignAll,witnessBranch,Rhs.eval,load,locate,sub,store,put,Store.set,borrowed,tag,tagged]
  have chose : advance w (witnessBranch option discriminator failure) borrowed = some (3,tagged) := by
    rw [advance,discriminant]
    simp [witnessBranch,End.next,Arg.eval,load,locate,sub,Store.set,tagged,truth]
  have ret : advance w (absentBranch exit) tagged = some (exit,tagged.set 0 okValidation) := rfl
  rw [run_step entry (by simp [asMutBlock]) called,
    run_step branch (by simp [witnessBranch]) chose,run_step absent (by simp [absentBranch]) ret]
  simp [run,done,assignAll,tagged,borrowed,prepared]

theorem empty_no_witness_body (w : World) (s : Store) (root gas : Nat)
    (report : s 1 = .ref root [])
    (missing : sub (s root) [5] = some (.node "None" []))
    (owner : root ≠ 5) (tag : w.tagNumber "None" = 0) (borrow : AsMutNone w) :
    run w RelationValidator.emptyCode (gas+4) 0 s =
      some ((((s.set 5 (.ref root [5])).set 4 (.node "None" [])).set 6 (.nat 0)).set 0 okValidation) :=
  absent_body w RelationValidator.emptyCode s root gas 5 4 6 19 18 rfl rfl rfl rfl
    report missing owner tag borrow

theorem binary_no_witness_body (w : World) (s : Store) (root gas : Nat)
    (report : s 1 = .ref root [])
    (missing : sub (s root) [5] = some (.node "None" []))
    (owner : root ≠ 7) (tag : w.tagNumber "None" = 0) (borrow : AsMutNone w) :
    run w RelationValidator.binaryCode (gas+4) 0 s =
      some ((((s.set 7 (.ref root [5])).set 6 (.node "None" [])).set 8 (.nat 0)).set 0 okValidation) :=
  absent_body w RelationValidator.binaryCode s root gas 7 6 8 24 23 rfl rfl rfl rfl
    report missing owner tag borrow

theorem shifted_fields (width : Nat) (xs : List Val) :
    ClosedStack.changeList (ClosedStack.up width) xs = some (xs.map (ClosedStack.push width)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨y,moved,_⟩ := ClosedStack.inverse width x
    simp [ClosedStack.changeList,ClosedStack.push,moved,ih]

theorem shifted_node (width : Nat) (tag : String) (xs : List Val) :
    ClosedStack.push width (.node tag xs) = .node tag (xs.map (ClosedStack.push width)) := by
  simp [ClosedStack.push,ClosedStack.changeRoots,shifted_fields]

theorem shifted_path (width : Nat) (v : Val) (path : List Nat) :
    sub (ClosedStack.push width v) path = (sub v path).map (ClosedStack.push width) := by
  induction path generalizing v with
  | nil => rfl
  | cons i path step =>
    cases v <;> try rfl
    case node tag xs =>
      rw [shifted_node]
      simp only [sub,List.getElem?_map]
      cases hi : xs[i]? <;> simp [hi,step]

theorem observed_owner {s : Store} {width owner : Nat} (wide : 200 < width)
    (args : List Val) (first : args[0]? = some (.ref owner []))
    (absent : sub (s owner) [5] = some (.node "None" [])) :
    let initial := startStore .validation s (ClosedStack.enter width args s)
    initial 1 = .ref (owner+width) [] ∧
    sub (initial (owner+width)) [5] = some (.node "None" []) := by
  have small : 1 < width := by omega
  have outside : ¬ owner+width < width := by omega
  have separate : owner+width ≠ retirementSlot := by unfold retirementSlot; omega
  have ref := ClosedStack.argument s (by simpa using small) first
  have shifted : ClosedStack.enter width args s (owner+width) = ClosedStack.push width (s owner) := by
    simp [ClosedStack.enter,outside]
  constructor
  · simpa [startStore,Store.set,retirementSlot,ClosedStack.push,ClosedStack.changeRoots,ClosedStack.up] using ref
  · simp [startStore,Store.set,separate,shifted,shifted_path,absent]
    simp [ClosedStack.push,ClosedStack.changeRoots,ClosedStack.changeList]

theorem empty_no_witness_frame (s : Store) (owner : Nat) (nfa : Val) (gas : Nat) (body : ClosedImage.Body)
    (world : Nat → World) (tag : (world 0).tagNumber "None" = 0) (borrow : AsMutNone (world 0))
    (absent : sub (s owner) [5] = some (.node "None" [])) :
    (observeFrame "validate_empty_witness" s
      (ClosedStack.makeFrame body RelationValidator.emptyCode (gas+4) [.ref owner [],nfa] s)).invoke world =
      some (okValidation,s) := by
  let width := ClosedStack.width body
  let args := [Val.ref owner [],nfa]
  let initial := startStore .validation s (ClosedStack.enter width args s)
  have wide : 200 < width := ClosedStack.cast_private body
  obtain ⟨ref,noneWitness⟩ := observed_owner wide args rfl absent
  have different : owner+width ≠ 5 := by omega
  have ran := empty_no_witness_body (world 0) initial (owner+width) gas ref noneWitness different tag borrow
  let final := (((initial.set 5 (.ref (owner+width) [5])).set 4 (.node "None" [])).set 6 (.nat 0)).set 0 okValidation
  have parent : ClosedStack.parent width final = s := by
    have a : 5 < width := by omega
    have b : 4 < width := by omega
    have c : 6 < width := by omega
    have d : 0 < width := by omega
    simp [final,initial,ClosedStack.parent_local,a,b,c,d,LiveRelationSelect.initialization_parent
      .validation s _ wide,ClosedStack.parent_enter]
  have retired : final retirementSlot = .released := by
    simp [final,initial,startStore,Store.set,retirementSlot]
  have ordinary : ClosedStack.finish width final = some (okValidation,s) := by
    have result : final 0 = okValidation := by simp [final,Store.set]
    have popped : ClosedStack.pop width okValidation = some okValidation := rfl
    simp [ClosedStack.finish,result,popped,parent]
  change ((run (world 0) RelationValidator.emptyCode (gas+4) 0 initial).bind
    fun t => (ClosedStack.finish width t).map (fun (v,u) => (v,finishStore .validation t u))) = _
  rw [ran]
  change (ClosedStack.finish width final).map
    (fun (v,u) => (v,finishStore .validation final u)) = _
  simp [ordinary,return_no_retirement final s retired]

theorem binary_no_witness_frame (s : Store) (owner : Nat) (query left right : Val) (gas : Nat)
    (body : ClosedImage.Body) (world : Nat → World)
    (tag : (world 0).tagNumber "None" = 0) (borrow : AsMutNone (world 0))
    (absent : sub (s owner) [5] = some (.node "None" [])) :
    (observeFrame "validate_binary_witness" s
      (ClosedStack.makeFrame body RelationValidator.binaryCode (gas+4) [.ref owner [],query,left,right] s)).invoke world =
      some (okValidation,s) := by
  let width := ClosedStack.width body
  let args := [Val.ref owner [],query,left,right]
  let initial := startStore .validation s (ClosedStack.enter width args s)
  have wide : 200 < width := ClosedStack.cast_private body
  obtain ⟨ref,noneWitness⟩ := observed_owner wide args rfl absent
  have different : owner+width ≠ 7 := by omega
  have ran := binary_no_witness_body (world 0) initial (owner+width) gas ref noneWitness different tag borrow
  let final := (((initial.set 7 (.ref (owner+width) [5])).set 6 (.node "None" [])).set 8 (.nat 0)).set 0 okValidation
  have parent : ClosedStack.parent width final = s := by
    have a : 7 < width := by omega
    have b : 6 < width := by omega
    have c : 8 < width := by omega
    have d : 0 < width := by omega
    simp [final,initial,ClosedStack.parent_local,a,b,c,d,LiveRelationSelect.initialization_parent
      .validation s _ wide,ClosedStack.parent_enter]
  have retired : final retirementSlot = .released := by
    simp [final,initial,startStore,Store.set,retirementSlot]
  have ordinary : ClosedStack.finish width final = some (okValidation,s) := by
    have result : final 0 = okValidation := by simp [final,Store.set]
    have popped : ClosedStack.pop width okValidation = some okValidation := rfl
    simp [ClosedStack.finish,result,popped,parent]
  change ((run (world 0) RelationValidator.binaryCode (gas+4) 0 initial).bind
    fun t => (ClosedStack.finish width t).map (fun (v,u) => (v,finishStore .validation t u))) = _
  rw [ran]
  change (ClosedStack.finish width final).map
    (fun (v,u) => (v,finishStore .validation final u)) = _
  simp [ordinary,return_no_retirement final s retired]

private theorem call_of_pick {cfg : ClosedRegistry.Setup} {here name args s f child value returned depth}
    (noWrapper : ((machine cfg).policy here).wrapper name = false)
    (noOutside : ((machine cfg).policy here).outside name = false)
    (direct : ((machine cfg).policy here).child name = true)
    (picked : (machine cfg).pick here name args s = some (f,child))
    (ran : f.invoke (fun _ => (machine cfg).eval depth child) = some (value,returned)) :
    ((machine cfg).eval (depth+1) here).call name args s = some (value,returned) := by
  rw [ClosedRegistry.Machine.eval]
  simp [noWrapper,noOutside,ClosedRegistry.Machine.invoke,ClosedRegistry.Machine.select,direct,picked,ran]

theorem empty_no_witness_call (cfg : ClosedRegistry.Setup) (s : Store) (body : ClosedImage.Body)
    (gas depth : Nat)
    (ordinary : cfg.machine.pick .emptyCore "validate_empty_witness" [.ref 54 [],.ref 36 []] s =
      some (ClosedStack.makeFrame body RelationValidator.emptyCode (gas+4) [.ref 54 [],.ref 36 []] s,
        .direct "validate_empty_witness"))
    (privateSlots : LiveRelationSelect.available cfg.pin cfg.img "validate_empty_witness" = true)
    (tag : ((machine cfg).eval depth (.direct "validate_empty_witness")).tagNumber "None" = 0)
    (borrow : AsMutNone ((machine cfg).eval depth (.direct "validate_empty_witness")))
    (absent : sub (s 54) [5] = some (.node "None" [])) :
    ((machine cfg).eval (depth+1) .emptyCore).call "validate_empty_witness" [.ref 54 [],.ref 36 []] s =
      some (okValidation,s) := by
  let f := ClosedStack.makeFrame body RelationValidator.emptyCode (gas+4) [.ref 54 [],.ref 36 []] s
  apply call_of_pick (f := observeFrame "validate_empty_witness" s f)
    (child := .direct "validate_empty_witness") rfl rfl rfl
  · simp [machine,ordinary,LiveRelationSelect.prepare,privateSlots,f,LiveRelationSelect.parentAllowed,
      callerName,LiveRelationSelect.relationCore,LiveRelationSelect.checkReceiver,kind]
  · exact empty_no_witness_frame s 54 (.ref 36 []) gas body
      (fun _ => (machine cfg).eval depth (.direct "validate_empty_witness")) tag borrow absent

theorem binary_no_witness_call (cfg : ClosedRegistry.Setup) (s : Store) (body : ClosedImage.Body)
    (query : Val) (gas depth : Nat)
    (ordinary : cfg.machine.pick .binaryCore "validate_binary_witness"
      [.ref 95 [],query,.ref 74 [],.ref 76 []] s =
      some (ClosedStack.makeFrame body RelationValidator.binaryCode (gas+4)
        [.ref 95 [],query,.ref 74 [],.ref 76 []] s,.direct "validate_binary_witness"))
    (privateSlots : LiveRelationSelect.available cfg.pin cfg.img "validate_binary_witness" = true)
    (tag : ((machine cfg).eval depth (.direct "validate_binary_witness")).tagNumber "None" = 0)
    (borrow : AsMutNone ((machine cfg).eval depth (.direct "validate_binary_witness")))
    (absent : sub (s 95) [5] = some (.node "None" [])) :
    ((machine cfg).eval (depth+1) .binaryCore).call "validate_binary_witness"
      [.ref 95 [],query,.ref 74 [],.ref 76 []] s = some (okValidation,s) := by
  let f := ClosedStack.makeFrame body RelationValidator.binaryCode (gas+4)
    [.ref 95 [],query,.ref 74 [],.ref 76 []] s
  apply call_of_pick (f := observeFrame "validate_binary_witness" s f)
    (child := .direct "validate_binary_witness") rfl rfl rfl
  · simp [machine,ordinary,LiveRelationSelect.prepare,privateSlots,f,LiveRelationSelect.parentAllowed,
      callerName,LiveRelationSelect.relationCore,LiveRelationSelect.checkReceiver,kind]
  · exact binary_no_witness_frame s 95 query (.ref 74 []) (.ref 76 []) gas body
      (fun _ => (machine cfg).eval depth (.direct "validate_binary_witness")) tag borrow absent

end RegexRel.OneReader.LiveRelation
