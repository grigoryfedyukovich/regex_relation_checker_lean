import RegexRel.OneReader.ClosedDirectSize
import RegexRel.OneReader.ClosedRegistry
import RegexRel.OneReader.ClosedCallbackOption

/-! The size-counter service is recursive in its call budget alone. Its
original calls can therefore use that budget as a registry address. The
two `and_then` operations issue the same closure calls as `SizeRec.lib`. -/
namespace RegexRel.OneReader.SizeRec
open ValueMemory ClosedCallbacks ClosedRegistry
open LinkedBodies (Capture)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private def jointsWrapper : String :=
  "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>"

private def pairWrapper : String :=
  "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>"

private def sizeExternal : List String := [
  "Vec::<Expr>::is_empty",
  "<Vec<Expr> as Deref>::deref",
  "<&[Expr] as IntoIterator>::into_iter",
  "<std::slice::Iter<'_, Expr> as Iterator>::next",
  "<usize as Ord>::max",
  "core::num::<impl usize>::saturating_sub",
  "core::num::<impl usize>::checked_add",
  "core::num::<impl usize>::checked_mul",
  "<Result<usize, NfaBuildError> as Try>::branch",
  "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual",
  "std::option::Option::<usize>::ok_or::<NfaBuildError>"]

private def sizePolicy : Policy :=
  ⟨fun name => directName name || name == repeatClosureName || name == overheadClosureName,
   fun name => name == jointsWrapper || name == pairWrapper,
   sizeExternal.contains⟩

private def sizeLibrary (name : String) (args : List Val) (s : Store) : Protocol :=
  match combinatorRule name,args with
  | some (kind, target),[value,closure] => combinatorProgram 0 target kind s value closure
  | _,_ => .refuse

private def rawChild (rank index : Nat) (name : String) (args : List Val) (s : Store) :
    Option (Capture × Frame) :=
  match rank,name,args with
  | _+1,"count_states::{closure#0}",[_,.nat _] =>
    some (addJointsCapture,⟨index,addJointsCode,2,0,frame s args,fun t => some (t 0,s)⟩)
  | _+1,"count_states::{closure#1}",[_,.nat _] =>
    some (addPairCapture,⟨index,addPairCode,2,0,frame s args,fun t => some (t 0,s)⟩)
  | _,_,_ => directFrame rank index name args s

def registryTypedGate (img : Array String) : Bool :=
  directTypedGate img && typedAuditGate addJointsCapture img addJointsCode &&
    typedAuditGate addPairCapture img addPairCode

def sizeLayout (img : Array String) : Layout where
  rank := id
  policy := fun _ => sizePolicy
  base := fun _ => world 0
  pick i n args s :=
    if registryTypedGate img then (rawChild (i - 1) (i - 1) n args s).map Prod.snd else none
  library := fun _ => sizeLibrary

private theorem rawChild_bound {rank index name args s cap f}
    (picked : rawChild rank index name args s = some (cap,f)) :
    rank > 0 ∧ f.callee = index ∧ sizePolicy.child name = true := by
  unfold rawChild at picked
  split at picked
  · cases picked
    exact ⟨by omega,rfl,by decide⟩
  · cases picked
    exact ⟨by omega,rfl,by decide⟩
  · have bound := directFrame_rank picked
    refine ⟨by omega,bound.2,?_⟩
    unfold directFrame at picked
    split at picked
    · decide
    · decide
    · contradiction

private theorem rawChild_typed {img rank index name args s cap f}
    (gate : registryTypedGate img = true)
    (picked : rawChild rank index name args s = some (cap,f)) :
    (directFrameAllowed name cap = true ∨
        (name = repeatClosureName ∧ cap = addJointsCapture) ∨
        (name = overheadClosureName ∧ cap = addPairCapture)) ∧
      typedAuditGate cap img f.code = true ∧ f.pc = 0 := by
  simp only [registryTypedGate,Bool.and_eq_true] at gate
  unfold rawChild at picked
  split at picked
  · cases picked
    exact ⟨.inr (.inl ⟨rfl,rfl⟩),gate.1.2,rfl⟩
  · cases picked
    exact ⟨.inr (.inr ⟨rfl,rfl⟩),gate.2,rfl⟩
  · obtain ⟨cap',raw,allowed,typed,pc⟩ := directChecked_capture (directChecked_of_raw gate.1.1 picked)
    have pair := Option.some.inj (picked.symm.trans raw)
    cases pair
    exact ⟨.inl allowed,typed,pc⟩

theorem sizeLayout_selected {img i name args s f}
    (picked : (sizeLayout img).selected i name args s = some f) :
    (sizeLayout img).rank f.callee < (sizeLayout img).rank i ∧
    ∃ cap, (directFrameAllowed name cap = true ∨
        (name = repeatClosureName ∧ cap = addJointsCapture) ∨
        (name = overheadClosureName ∧ cap = addPairCapture)) ∧
      typedAuditGate cap img f.code = true ∧ f.pc = 0 := by
  obtain ⟨_,got,lower⟩ := (sizeLayout img).selected_spec picked
  change (if registryTypedGate img then (rawChild (i-1) (i-1) name args s).map Prod.snd else none) =
    some f at got
  split at got
  · rename_i gate
    obtain ⟨⟨cap,rd⟩,raw,same⟩ := Option.map_eq_some_iff.mp got
    cases same
    exact ⟨lower,cap,rawChild_typed gate raw⟩
  · contradiction

private theorem sizeLayout_pick (img : Array String) (rank : Nat)
    (gate : registryTypedGate img = true) (name : String) (args : List Val) (s : Store) :
    (sizeLayout img).selected (rank+1) name args s = (rawChild rank rank name args s).map Prod.snd := by
  cases picked : rawChild rank rank name args s with
  | none => simp [Layout.selected,sizeLayout,gate,picked]
  | some pair =>
    obtain ⟨cap,f⟩ := pair
    obtain ⟨_,index,allowed⟩ := rawChild_bound picked
    simp [Layout.selected,sizeLayout,gate,picked,index,allowed]

private theorem world_children (rank : Nat) :
    (world rank).call =
      lib (fun n args s => (rawChild rank rank n args s).bind fun (_,f) =>
        f.invoke (fun _ => world (rank-1))) := by
  cases rank with
  | zero => rfl
  | succ rank =>
    simp only [world, Nat.add_sub_cancel]
    apply congrArg lib
    funext name args s
    split
    · rename_i root path cap depth
      simpa [rawChild,directFrame] using invoke_as_frame (world rank) countCode 49 (rank+1)
        [.ref root path,.nat cap,.nat depth] s
    · rename_i own root path cap depth
      rw [show rawChild (rank+1) (rank+1) "sum_states"
          [.nat own,.ref root path,.nat cap,.nat depth] s =
        directFrame (rank+1) (rank+1) "sum_states" [.nat own,.ref root path,.nat cap,.nat depth] s by rfl]
      simp only [directFrame,Bind.bind,Option.bind_assoc,Nat.add_sub_cancel]
      refine congrArg (fun action : Val → Option (Val × Store) =>
        (readRef s (.ref root path)).bind action) ?_
      funext v
      split
      · exact invoke_as_frame _ _ _ (rank+1) _ _
      · rename_i _ absent
        split
        · exact (absent _ rfl).elim
        · rfl
    · rename_i c n
      simpa [rawChild] using invoke_as_frame (world rank) addJointsCode 2 (rank+1) [c,.nat n] s
    · rename_i c n
      simpa [rawChild] using invoke_as_frame (world rank) addPairCode 2 (rank+1) [c,.nat n] s
    · rename_i name args count sum joints pair
      unfold rawChild directFrame
      split
      · exact (joints _ _ rfl rfl).elim
      · exact (pair _ _ rfl rfl).elim
      · split
        · exact (count _ _ _ _ rfl rfl).elim
        · exact (sum _ _ _ _ _ rfl rfl).elim
        · rfl

private theorem scoped_andThen (i : Nat) (inner : Invoke) (target : String)
    (allowed : sizePolicy.child target = true) (o closure : Val) (s : Store) :
    ((combinatorProgram 0 target .andThen s o closure).scope i sizePolicy.child).answer (fun _ => inner) =
      match o with
      | .node "None" [] => some (o,s)
      | .node "Some" [v] => inner target [closure,v] s
      | _ => none := by
  split
  · rfl
  · rename_i v
    simp only [combinatorProgram,Protocol.once,Protocol.scope,allowed,↓reduceIte,Protocol.answer,Protocol.run]
    cases replied : inner target [closure,v] s with
    | none => rfl
    | some reply => cases reply; rfl
  · rename_i value noNone noSome
    unfold combinatorProgram
    split <;> first | contradiction | exact (noSome _ rfl).elim | rfl

private theorem library_step (i : Nat) (inner : Invoke)
    (off : ∀ n, sizePolicy.child n = false → ∀ args s, inner n args s = none)
    (n : String) (args : List Val) (s : Store) :
    lib inner n args s =
      if sizePolicy.wrapper n then ((sizeLibrary n args s).scope i sizePolicy.child).answer (fun _ => inner)
      else if sizePolicy.outside n then (world 0).call n args s else inner n args s := by
  conv_lhs => unfold lib
  split <;> try rfl
  next o closure =>
    change _ = ((combinatorProgram 0 repeatClosureName .andThen s o closure).scope i sizePolicy.child).answer
      (fun _ => inner)
    exact (scoped_andThen i inner repeatClosureName (by decide) o closure s).symm
  next o closure =>
    change _ = ((combinatorProgram 0 overheadClosureName .andThen s o closure).scope i sizePolicy.child).answer
      (fun _ => inner)
    exact (scoped_andThen i inner overheadClosureName (by decide) o closure s).symm
  next _ _ _ isEmpty vecDeref intoIter nextElem maxWord satSub addWord mulWord branchResult fromResidual okOr joints pair =>
    by_cases wrap : sizePolicy.wrapper n = true
    · have blocked : sizePolicy.child n = false := by simp [Policy.child,wrap]
      rw [off n blocked]
      simp only [wrap, ↓reduceIte]
      have names : n = jointsWrapper ∨ n = pairWrapper := by
        simpa [sizePolicy] using wrap
      rcases args with _|⟨value,_|⟨closure,_|⟨extra,rest⟩⟩⟩
      · rcases names with rfl|rfl <;> rfl
      · rcases names with rfl|rfl <;> rfl
      · rcases names with h|h
        · subst n
          exact (joints value closure rfl rfl).elim
        · subst n
          exact (pair value closure rfl rfl).elim
      · rcases names with rfl|rfl <;> rfl
    · rw [ite_eq_right wrap]
      split
      · rename_i ext
        have blocked : sizePolicy.child n = false := by
          simp only [Policy.outside,Policy.first,Bool.and_eq_true,Bool.not_eq_true'] at ext
          have off := (Bool.or_eq_false_iff.mp ext.1).1
          simp [Policy.child,off]
        rw [off n blocked]
        change none = lib (fun _ _ _ => none) n args s
        unfold lib
        split
        · exact (isEmpty _ rfl rfl).elim
        · exact (vecDeref _ rfl rfl).elim
        · exact (intoIter _ rfl rfl).elim
        · exact (nextElem _ _ rfl rfl).elim
        · exact (maxWord _ _ rfl rfl).elim
        · exact (satSub _ _ rfl rfl).elim
        · exact (addWord _ _ rfl rfl).elim
        · exact (mulWord _ _ rfl rfl).elim
        · exact (branchResult _ rfl rfl).elim
        · exact (fromResidual _ rfl rfl).elim
        · exact (okOr _ _ rfl rfl).elim
        · exact (joints _ _ rfl rfl).elim
        · exact (pair _ _ rfl rfl).elim
        · rfl
      · rfl

theorem sizeLayout_world (img : Array String) (gate : registryTypedGate img = true) (rank : Nat) :
    (sizeLayout img).world (rank+1) = world rank := by
  let a := sizeLayout img
  induction rank using Nat.strong_induction_on with
  | ind rank ih =>
    rw [a.world_unfold]
    have same : world rank = World.mk tagNumber constant (world rank).call := by cases rank <;> rfl
    rw [same]
    refine congrArg (fun call : Invoke => World.mk tagNumber constant call) ?_
    funext name args s
    change (if a.permits (rank+1) name then
      (a.protocol (rank+1) name args s).answer (fun _ => a.invoke (rank+1) a.world)
      else if sizePolicy.outside name then (world 0).call name args s
      else a.invoke (rank+1) a.world name args s) = (world rank).call name args s
    have child : a.invoke (rank+1) a.world = fun n vs before =>
      (rawChild rank rank n vs before).bind fun (_,f) =>
        f.invoke (fun _ => world (rank-1)) := by
      funext n vs before
      rw [Layout.invoke,sizeLayout_pick img rank gate]
      cases picked : rawChild rank rank n vs before with
      | none => rfl
      | some pair =>
        obtain ⟨cap,f⟩ := pair
        obtain ⟨positive,index,_⟩ := rawChild_bound picked
        have prior := ih (rank-1) (by omega)
        have previous : rank - 1 + 1 = rank := by omega
        rw [previous] at prior
        simpa [Frame.invoke,index] using congrArg
          (fun w => (run w f.code f.fuel f.pc f.initial).bind f.finish) prior
    have off : ∀ n, sizePolicy.child n = false → ∀ args s, a.invoke (rank+1) a.world n args s = none := by
      intro n denied args s
      simp [a, Layout.invoke,Layout.selected,sizeLayout,denied]
    have call := (world_children rank).trans (congrArg lib child.symm)
    calc
      _ = lib (a.invoke (rank+1) a.world) name args s := by
        rw [library_step (rank+1) _ off]
        simp [a,Layout.permits,Layout.protocol,sizeLayout]
      _ = _ := congrFun (congrFun (congrFun call.symm name) args) s


theorem sizeLayout_direct_complete {img rank name args s out t}
    (gate : registryTypedGate img = true) (direct : directName name = true)
    (called : (world rank).call name args s = some (out,t)) :
    let a := sizeLayout img
    ∃ f cap, a.selected (rank+1) name args s = some f ∧ a.rank f.callee < a.rank (rank+1) ∧
      directFrameAllowed name cap = true ∧ typedAuditGate cap img f.code = true ∧
      f.pc = 0 ∧ f.invoke a.world = some (out,t) := by
  let a := sizeLayout img
  have child : (a.policy (rank+1)).child name = true := by
    change sizePolicy.child name = true
    simp only [directName,Bool.or_eq_true,beq_iff_eq] at direct
    rcases direct with rfl|rfl <;> decide
  rw [← sizeLayout_world img gate rank,a.child_call child,Layout.invoke] at called
  obtain ⟨f,picked,ran⟩ := Option.bind_eq_some_iff.mp called
  obtain ⟨lower,cap,named,typed,pc⟩ := sizeLayout_selected picked
  rcases named with allowed | closure
  · exact ⟨f,cap,picked,lower,allowed,typed,pc,ran⟩
  · rcases closure with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> contradiction

theorem sizeLayout_plain_trace (img : Array String) (gate : registryTypedGate img = true)
    (rank : Nat) (s t : Store) :
    let a := sizeLayout img
    run (world rank) requiredCode 2 0 s = some t ↔
      RunTrace plain plainBox (world rank)
        (BoundCallsWithCallbacks plain plainBox (a.registry plain) (a.wrappers plain) (rank+1) (rank+1))
        requiredCode 2 0 s t := by
  have exactWorld := sizeLayout_world img gate rank
  rw [← exactWorld]
  exact (sizeLayout img).plain_trace (rank+1) 2 0 requiredCode s t


theorem sizeLayout_requiredRun (img : Array String) (gate : registryTypedGate img = true)
    (e : RustAstAdapter.Expr) (cap rank : Nat) (v : Val) :
    let a := sizeLayout img
    let s := frame (initial e) [.ref 100 [],.nat cap]
    requiredRun e cap rank = some v ↔
      ∃ t, t 0 = v ∧ RunTrace plain plainBox (world rank)
        (BoundCallsWithCallbacks plain plainBox (a.registry plain) (a.wrappers plain) (rank+1) (rank+1))
        requiredCode 2 0 s t := by
  simp only [requiredRun,invoke,Option.map_map,Option.map_eq_some_iff,Function.comp_def]
  constructor
  · rintro ⟨t,ran,result⟩
    exact ⟨t,result,(sizeLayout_plain_trace img gate rank _ _).mp ran⟩
  · rintro ⟨t,result,trace⟩
    exact ⟨t,(sizeLayout_plain_trace img gate rank _ _).mpr trace,result⟩

end RegexRel.OneReader.SizeRec
