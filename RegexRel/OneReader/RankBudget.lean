import RegexRel.OneReader.ClosedRouting
import RegexRel.OneReader.RemainingBudget
import Batteries.Tactic.OpenPrivate

/-! A three-level interpreter for remaining_budget. Arithmetic stays
external. The Config and Alphabet clone calls each require the actual
checked body and a strict decrease in rank. -/
namespace RegexRel.OneReader.ClosedRegistry.Budget
open ValueMemory RemainingBudget
open private RemainingBudget.world RemainingBudget.cloneWorld RemainingBudget.emptyWorld
  RemainingBudget.cloneFrame RemainingBudget.configCloneName RemainingBudget.alphabetCloneName
  RemainingBudget.millisName RemainingBudget.convertName RemainingBudget.unwrapName
  RemainingBudget.admitted_parts from RegexRel.OneReader.RemainingBudget
set_option maxHeartbeats 7500000
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false

def gate (img : Array String) :=
  admitted img && typedAuditGate capture img code &&
  typedAuditGate configClone.capture img configClone.code &&
  typedAuditGate alphabetClone.capture img alphabetClone.code

def services := [RemainingBudget.millisName,RemainingBudget.convertName,RemainingBudget.unwrapName]

def policy : Nat → Policy
  | 2 => ⟨(· == RemainingBudget.configCloneName),fun _ => false,services.contains⟩
  | 1 => ⟨(· == RemainingBudget.alphabetCloneName),fun _ => false,fun _ => false⟩
  | _ => ⟨fun _ => false,fun _ => false,fun _ => false⟩

theorem allowed {i : Nat} {n : String} (ok : (policy i).outside n = true) :
    nested.outside n = true := by
  unfold policy at ok
  split at ok
  · have ext : services.contains n = true := (Bool.and_eq_true_iff.mp ok).2
    have all : services.all nested.outside = true := by decide
    exact List.all_eq_true.mp all n (List.contains_iff_mem.mp ext)
  all_goals simp [Policy.outside] at ok

theorem noWrapper (i : Nat) (n : String) : (policy i).wrapper n = false := by
  unfold policy
  split <;> rfl

def clone (b : ReportHelpers.CheckedBody) (i : Nat) (vs : List Val) (s : Store) : Option Frame := do
  let [a] := vs | none
  let (none,v) ← receiver s a | none
  return ⟨i,b.code,b.code.length,0,RemainingBudget.cloneFrame s v,fun t => some (t 0,s)⟩

def base (img : Array String) : Nat → World
  | 2 => World.mk (RemainingBudget.world img).tagNumber (RemainingBudget.world img).const
      (fun n vs s => if services.contains n then (RemainingBudget.world img).call n vs s else none)
  | _ => RemainingBudget.emptyWorld

def layout (img : Array String) : Layout where
  rank := id
  policy := policy
  base := base img
  library _ _ _ _ := .refuse
  pick i _ vs s :=
    if gate img then
      match i with
      | 2 => clone configClone 1 vs s
      | 1 => clone alphabetClone 0 vs s
      | _ => none
    else none

theorem clone_shape {b i vs s f} (sel : clone b i vs s = some f) :
    f.callee = i ∧ f.code = b.code ∧ f.pc = 0 := by
  unfold clone at sel
  split at sel
  · simp only [Bind.bind,Option.bind_eq_some_iff] at sel
    obtain ⟨⟨a,v⟩,_,got⟩ := sel
    cases a <;> simp at got
    subst f
    exact ⟨rfl,rfl,rfl⟩
  · contradiction

theorem checked {img i n vs s f} (sel : (layout img).selected i n vs s = some f) :
    ∃ cap, directFrameAllowed n cap = true ∧ typedAuditGate cap img f.code = true ∧ f.pc = 0 := by
  obtain ⟨child,pick,_⟩ := Layout.selected_spec _ sel
  simp only [layout] at pick child
  split at pick
  · rename_i ok
    simp only [gate,Bool.and_eq_true] at ok
    split at pick
    · have name : n = RemainingBudget.configCloneName := beq_iff_eq.mp (Bool.and_eq_true_iff.mp child).1
      obtain ⟨_,g,pc⟩ := clone_shape pick
      rw [g,name]
      exact ⟨configClone.capture,by decide,ok.1.2,pc⟩
    · have name : n = RemainingBudget.alphabetCloneName := beq_iff_eq.mp (Bool.and_eq_true_iff.mp child).1
      obtain ⟨_,g,pc⟩ := clone_shape pick
      rw [g,name]
      exact ⟨alphabetClone.capture,by decide,ok.2,pc⟩
    · contradiction
  · contradiction

def cloneCall (b : ReportHelpers.CheckedBody) (img : Array String) (w : World)
    (vs : List Val) (s : Store) : Option (Val × Store) := do
  let [a] := vs | none
  let (none,v) ← receiver s a | none
  let answer ← b.invoke img w (RemainingBudget.cloneFrame s v)
  return (answer,s)

theorem invokeClone {b : ReportHelpers.CheckedBody} {img : Array String} {i j : Nat}
    (w : Nat → World) (v : World) (below : i < j) (service : w i = v) (ok : b.check img = true)
    (vs : List Val) (s : Store) :
    ((clone b i vs s).filter (fun f => decide (f.callee < j))).bind (Frame.invoke w) =
      cloneCall b img v vs s := by
  unfold clone cloneCall
  split <;> try rfl
  rename_i a
  cases held : receiver s a with
  | none => rfl
  | some pair =>
    obtain ⟨key,x⟩ := pair
    cases key with
    | some _ => rfl
    | none =>
      simp only [Bind.bind,Option.bind_some,Pure.pure,Option.filter,decide_eq_true below,↓reduceIte,
        Frame.invoke,service,ReportHelpers.CheckedBody.invoke_eq ok,ReportHelpers.observe]
      cases run v b.code b.code.length 0 (RemainingBudget.cloneFrame s x) <;> rfl

theorem empty (img : Array String) : (layout img).world 0 = RemainingBudget.emptyWorld := by
  rw [Layout.world_unfold]
  rfl

theorem config (img : Array String) (ok : gate img = true) :
    (layout img).world 1 = RemainingBudget.cloneWorld img := by
  have pass : admitted img = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1
  have checked := (RemainingBudget.admitted_parts pass).2.2
  have top := (layout img).world_unfold 1
  rw [top]
  apply congrArg (fun op => World.mk (fun _ => 0) (fun _ => none) op)
  funext n vs s
  by_cases selected : (n == RemainingBudget.alphabetCloneName) = true
  · have step := invokeClone (b := alphabetClone) (j := 1) (layout img).world RemainingBudget.emptyWorld
      (by decide) (empty img) checked vs s
    simp only [Layout.step,Layout.permits,Layout.invoke,Layout.selected,layout,policy,
      Policy.child,Policy.outside,Policy.first,ok,RemainingBudget.cloneWorld,cloneCall,guard,selected,
      id, Bool.and_false, Bool.not_false,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte,
      Bind.bind,Option.bind_some,Pure.pure] at step ⊢
    exact step
  · simp [Layout.step,Layout.permits,Layout.invoke,Layout.selected,layout,policy,Policy.child,
      Policy.outside,Policy.first,RemainingBudget.cloneWorld,guard,selected]

theorem root (img : Array String) (ok : gate img = true) :
    (layout img).world 2 = RemainingBudget.world img := by
  have pass : admitted img = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).1
  have checked := (RemainingBudget.admitted_parts pass).2.1
  rw [Layout.world_unfold]
  apply congrArg (fun op => World.mk (RemainingBudget.world img).tagNumber (RemainingBudget.world img).const op)
  funext n vs s
  by_cases direct : n = RemainingBudget.configCloneName
  · subst n
    have step := invokeClone (b := configClone) (j := 2) (layout img).world (RemainingBudget.cloneWorld img)
      (by decide) (config img ok) checked vs s
    change ((if gate img then clone configClone 1 vs s else none).filter
      (fun f => decide (f.callee < 2))).bind (Frame.invoke (layout img).world) =
        cloneCall configClone img (RemainingBudget.cloneWorld img) vs s
    rw [ite_eq_left ok]
    exact step
  · by_cases ext : services.contains n = true
    · have outside : ((layout img).policy 2).outside n = true := by
        simp [layout,policy,Policy.outside,Policy.first,direct,List.contains_iff_mem.mp ext]
      have e := (layout img).outside_call outside vs s
      rw [Layout.world_unfold] at e
      exact e.trans (by change (if services.contains n then (RemainingBudget.world img).call n vs s else none) = _
                        rw [ite_eq_left ext]
                        rfl)
    · have neg : n ≠ RemainingBudget.millisName ∧ n ≠ RemainingBudget.convertName ∧ n ≠ RemainingBudget.unwrapName := by
        simpa [services,List.contains_iff_mem] using ext
      have miss : n ∉ services := fun h => ext (List.contains_iff_mem.mpr h)
      simp [Layout.step,Layout.permits,Layout.invoke,Layout.selected,layout,policy,Policy.child,
        Policy.outside,Policy.first,miss,RemainingBudget.world,direct,neg.1,neg.2.1,neg.2.2]

end RegexRel.OneReader.ClosedRegistry.Budget
