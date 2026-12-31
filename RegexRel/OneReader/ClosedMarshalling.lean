import RegexRel.OneReader.ClosedBodySelector
import RegexRel.OneReader.ClosedCallbackScope
import RegexRel.OneReader.Promotions

/-! Exact singleton array packet at the NFA entry, and checked static
promotions used by literal parsing, report generation and validation. -/
namespace RegexRel.OneReader.ClosedRegistry
open ClosedCallbacks ClosedImage ValueMemory
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def normalizeSeeds (n : String) (args : List Val) : List Val :=
  match n,args with
  | "<I as IntoIterator>::into_iter",[.node "[]" [.nat i]] => [.node "slice" [.nat i]]
  | _,_ => args

theorem singleton_seed (i : Nat) (s : Store) (invoke : Nat → Invoke) :
    ((program pinnedScalarFormat 0 seedIntoName
      (normalizeSeeds seedIntoName [.node "[]" [.nat i]]) s).scope 0 (fun _ => false)).run invoke =
      some (.node "SeedIter" [.node "slice" [.nat i]],s,[]) := by rfl

theorem seed_slice (xs : List Val) :
    normalizeSeeds seedIntoName [.node "slice" xs] = [.node "slice" xs] := by rfl

def staticOwner : String → Option (String × Promotions.Id)
  | "report_from_match_outcome" =>
    some ("analysis::report_from_match_outcome::promoted[0]",.reportVerdict)
  | "validate_match_witness" =>
    some ("analysis::validate_match_witness::promoted[0]",.validationVerdict)
  | "Parser::<'_>::literal_expr" =>
    some ("parser::Parser::<'_>::literal_expr::promoted[0]",.literalAlphabet)
  | "check_group_depth" =>
    some ("parser::check_group_depth::promoted[0]",.groupLimit)
  | _ => none

def staticSlot : Promotions.Id → Nat
  | .groupLimit => 80
  | _ => 199

def staticConstant (owner : String) (fallback : String → Option Val) (key : String) : Option Val :=
  match staticOwner owner with
  | some (name,id) => if key = name then some (.ref (staticSlot id) []) else fallback key
  | none => fallback key

theorem static_reference {owner name id} (bound : staticOwner owner = some (name,id))
    (fallback : String → Option Val) : staticConstant owner fallback name = some (.ref (staticSlot id) []) := by
  simp [staticConstant,bound]

def withStatic (pin img : Array String) (n : String) (f : Frame) : Option Frame := do
  match staticOwner n with
  | none => return f
  | some (_,id) =>
    let b ← directBody pin img n
    guard (b.locals.all fun l => decide (l.1 < staticSlot id))
    guard (Promotions.check img #[] id)
    let t ← Promotions.runChecked img #[] id (fun _ => .released)
    return {f with initial := f.initial.set (staticSlot id) (t 1)}

theorem withStatic_code {pin img n f g} (got : withStatic pin img n f = some g) :
    g.code = f.code ∧ g.pc = f.pc ∧ g.finish = f.finish := by
  unfold withStatic at got
  split at got
  · cases Option.some.inj got
    exact ⟨rfl,rfl,rfl⟩
  · simp only [Bind.bind,Option.bind_eq_some_iff] at got
    obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := got
    cases Option.some.inj eq
    exact ⟨rfl,rfl,rfl⟩

theorem withStatic_exact {pin img n f g key id}
    (which : staticOwner n = some (key,id)) (got : withStatic pin img n f = some g) :
    Promotions.check img #[] id = true ∧ g.initial (staticSlot id) = id.value ∧
    (∀ i, i ≠ staticSlot id → g.initial i = f.initial i) ∧
    ∃ b, directBody pin img n = some b ∧ (∀ l ∈ b.locals, l.1 < staticSlot id) ∧
      staticSlot id < ClosedStack.width b := by
  simp only [withStatic,which,Bind.bind,Option.bind_eq_some_iff] at got
  obtain ⟨b,loaded,_,privateCell,_,gate,t,ran,eq⟩ := got
  have accepted : Promotions.check img #[] id = true := by
    cases h : Promotions.check img #[] id <;> simp [guard,h] at gate ⊢
  have space : (b.locals.all fun l => decide (l.1 < staticSlot id)) = true := by
    cases h : (b.locals.all fun l => decide (l.1 < staticSlot id)) <;> simp [guard,h] at privateCell ⊢
  have exactValue := Promotions.checked_exact img #[] id (fun _ => .released) accepted
  rw [ran] at exactValue
  have value : t 1 = id.value := congrArg Prod.fst (Option.some.inj exactValue)
  cases Option.some.inj eq
  refine ⟨accepted,by simp [Store.set,value],fun i hi => by simp [Store.set,hi],
    b,loaded,fun l hl => of_decide_eq_true (List.all_eq_true.mp space _ hl),?_⟩
  exact Nat.lt_trans (by cases id <;> decide : staticSlot id < 200) (ClosedStack.cast_private b)

end RegexRel.OneReader.ClosedRegistry
