import RegexRel.OneReader.RelocateBuilderSelect
import RegexRel.OneReader.RelocateBuilderLibrary

/-! The distinct library operations reached by the Builder captures. The
contract specifies only live vector and iterator operations and acknowledgement
of the captured drop. Every first-party operation remains a selected frame. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedRegistry
open BuilderLeaves (vec unit)
open BuilderRec (iterVal)
open Decimal (bound)
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

inductive BuilderPrimitive
  | newStates | newEpsilons | newTransitions
  | len | pushState | pushEpsilon | pushTransition | indexState
  | derefExprs | iterSlice | iterVec | iterIdentity | iterNext
  | rangeInto | rangeNext | drop

def BuilderPrimitive.name : BuilderPrimitive → String
  | .newStates => "Vec::<State>::new"
  | .newEpsilons => "<Vec<usize> as Default>::default"
  | .newTransitions => "<Vec<Transition> as Default>::default"
  | .len => "Vec::<State>::len"
  | .pushState => "Vec::<State>::push"
  | .pushEpsilon => "Vec::<usize>::push"
  | .pushTransition => "Vec::<Transition>::push"
  | .indexState => "<Vec<State> as IndexMut<usize>>::index_mut"
  | .derefExprs => "<Vec<Expr> as Deref>::deref"
  | .iterSlice => "core::slice::<impl [Expr]>::iter"
  | .iterVec => "<&Vec<Expr> as IntoIterator>::into_iter"
  | .iterIdentity => "<std::slice::Iter<'_, Expr> as IntoIterator>::into_iter"
  | .iterNext => "<std::slice::Iter<'_, Expr> as Iterator>::next"
  | .rangeInto => "<std::ops::Range<usize> as IntoIterator>::into_iter"
  | .rangeNext => "<std::ops::Range<usize> as Iterator>::next"
  | .drop => "@drop"

def primitiveNullary (v : Val) : List Val → Store → Option (Val × Store)
  | [],s => some (v,s)
  | _,_ => none

def primitiveUnary (k : Val → Store → Option (Val × Store)) : List Val → Store → Option (Val × Store)
  | [x],s => k x s
  | _,_ => none

def primitiveBinary (k : Val → Val → Store → Option (Val × Store)) : List Val → Store → Option (Val × Store)
  | [x,y],s => k x y s
  | _,_ => none

def vecIndexCall (x : Val) : Val → Store → Option (Val × Store)
  | .nat i,s => BuilderLeaves.indexMut s x i
  | _,_ => none

def iterIdentityCall : Val → Store → Option (Val × Store)
  | i@(.node "Iter" _),s => some (i,s)
  | _,_ => none

def rangeIntoCall : Val → Store → Option (Val × Store)
  | r@(.node "Range" [.nat a,.nat b]),s => do
      guard (a < bound ∧ b < bound)
      return (r,s)
  | _,_ => none

def builderRetire : Val → Val → Store → Option (Val × Store)
  | .ref ..,.node "CharSet" [.node "slice" _],s => some (unit,s)
  | _,_,_ => none

def BuilderPrimitive.apply : BuilderPrimitive → List Val → Store → Option (Val × Store)
  | .newStates | .newEpsilons | .newTransitions => primitiveNullary (vec [])
  | .len => primitiveUnary builderLen
  | .pushState | .pushEpsilon | .pushTransition => primitiveBinary fun x y s => BuilderLeaves.pushVec s x y
  | .indexState => primitiveBinary vecIndexCall
  | .derefExprs => primitiveUnary (sliceReceiver false)
  | .iterSlice | .iterVec => primitiveUnary (sliceReceiver true)
  | .iterIdentity => primitiveUnary iterIdentityCall
  | .iterNext => primitiveUnary exprNext
  | .rangeInto => primitiveUnary rangeIntoCall
  | .rangeNext => primitiveUnary Relocate.rangeNext
  | .drop => primitiveBinary builderRetire

def BuilderPrimitive.forBody : BuilderBody → List BuilderPrimitive
  | .entry => [.newStates]
  | .stateDefault => [.newEpsilons,.newTransitions]
  | .state => [.len,.pushState]
  | .epsilon => [.indexState,.pushEpsilon]
  | .transition => [.indexState,.pushTransition,.drop]
  | .empty => []
  | .build => [.derefExprs,.iterSlice,.iterVec,.iterIdentity,.iterNext]
  | .repeat => [.rangeInto,.rangeNext]

theorem BuilderPrimitive.outside (p : BuilderPrimitive) : nested.outside p.name = true := by cases p <;> decide

private theorem nullary_moves {ρ : Map} {s S t : Store} {v out : Val} {xs ys : List Val}
    (rel : Rel ρ s S) (same : SameL ρ xs ys) (value : Same ρ v v)
    (old : primitiveNullary v xs s = some (out,t)) :
    ∃ V T, primitiveNullary v ys S = some (V,T) ∧ Same ρ out V ∧ Rel ρ t T ∧ Kept ρ S T := by
  cases same with
  | nil =>
    cases Option.some.inj old
    exact ⟨_,_,rfl,value,rel,Kept.refl rel⟩
  | cons => contradiction

private theorem unary_moves {ρ : Map} {s S t : Store} {out : Val} {xs ys : List Val}
    (_rel : Rel ρ s S) (same : SameL ρ xs ys) {k : Val → Store → Option (Val × Store)}
    (move : ∀ x y, Same ρ x y → k x s = some (out,t) →
      ∃ V T, k y S = some (V,T) ∧ Same ρ out V ∧ Rel ρ t T ∧ Kept ρ S T)
    (old : primitiveUnary k xs s = some (out,t)) :
    ∃ V T, primitiveUnary k ys S = some (V,T) ∧ Same ρ out V ∧ Rel ρ t T ∧ Kept ρ S T := by
  obtain _ | ⟨head,_ | ⟨other,rest⟩⟩ := same
  · contradiction
  · exact move _ _ head old
  · contradiction

private theorem binary_moves {ρ : Map} {s S t : Store} {out : Val} {xs ys : List Val}
    (_rel : Rel ρ s S) (same : SameL ρ xs ys) {k : Val → Val → Store → Option (Val × Store)}
    (move : ∀ x y a b, Same ρ x y → Same ρ a b → k x a s = some (out,t) →
      ∃ V T, k y b S = some (V,T) ∧ Same ρ out V ∧ Rel ρ t T ∧ Kept ρ S T)
    (old : primitiveBinary k xs s = some (out,t)) :
    ∃ V T, primitiveBinary k ys S = some (V,T) ∧ Same ρ out V ∧ Rel ρ t T ∧ Kept ρ S T := by
  obtain _ | ⟨ref,_ | ⟨item,_ | ⟨other,rest⟩⟩⟩ := same
  · contradiction
  · contradiction
  · exact move _ _ _ _ ref item old
  · contradiction

private theorem index_call_moves {ρ : Map} {s S t : Store} {x y a b out : Val}
    (rel : Rel ρ s S) (same : Same ρ x y) (item : Same ρ a b)
    (old : vecIndexCall x a s = some (out,t)) :
    ∃ V T, vecIndexCall y b S = some (V,T) ∧ Same ρ out V ∧ Rel ρ t T ∧ Kept ρ S T := by
  cases item <;> try contradiction
  exact builder_index_moves rel same old

private theorem iter_identity_moves {ρ : Map} {s S t : Store} {x y out : Val}
    (rel : Rel ρ s S) (same : Same ρ x y) (old : iterIdentityCall x s = some (out,t)) :
    ∃ V T, iterIdentityCall y S = some (V,T) ∧ Same ρ out V ∧ Rel ρ t T ∧ Kept ρ S T := by
  unfold iterIdentityCall at old
  split at old
  · rename_i fields
    cases Option.some.inj old
    cases same with
    | node _ vals => exact ⟨_,_,rfl,.node _ vals,rel,Kept.refl rel⟩
  · contradiction

private theorem range_into_moves {ρ : Map} {s S t : Store} {x y out : Val}
    (rel : Rel ρ s S) (same : Same ρ x y) (old : rangeIntoCall x s = some (out,t)) :
    ∃ V T, rangeIntoCall y S = some (V,T) ∧ Same ρ out V ∧ Rel ρ t T ∧ Kept ρ S T := by
  unfold rangeIntoCall at old
  split at old
  · rename_i a b
    simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at old
    obtain ⟨_,valid,rfl,rfl⟩ := old
    cases same with
    | node _ vals =>
      obtain _ | ⟨head,_ | ⟨tail,last⟩⟩ := vals
      cases head
      cases tail
      cases last
      exact ⟨_,_,by simp [rangeIntoCall,valid],.node _ (.cons (.nat _) (.cons (.nat _) .nil)),rel,Kept.refl rel⟩
  · contradiction

private theorem retire_moves {ρ : Map} {s S t : Store} {x y a b out : Val}
    (rel : Rel ρ s S) (same : Same ρ x y) (item : Same ρ a b) (old : builderRetire x a s = some (out,t)) :
    ∃ V T, builderRetire y b S = some (V,T) ∧ Same ρ out V ∧ Rel ρ t T ∧ Kept ρ S T := by
  unfold builderRetire at old
  split at old
  · cases Option.some.inj old
    cases same with
    | ref _ pair =>
      cases item with
      | node _ fields =>
        obtain _ | ⟨head,tail⟩ := fields
        cases tail
        cases head with
        | node _ classes => exact ⟨_,_,rfl,.node _ .nil,rel,Kept.refl rel⟩
  · contradiction

theorem BuilderPrimitive.moves (p : BuilderPrimitive) {ρ : Map} (fit : ρ.Fit)
    {s S t : Store} {xs ys : List Val} {v : Val}
    (rel : Rel ρ s S) (same : SameL ρ xs ys) (old : p.apply xs s = some (v,t)) :
    ∃ V T, p.apply ys S = some (V,T) ∧ Same ρ v V ∧ Rel ρ t T ∧ Kept ρ S T := by
  cases p with
  | newStates | newEpsilons | newTransitions => exact nullary_moves rel same (.node _ .nil) old
  | pushState | pushEpsilon | pushTransition => exact binary_moves rel same (fun _ _ _ _ => builder_push_moves fit rel) old
  | indexState => exact binary_moves rel same (fun _ _ _ _ => index_call_moves rel) old
  | drop => exact binary_moves rel same (fun _ _ _ _ => retire_moves rel) old
  | len => exact unary_moves rel same (fun _ _ => builder_len_moves rel) old
  | derefExprs | iterSlice | iterVec => exact unary_moves rel same (fun _ _ => builder_slice_receiver_moves rel) old
  | iterIdentity => exact unary_moves rel same (fun _ _ => iter_identity_moves rel) old
  | iterNext => exact unary_moves rel same (fun _ _ => expr_next_moves fit rel) old
  | rangeInto => exact unary_moves rel same (fun _ _ => range_into_moves rel) old
  | rangeNext => exact unary_moves rel same (fun _ _ => range_next_moves fit rel) old

end RegexRel.OneReader.Relocate
