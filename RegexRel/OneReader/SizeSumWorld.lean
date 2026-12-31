import RegexRel.OneReader.SizeRecRun

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size (Refusal)

abbrev Dispatch := String → List Val → Store → Option (Val × Store)
abbrev ChildCost := Val → Except Refusal Nat

def sumWorld (call : Dispatch) : World := ⟨tagNumber,constant,lib call⟩
def sumOwner : Nat := 100
def sumIter (i : Nat) := Val.node "Iter" [.ref sumOwner [],.nat i]
def sumFrame (values : List Val) (own cap depth : Nat) : Store :=
  (((Store.set (fun _ => Val.released) sumOwner (.node "slice" values)).set 1 (.nat own)).set 2
    (.ref sumOwner [])).set 3 (.nat cap) |>.set 4 (.nat depth)

def sumInv (s : Store) (values : List Val) (i total cap depth : Nat) : Prop :=
  s sumOwner = .node "slice" values ∧ s 7 = sumIter i ∧ s 5 = .nat total ∧
    s 3 = .nat cap ∧ s 4 = .nat depth

/-- Value-level fold specification matching the actual sum_states loop.
It does not check the initial total on empty input; its caller does so.
Every nonempty step checks overflow and the configured cap. -/
def sumSpec (cost : ChildCost) (cap total : Nat) : List Val → Except Refusal Nat
  | [] => .ok total
  | v::vs => match cost v with
      | .error e => .error e
      | .ok n => if total+n ≤ cap then sumSpec cost cap (total+n) vs else .error .stateLimit

/-- A read-only first-party child call contract, at the actual selected
slice path and updated depth. Not an overall sum result hypothesis. -/
def SumCalls (call : Dispatch) (cost : ChildCost) (values : List Val)
    (cap depth : Nat) : Prop :=
  ∀ s i v, s sumOwner = .node "slice" values → values[i]? = some v →
    call "count_states" [.ref sumOwner [i],.nat cap,.nat (depth+1)] s =
      some (outcome (cost v),s)

def runSum (img : Array String) (fuel : Nat) (call : Dispatch)
    (values : List Val) (own cap depth : Nat) : Option Val :=
  if sumCheck img then (run (sumWorld call) sumCode fuel 0 (sumFrame values own cap depth)).map (· 0)
  else none

theorem sumFrame_inv (values : List Val) (own cap depth : Nat) (call : Dispatch)
    {P : Store → Prop}
    (rest : ∀ s, sumInv s values 0 own cap depth → Returns (sumWorld call) sumCode 2 s P) :
    Returns (sumWorld call) sumCode 0 (sumFrame values own cap depth) P := by
  let s := sumFrame values own cap depth
  let t := (s.set 5 (.nat own)).set 6 (sumIter 0)
  let u := t.set 7 (sumIter 0)
  have h0 : advance (sumWorld call) sumCode[0] s = some (1,t) := by
    simp [s,t,sumFrame,sumOwner,sumIter,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,
      store,locate,sub,put,End.next,sumWorld,lib,readRef,Store.set]
  have h1 : advance (sumWorld call) sumCode[1] t = some (2,u) := by
    simp [t,u,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,Store.set]
  have inv : sumInv u values 0 own cap depth := by
    simp [sumInv,u,t,s,sumFrame,sumOwner,Store.set]
  exact Returns.back rfl (by decide) h0 (Returns.back rfl (by decide) h1 (rest u inv))

end RegexRel.OneReader.SizeRec
