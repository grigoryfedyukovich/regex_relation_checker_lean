import RegexRel.OneReader.SizeSumActual
import RegexRel.OneReader.SizeRecProof
import RegexRel.OneReader.EscapeLiteralSteps

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size (Refusal)
open EscapeLiteral (Within)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def sliceIter (root : Nat) (path : List Nat) (i : Nat) :=
  Val.node "Iter" [.ref root path,.nat i]

def sliceInv (s : Store) (root : Nat) (path : List Nat) (values : List Val)
    (i total cap depth : Nat) : Prop :=
  sub (s root) path = some (.node "slice" values) ∧
    s 7 = sliceIter root path i ∧ s 5 = .nat total ∧ s 3 = .nat cap ∧ s 4 = .nat depth

abbrev SliceCost := Nat → Except Refusal Nat

def sliceSpec (cost : SliceCost) (cap : Nat) : Nat → Nat → List Val → Except Refusal Nat
  | _, total, [] => .ok total
  | i,total,_::vs => match cost i with
      | .error e => .error e
      | .ok n => if total+n ≤ cap then sliceSpec cost cap (i+1) (total+n) vs else .error .stateLimit

def SliceCalls (call : Dispatch) (cost : SliceCost) (root : Nat)
    (path : List Nat) (values : List Val) (cap depth : Nat) : Prop :=
  ∀ s i v, sub (s root) path = some (.node "slice" values) → values[i]? = some v →
    call "count_states" [.ref root (path++[i]),.nat cap,.nat (depth+1)] s = some (outcome (cost i),s)

theorem sliceFrame_inv (s : Store) (root : Nat) (path : List Nat) (values : List Val)
    (own cap depth fuel : Nat) (call : Dispatch) (outside : 100 ≤ root)
    (read : sub (s root) path = some (.node "slice" values))
    {P : Store → Prop}
    (rest : ∀ t, sliceInv t root path values 0 own cap depth →
      Within (sumWorld call) sumCode fuel 2 t P) :
    Within (sumWorld call) sumCode (fuel+2) 0
      (frame s [.nat own,.ref root path,.nat cap,.nat depth]) P := by
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  let a := frame s [.nat own,.ref root path,.nat cap,.nat depth]
  let t := (a.set 5 (.nat own)).set 6 (sliceIter root path 0)
  let u := t.set 7 (sliceIter root path 0)
  have h0 : advance (sumWorld call) sumCode[0] a = some (1,t) := by
    simp [a,t,frame4,sliceIter,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,
      store,locate,sub,put,End.next,sumWorld,lib,readRef,Store.set,slots,read]
  have h1 : advance (sumWorld call) sumCode[1] t = some (2,u) := by
    simp [t,u,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,Store.set]
  have inv : sliceInv u root path values 0 own cap depth := by
    simp [sliceInv,u,t,a,frame4,Store.set,slots,read]
  exact Within.back rfl (by decide) h0 (Within.back rfl (by decide) h1 (rest u inv))

end RegexRel.OneReader.SizeRec
