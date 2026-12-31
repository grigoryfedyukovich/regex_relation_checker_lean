import RegexRel.OneReader.AnchorOuter
namespace RegexRel.OneReader.AnchorReader
open RustAstAdapter (Expr Span)
open RustParserAnchors (nested validateAnchors checkPart AnchorError isAnchor)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def enumCursor (idx : Nat) : Val := enum (.ref 40 [0,0]) idx
def word := 2^64
def outerAfter (w : World) (pc : Nat) (s : Store) : Store :=
  ((validateCode[pc]?.bind fun c => advance w c s).map Prod.snd).getD s

theorem outer_next_empty {img : Array String} {recurse : Val → Option Val}
    {s : Store} {xs : List Expr} {sp : Span} {idx : Nat}
    (owner : s 40 = vectorOwner "Concat" xs sp) (held : s 9 = enumCursor idx)
    (done : xs.length ≤ idx) :
    advance (outerWorld img recurse) validateCode[8] s =
      some (9,(s.set 11 (.ref 9 [])).set 10 (.node "None" [])) := by
  have no := Nat.not_lt.mpr done
  change advance (outerWorld img recurse) ⟨[rf 11 9],call 10 endIterName [a 11] 9⟩ s = _
  simp [advance,outerWorld,outerCall,rf,l,call,a,assignAll,Rhs.eval,Arg.eval,load,store,
    locate,walk,sub,put,Store.set,End.next,owner,held,vectorOwner,vector,enumCursor,enum,no]

theorem outer_next_item {img : Array String} {recurse : Val → Option Val}
    {s : Store} {xs : List Expr} {sp : Span} {idx : Nat}
    (owner : s 40 = vectorOwner "Concat" xs sp) (held : s 9 = enumCursor idx)
    (item : idx < xs.length) :
    let t := ((s.set 11 (.ref 9 [])).set 9 (enumCursor (idx+1))).set 10
      (.node "Some" [.node "" [.nat idx,.ref 40 [0,0,idx]]])
    advance (outerWorld img recurse) validateCode[8] s = some (9,t) := by
  change advance (outerWorld img recurse) ⟨[rf 11 9],call 10 endIterName [a 11] 9⟩ s = _
  simp [advance,outerWorld,outerCall,rf,l,call,a,assignAll,Rhs.eval,Arg.eval,load,store,
    locate,walk,sub,put,Store.set,End.next,owner,held,vectorOwner,vector,enumCursor,enum,item]

def discrExpr : Expr → Nat
  | .empty _ => 0 | .literal .. => 1 | .charSet .. => 2
  | .concat .. => 3 | .alt .. => 4 | .repeat .. => 5
  | .anchorStart _ => 6 | .anchorEnd _ => 7

def dispatchExpr : Expr → Nat
  | .anchorStart _ => 15
  | .anchorEnd _ => 14
  | _ => 13

def itemStore (s : Store) (idx : Nat) (x : Expr) : Store :=
  (((s.set 13 (.nat idx)).set 14 (.ref 40 [0,0,idx])).set 15
    (.ref 40 [0,0,idx,0])).set 16 (.nat (discrExpr x))

theorem outer_dispatch {img : Array String} {recurse : Val → Option Val}
    {s : Store} {xs : List Expr} {sp : Span} {idx : Nat} {x : Expr}
    (owner : s 40 = vectorOwner "Concat" xs sp)
    (held : s 10 = .node "Some" [.node "" [.nat idx,.ref 40 [0,0,idx]]])
    (got : xs[idx]? = some x) :
    advance (outerWorld img recurse) validateCode[11] s =
      some (dispatchExpr x,itemStore s idx x) := by
  cases x <;>
    simp [advance,outerWorld,world,validateCode,disc,cp,rf,l,a,assignAll,Rhs.eval,Arg.eval,load,store,
      locate,walk,sub,put,Store.set,End.next,truth,owner,held,vectorOwner,vector,List.getElem?_map,got,encoded,
      dispatchExpr,itemStore,discrExpr,encode_repeat]

theorem outer_recurse {img : Array String} {recurse : Val → Option Val}
    {s : Store} {xs : List Expr} {sp : Span} {idx : Nat} {x : Expr} {out : Val}
    (owner : s 40 = vectorOwner "Concat" xs sp)
    (held : s 14 = .ref 40 [0,0,idx])
    (got : xs[idx]? = some x) (ran : recurse (encoded x) = some out) :
    advance (outerWorld img recurse) validateCode[13] s =
      some (22,s.set 27 out) := by
  change advance (outerWorld img recurse) ⟨[],call 27 recurseName [a 14] 22⟩ s = _
  simp [advance,outerWorld,outerCall,recurseName,baseCall,call,a,l,assignAll,Rhs.eval,Arg.eval,load,store,
    locate,walk,sub,put,Store.set,End.next,owner,held,vectorOwner,vector,got,ran,List.getElem?_map]

theorem checkPart_other (xs : List Expr) (idx : Nat) (x : Expr)
    (kind : dispatchExpr x = 13) : checkPart xs.length (x,idx) = nested x := by
  cases x <;> simp [dispatchExpr,checkPart] at kind ⊢

theorem encoded_span (x : Expr) : sub (encoded x) [1] = some (spanVal x.span) := by
  cases x <;> simp [encoded,encode_repeat,sub,Expr.span]

end RegexRel.OneReader.AnchorReader
