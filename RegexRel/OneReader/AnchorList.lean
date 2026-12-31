import RegexRel.OneReader.AnchorProof

namespace RegexRel.OneReader.AnchorReader
open RustAstAdapter (Expr Span)
open RustParserAnchors (nested isAnchor AnchorError)
open RustSourceCandidates (subexprs)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def vector (xs : List Expr) := Val.node "slice" (xs.map encoded)
def vectorOwner (kind : String) (xs : List Expr) (sp : Span) :=
  Val.node "Expr" [.node kind [vector xs],spanVal sp]
def cursor (idx : Nat) := iter (.ref 40 [0,0]) idx
def listResult (xs : List Expr) : Option AnchorError := xs.findSome? nested

theorem nested_flat (xs : List Expr) :
    ((xs.flatMap subexprs).find? isAnchor).map
      (fun found => (⟨.nested,found.span⟩ : AnchorError)) = listResult xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,listResult,List.findSome?_cons,List.find?_append,nested]
    cases first : (subexprs x).find? isAnchor with
    | none => simpa [first,listResult,nested] using ih
    | some a => simp [first,listResult,nested]

theorem nested_concat (xs : List Expr) (sp : Span) :
    nested (.concat xs sp) = listResult xs := by
  simpa [nested,subexprs,isAnchor] using nested_flat xs

theorem nested_alt (xs : List Expr) (sp : Span) :
    nested (.alt xs sp) = listResult xs := by
  simpa [nested,subexprs,isAnchor] using nested_flat xs

theorem next_empty {img : Array String} {recurse : Val → Option Val}
    {s : Store} {xs : List Expr} {kind : String} {sp : Span} {idx : Nat}
    (owner : s 40 = vectorOwner kind xs sp) (iterHeld : s 9 = cursor idx)
    (done : xs.length ≤ idx) :
    advance (world img recurse) nestedCode[9] s =
      some (10, (s.set 11 (.ref 9 [])).set 10 (.node "None" [])) := by
  have no := Nat.not_lt.mpr done
  change advance (world img recurse)
    ⟨[rf 11 9],call 10 nextName [a 11] 10⟩ s = _
  simp [advance,world,baseCall,nestedCode,rf,l,call,a,assignAll,Rhs.eval,Arg.eval,load,store,
    locate,walk,sub,put,Store.set,End.next,owner,iterHeld,vectorOwner,vector,cursor,iter,no]

theorem next_item {img : Array String} {recurse : Val → Option Val}
    {s : Store} {xs : List Expr} {kind : String} {sp : Span} {idx : Nat}
    (owner : s 40 = vectorOwner kind xs sp) (iterHeld : s 9 = cursor idx)
    (haveItem : idx < xs.length) :
    let t := ((s.set 11 (.ref 9 [])).set 9 (cursor (idx+1))).set 10
        (.node "Some" [.ref 40 [0,0,idx]])
    advance (world img recurse) nestedCode[9] s = some (10,t) := by
  change advance (world img recurse)
    ⟨[rf 11 9],call 10 nextName [a 11] 10⟩ s = _
  simp [advance,world,baseCall,rf,l,call,a,assignAll,Rhs.eval,Arg.eval,load,store,
    locate,walk,sub,put,Store.set,End.next,owner,iterHeld,vectorOwner,vector,cursor,iter,haveItem]

theorem recurse_item {img : Array String} {recurse : Val → Option Val}
    {s : Store} {xs : List Expr} {kind : String} {sp : Span} {idx : Nat} {x : Expr} {out : Val}
    (owner : s 40 = vectorOwner kind xs sp)
    (held : s 10 = .node "Some" [.ref 40 [0,0,idx]])
    (got : xs[idx]? = some x) (ran : recurse (encoded x) = some out) :
    advance (world img recurse) nestedCode[12] s =
      some (14, (s.set 13 (.ref 40 [0,0,idx])).set 15 out) := by
  change advance (world img recurse) ⟨[cp 13 10 [.variant "Some",.field 0]],call 15 recurseName [a 13] 14⟩ s = _
  simp [advance,world,baseCall,cp,l,call,a,assignAll,Rhs.eval,Arg.eval,load,store,
    locate,walk,sub,put,Store.set,End.next,owner,held,vectorOwner,vector,got,ran,List.getElem?_map]

theorem list_loop {img : Array String} {recurse : Val → Option Val}
    {xs : List Expr} {kind : String} {sp : Span}
    (recs : ∀ x ∈ xs, recurse (encoded x) = some (readResult (nested x)))
    (n k idx : Nat) (s : Store) (owner : s 40 = vectorOwner kind xs sp)
    (iterHeld : s 9 = cursor idx) (bound : xs.length ≤ idx+n) :
    (run (world img recurse) nestedCode (k+5*n+7) 9 s).map (· 0) =
      some (readResult (listResult (xs.drop idx))) := by
  let w := world img recurse
  induction n generalizing idx s with
  | zero =>
    have done : xs.length ≤ idx := by omega
    rw [List.drop_eq_nil_of_le done]
    let t := (s.set 11 (.ref 9 [])).set 10 (.node "None" [])
    let u := t.set 12 (.nat 0)
    have h9 : advance w nestedCode[9] s = some (10,t) := next_empty owner iterHeld done
    have h10 : advance w nestedCode[10] t = some (13,u) := by
      simp [t,u,w,advance,nestedCode,disc,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,world,truth]
    have h13 : advance w nestedCode[13] u = some (17,u.set 0 okay) := by rfl
    rw [run_next (c := nestedCode[9]) rfl (by decide) h9,
      run_next (c := nestedCode[10]) rfl (by decide) h10,
      run_next (c := nestedCode[13]) rfl (by decide) h13]
    rfl
  | succ n ih =>
    by_cases done : xs.length ≤ idx
    · rw [List.drop_eq_nil_of_le done]
      let t := (s.set 11 (.ref 9 [])).set 10 (.node "None" [])
      let u := t.set 12 (.nat 0)
      have h9 : advance w nestedCode[9] s = some (10,t) := next_empty owner iterHeld done
      have h10 : advance w nestedCode[10] t = some (13,u) := by
        simp [t,u,w,advance,nestedCode,disc,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,world,truth]
      have h13 : advance w nestedCode[13] u = some (17,u.set 0 okay) := by rfl
      rw [run_next (c := nestedCode[9]) rfl (by decide) h9,
        run_next (c := nestedCode[10]) rfl (by decide) h10,
        run_next (c := nestedCode[13]) rfl (by decide) h13]
      rfl
    have item : idx < xs.length := by omega
    let x := xs[idx]
    have got : xs[idx]? = some x := List.getElem?_eq_getElem item
    have mem : x ∈ xs := List.getElem_mem item
    have callee := recs x mem
    let t := ((s.set 11 (.ref 9 [])).set 9 (cursor (idx+1))).set 10 (.node "Some" [.ref 40 [0,0,idx]])
    let u := t.set 12 (.nat 1)
    let v := (u.set 13 (.ref 40 [0,0,idx])).set 15 (readResult (nested x))
    have h9 : advance w nestedCode[9] s = some (10,t) := next_item owner iterHeld item
    have h10 : advance w nestedCode[10] t = some (12,u) := by
      simp [t,u,w,advance,nestedCode,disc,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,world,truth]
    have h12 : advance w nestedCode[12] u = some (14,v) := by
      exact recurse_item (by simpa [u,t,Store.set] using owner) (by simp [u,t,Store.set]) got callee
    rw [show k+5*(n+1)+7 = (k+5*n+7)+5 by omega, List.drop_eq_getElem_cons item]
    change _ = some (readResult (listResult (x :: xs.drop (idx+1))))
    rw [run_next (c := nestedCode[9]) rfl (by decide) h9,
      run_next (c := nestedCode[10]) rfl (by decide) h10,
      run_next (c := nestedCode[12]) rfl (by decide) h12]
    cases e : nested x with
    | none =>
      let q := v.set 14 (.node "Continue" [.node "()" []])
      let r := q.set 16 (.nat 0)
      have h14 : advance w nestedCode[14] v = some (15,q) := by
        simp [v,q,e,readResult,okay,w,world,baseCall,advance,nestedCode,call,a,l,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next]
      have h15 : advance w nestedCode[15] q = some (9,r) := by
        simp [q,r,w,world,advance,nestedCode,disc,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth]
      rw [run_next (c := nestedCode[14]) rfl (by decide) h14,
        run_next (c := nestedCode[15]) rfl (by decide) h15]
      simp only [listResult,List.findSome?_cons,e]
      exact ih (idx+1) r (by simpa [r,q,v,u,t,Store.set] using owner)
        (by simp [r,q,v,u,t,Store.set]) (by omega)
    | some err =>
      let q := v.set 14 (.node "Break" [readResult (some err)])
      let r := q.set 16 (.nat 1)
      let z := (r.set 17 (readResult (some err))).set 0 (readResult (some err))
      have h14 : advance w nestedCode[14] v = some (15,q) := by
        simp [v,q,e,readResult,failure,w,world,baseCall,advance,nestedCode,call,a,l,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next]
      have h15 : advance w nestedCode[15] q = some (16,r) := by
        simp [q,r,w,world,advance,nestedCode,disc,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth]
      have h16 : advance w nestedCode[16] r = some (17,z) := by
        simp [r,q,z,readResult,failure,w,world,baseCall,advance,nestedCode,call,cp,a,l,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next]
      rw [run_next (c := nestedCode[14]) rfl (by decide) h14,
        run_next (c := nestedCode[15]) rfl (by decide) h15,
        run_next (c := nestedCode[16]) rfl (by decide) h16]
      simp only [listResult,List.findSome?_cons,e]
      rfl

end RegexRel.OneReader.AnchorReader
