import RegexRel.OneReader.AnchorOuterSteps
namespace RegexRel.OneReader.AnchorReader
open RustAstAdapter (Expr Span)
open RustParserAnchors (nested validateAnchors checkPart AnchorError isAnchor)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def remaining (xs : List Expr) (idx : Nat) : Option AnchorError :=
  ((xs.drop idx).zipIdx idx).findSome? (checkPart xs.length)

theorem outer_done {img : Array String} {recurse : Val → Option Val}
    {s : Store} {xs : List Expr} {sp : Span} {idx : Nat}
    (owner : s 40 = vectorOwner "Concat" xs sp) (held : s 9 = enumCursor idx)
    (done : xs.length ≤ idx) (k : Nat) :
    (run (outerWorld img recurse) validateCode (k+4) 8 s).map (· 0) = some okay := by
  let w := outerWorld img recurse
  let t := (s.set 11 (.ref 9 [])).set 10 (.node "None" [])
  let u := t.set 12 (.nat 0)
  have h8 : advance w validateCode[8] s = some (9,t) := outer_next_empty owner held done
  have h9 : advance w validateCode[9] t = some (12,u) := by
    simp [t,u,w,advance,validateCode,disc,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,outerWorld,world,truth]
  have h12 : advance w validateCode[12] u = some (25,u.set 0 okay) := by rfl
  rw [run_next (c := validateCode[8]) rfl (by intro h; cases h) h8,
      run_next (c := validateCode[9]) rfl (by intro h; cases h) h9,
      run_next (c := validateCode[12]) rfl (by intro h; cases h) h12]
  rfl

theorem outer_diagnostic {img : Array String} {recurse : Val → Option Val}
    {s : Store} {xs : List Expr} {sp : Span} {idx : Nat} {x : Expr}
    (owner : s 40 = vectorOwner "Concat" xs sp)
    (held : s 14 = .ref 40 [0,0,idx]) (got : xs[idx]? = some x)
    (newOK : FrontendErrors.newCheck img = true)
    (unsupportedOK : FrontendErrors.unsupportedCheck img = true)
    (finish : Bool) (k : Nat) :
    (run (outerWorld img recurse) validateCode (k+3) (if finish then 19 else 16) s).map (· 0) =
      some (failure (if finish then endMsg else startMsg) x.span) := by
  let msg := if finish then endMsg else startMsg
  let e := FrontendErrors.error (.node "Unsupported" []) msg x.span.start x.span.stop FrontendErrors.absent
  have ext : FrontendErrors.unsupported img msg (spanVal x.span) = some e :=
    FrontendErrors.unsupported_exact newOK unsupportedOK msg x.span.start x.span.stop
  let w := outerWorld img recurse
  let t := (s.set (if finish then 25 else 23) (spanVal x.span)).set (if finish then 24 else 22) e
  have valid : (if finish then 19 else 16) < validateCode.length := by cases finish <;> decide +revert
  have h : advance w validateCode[if finish then 19 else 16] s =
      some (if finish then 21 else 20,t) := by
    cases finish <;>
      simp [msg,e] at ext <;>
      simp [t,w,msg,e,advance,outerWorld,outerCall,baseCall,validateCode,cp,l,a,call,assignAll,Rhs.eval,
        Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,owner,held,vectorOwner,vector,List.getElem?_map,got,
        encoded_span,unsupportedName,ext]
  cases finish with
  | false =>
    rw [run_next (c := validateCode[16]) rfl (by intro h; cases h) h]
    have h20 : advance w validateCode[20] t = some (25,t.set 0 (.node "Err" [e])) := by
      simp [t,w,msg,e,advance,validateCode,mk,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next]
    rw [run_next (c := validateCode[20]) rfl (by intro h; cases h) h20]
    rfl
  | true =>
    rw [run_next (c := validateCode[19]) rfl (by intro h; cases h) h]
    have h21 : advance w validateCode[21] t = some (25,t.set 0 (.node "Err" [e])) := by
      simp [t,w,msg,e,advance,validateCode,mk,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next]
    rw [run_next (c := validateCode[21]) rfl (by intro h; cases h) h21]
    rfl

theorem outer_part {img : Array String} {recurse : Val → Option Val}
    {s : Store} {xs : List Expr} {sp : Span} {idx : Nat} {x : Expr}
    (owner : s 40 = vectorOwner "Concat" xs sp)
    (held : s 9 = enumCursor (idx+1)) (vec : s 4 = .ref 40 [0,0])
    (index : s 13 = .nat idx) (part : s 14 = .ref 40 [0,0,idx])
    (got : xs[idx]? = some x) (item : idx < xs.length) (width : xs.length < word)
    (newOK : FrontendErrors.newCheck img = true)
    (unsupportedOK : FrontendErrors.unsupportedCheck img = true)
    (recur : recurse (encoded x) = some (readResult (nested x)))
    (k : Nat) (tail : Option AnchorError)
    (cont : ∀ k' s', k ≤ k' → s' 40 = vectorOwner "Concat" xs sp →
       s' 9 = enumCursor (idx+1) → s' 4 = .ref 40 [0,0] →
       (run (outerWorld img recurse) validateCode k' 8 s').map (· 0) = some (readResult tail)) :
    (run (outerWorld img recurse) validateCode (k+7) (dispatchExpr x) s).map (· 0) =
      some (readResult ((checkPart xs.length (x,idx)).or tail)) := by
  let w := outerWorld img recurse
  have shape : (∃ sp, x = .anchorStart sp) ∨ (∃ sp, x = .anchorEnd sp) ∨ dispatchExpr x = 13 := by
    cases x <;> simp [dispatchExpr]
  rcases shape with ⟨xp,rfl⟩ | ⟨xp,rfl⟩ | other
  · change (run w validateCode (k+7) 15 s).map (· 0) = _
    by_cases start : idx = 0
    · let t := s.set 17 (.bool true)
      have h15 : advance w validateCode[15] s = some (8,t) := by
        simp [t,w,advance,validateCode,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,binaryValue,binary,index,start]
      rw [run_next (c := validateCode[15]) rfl (by intro h; cases h) h15]
      simp only [checkPart,start,↓reduceIte,Option.none_or]
      exact cont (k+6) t (by omega) (by simpa [t,Store.set] using owner) (by simpa [t,Store.set] using held) (by simpa [t,Store.set] using vec)
    · have no : (idx == 0) = false := by simpa using start
      let t := s.set 17 (.bool false)
      have h15 : advance w validateCode[15] s = some (16,t) := by
        simp [t,w,advance,validateCode,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,binaryValue,binary,index,start,no]
      rw [run_next (c := validateCode[15]) rfl (by intro h; cases h) h15]
      have d := outer_diagnostic (recurse := recurse) (s := t) (x := .anchorStart xp)
        (by simpa [t,Store.set] using owner) (by simpa [t,Store.set] using part) got newOK unsupportedOK false (k+3)
      simpa [checkPart,start,readResult,Expr.span] using d
  · change (run w validateCode (k+7) 14 s).map (· 0) = _
    have good : idx+1 < word := by omega
    have idxLt : idx < 2^64 := by unfold word at good; omega
    have modword : (idx+1) % 18446744073709551616 = idx+1 := Nat.mod_eq_of_lt good
    have notOverflow : ¬ 2^64 ≤ idx+1 := Nat.not_le.mpr good
    have noOverflow : ¬18446744073709551615 ≤ idx := by unfold word at good; omega
    norm_num at idxLt notOverflow
    let t := s.set 20 (.node "" [.nat (idx+1),.bool false])
    let u := (t.set 19 (.nat (idx+1))).set 21 (.nat xs.length)
    have h14 : advance w validateCode[14] s = some (17,t) := by
      simp [t,w,advance,validateCode,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,index,wordBinary,modword,notOverflow,good,idxLt,noOverflow]
    have h17 : advance w validateCode[17] t = some (18,u) := by
      simp [t,u,w,advance,validateCode,cp,call,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
        outerWorld,outerCall,vecLenName,owner,vec,vectorOwner,vector]
    rw [run_next (c := validateCode[14]) rfl (by intro h; cases h) h14,
        run_next (c := validateCode[17]) rfl (by intro h; cases h) h17]
    by_cases last : idx+1 = xs.length
    · let v := u.set 18 (.bool true)
      have h18 : advance w validateCode[18] u = some (8,v) := by
        simp [v,u,w,advance,validateCode,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,binaryValue,binary,last]
      rw [run_next (c := validateCode[18]) rfl (by intro h; cases h) h18]
      simp only [checkPart,last,↓reduceIte,Option.none_or]
      exact cont (k+4) v (by omega) (by simpa [v,u,t,Store.set] using owner) (by simpa [v,u,t,Store.set] using held) (by simpa [v,u,t,Store.set] using vec)
    · have no : (idx+1 == xs.length) = false := by simpa using last
      let v := u.set 18 (.bool false)
      have h18 : advance w validateCode[18] u = some (19,v) := by
        simp [v,u,w,advance,validateCode,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,binaryValue,binary,last,no]
      rw [run_next (c := validateCode[18]) rfl (by intro h; cases h) h18]
      have d := outer_diagnostic (recurse := recurse) (s := v) (x := .anchorEnd xp)
        (by simpa [v,u,t,Store.set] using owner) (by simpa [v,u,t,Store.set] using part) got newOK unsupportedOK true (k+1)
      simpa [checkPart,last,readResult,Expr.span] using d
  · rw [other,checkPart_other xs idx x other]
    let t := s.set 27 (readResult (nested x))
    have h13 : advance w validateCode[13] s = some (22,t) := outer_recurse owner part got recur
    rw [run_next (c := validateCode[13]) rfl (by intro h; cases h) h13]
    cases e : nested x with
    | none =>
      let u := t.set 26 (.node "Continue" [.node "()" []])
      let v := u.set 28 (.nat 0)
      have h22 : advance w validateCode[22] t = some (23,u) := by
        simp [t,u,w,e,readResult,okay,advance,validateCode,call,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,outerWorld,outerCall,baseCall,branchName]
      have h23 : advance w validateCode[23] u = some (8,v) := by
        simp [v,u,w,advance,validateCode,disc,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,outerWorld,world,truth]
      rw [run_next (c := validateCode[22]) rfl (by intro h; cases h) h22,
        run_next (c := validateCode[23]) rfl (by intro h; cases h) h23]
      exact cont (k+4) v (by omega) (by simpa [v,u,t,Store.set] using owner) (by simpa [v,u,t,Store.set] using held) (by simpa [v,u,t,Store.set] using vec)
    | some err =>
      let u := t.set 26 (.node "Break" [readResult (some err)])
      let v := u.set 28 (.nat 1)
      let z := (v.set 29 (readResult (some err))).set 0 (readResult (some err))
      have h22 : advance w validateCode[22] t = some (23,u) := by
        simp [t,u,e,readResult,failure,w,advance,validateCode,call,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,outerWorld,outerCall,baseCall,branchName]
      have h23 : advance w validateCode[23] u = some (24,v) := by
        simp [v,u,w,advance,validateCode,disc,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,outerWorld,world,truth]
      have h24 : advance w validateCode[24] v = some (25,z) := by
        simp [v,u,z,readResult,failure,w,advance,validateCode,cp,call,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,outerWorld,outerCall,baseCall,residualName]
      rw [run_next (c := validateCode[22]) rfl (by intro h; cases h) h22,
        run_next (c := validateCode[23]) rfl (by intro h; cases h) h23,
        run_next (c := validateCode[24]) rfl (by intro h; cases h) h24]
      rfl

end RegexRel.OneReader.AnchorReader
