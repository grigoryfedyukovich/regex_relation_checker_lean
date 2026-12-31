import RegexRel.OneReader.AnchorOuterLoop
namespace RegexRel.OneReader.AnchorReader
open RustAstAdapter (Expr Span)
open RustParserAnchors (nested validateAnchors checkPart AnchorError isAnchor)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem outer_loop_done {img : Array String} {recurse : Val → Option Val}
    {s : Store} {xs : List Expr} {sp : Span} {idx : Nat}
    (owner : s 40 = vectorOwner "Concat" xs sp) (held : s 9 = enumCursor idx)
    (done : xs.length ≤ idx) (fuel : Nat) (bound : 4 ≤ fuel) :
    (run (outerWorld img recurse) validateCode fuel 8 s).map (· 0) =
      some (readResult (remaining xs idx)) := by
  have proof := outer_done owner held done (fuel-4) (img := img) (recurse := recurse)
  rw [show fuel-4+4=fuel by omega] at proof
  simpa [remaining,List.drop_eq_nil_of_le done,readResult] using proof

theorem outer_loop {img : Array String} {recurse : Val → Option Val}
    {xs : List Expr} {sp : Span}
    (newOK : FrontendErrors.newCheck img = true)
    (unsupportedOK : FrontendErrors.unsupportedCheck img = true)
    (recs : ∀ x ∈ xs, recurse (encoded x) = some (readResult (nested x)))
    (width : xs.length < word) (n fuel idx : Nat) (s : Store)
    (bound : xs.length ≤ idx+n) (enough : 10*n+4 ≤ fuel)
    (owner : s 40 = vectorOwner "Concat" xs sp) (held : s 9 = enumCursor idx)
    (vec : s 4 = .ref 40 [0,0]) :
    (run (outerWorld img recurse) validateCode fuel 8 s).map (· 0) = some (readResult (remaining xs idx)) := by
  let w := outerWorld img recurse
  induction n generalizing fuel idx s with
  | zero => exact outer_loop_done owner held (by omega) fuel (by omega)
  | succ n ih =>
    by_cases done : xs.length ≤ idx
    · exact outer_loop_done owner held done fuel (by omega)
    have item : idx < xs.length := by omega
    let x := xs[idx]
    have got : xs[idx]? = some x := List.getElem?_eq_getElem item
    have mem : x ∈ xs := List.getElem_mem item
    let t := ((s.set 11 (.ref 9 [])).set 9 (enumCursor (idx+1))).set 10
      (.node "Some" [.node "" [.nat idx,.ref 40 [0,0,idx]]])
    let u := t.set 12 (.nat 1)
    let v := itemStore u idx x
    have h8 : advance w validateCode[8] s = some (9,t) := outer_next_item owner held item
    have h9 : advance w validateCode[9] t = some (11,u) := by
      simp [t,u,w,advance,validateCode,disc,l,a,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,outerWorld,world,truth]
    have h11 : advance w validateCode[11] u = some (dispatchExpr x,v) :=
      outer_dispatch (by simpa [u,t,Store.set] using owner) (by simp [u,t,Store.set]) got
    rw [show fuel=(fuel-3)+3 by omega,
        run_next (c := validateCode[8]) rfl (by decide) h8,
        run_next (c := validateCode[9]) rfl (by decide) h9,
        run_next (c := validateCode[11]) rfl (by decide) h11]
    rw [remaining,List.drop_eq_getElem_cons item]
    simp only [List.zipIdx_cons,List.findSome?_cons]
    have d := outer_part (s := v) (x := x)
      (by simpa [v,itemStore,u,t,Store.set] using owner)
      (by simp [v,itemStore,u,t,Store.set])
      (by simpa [v,itemStore,u,t,Store.set] using vec)
      (by simp [v,itemStore,Store.set])
      (by simp [v,itemStore,Store.set])
      got item width newOK unsupportedOK (recs x mem) (fuel-10) (remaining xs (idx+1))
      (fun k' s' h o hld vc => ih k' (idx+1) s' (by omega) (by omega) o hld vc)
    rw [show fuel-10+7=fuel-3 by omega] at d
    dsimp [x] at d
    cases e : checkPart xs.length (xs[idx],idx) <;> simpa [e,Option.or,remaining] using d

theorem outer_concat_with {img : Array String}
    (newOK : FrontendErrors.newCheck img = true)
    (unsupportedOK : FrontendErrors.unsupportedCheck img = true)
    (xs : List Expr) (sp : Span) (blocks : Nat) (recurse : Val → Option Val)
    (recs : ∀ x ∈ xs, recurse (encoded x) = some (readResult (nested x)))
    (width : xs.length < word) (fuel : 10*xs.length+10 ≤ blocks) :
    (run (outerWorld img recurse) validateCode blocks 0 (frame (encoded (.concat xs sp)))).map (· 0) =
      some (readResult (validateAnchors (.concat xs sp))) := by
  let w := outerWorld img recurse
  let start := frame (encoded (.concat xs sp))
  let s0 := outerAfter w 0 start
  let s1 := outerAfter w 3 s0
  let s2 := outerAfter w 4 s1
  let s3 := outerAfter w 5 s2
  let s4 := outerAfter w 6 s3
  let s5 := outerAfter w 7 s4
  have h0 : advance w validateCode[0] start = some (3,s0) := by simp only [s0,outerAfter,start,encoded]; rfl
  have h3 : advance w validateCode[3] s0 = some (4,s1) := by simp only [s1,s0,outerAfter,start,encoded]; rfl
  have h4 : advance w validateCode[4] s1 = some (5,s2) := by simp only [s2,s1,s0,outerAfter,start,encoded]; rfl
  have h5 : advance w validateCode[5] s2 = some (6,s3) := by simp only [s3,s2,s1,s0,outerAfter,start,encoded]; rfl
  have h6 : advance w validateCode[6] s3 = some (7,s4) := by simp only [s4,s3,s2,s1,s0,outerAfter,start,encoded]; rfl
  have h7 : advance w validateCode[7] s4 = some (8,s5) := by simp only [s5,s4,s3,s2,s1,s0,outerAfter,start,encoded]; rfl
  have owner : s5 40 = vectorOwner "Concat" xs sp := by simp only [s5,s4,s3,s2,s1,s0,outerAfter,start,encoded]; rfl
  have held : s5 9 = enumCursor 0 := by simp only [s5,s4,s3,s2,s1,s0,outerAfter,start,encoded]; rfl
  have vec : s5 4 = .ref 40 [0,0] := by simp only [s5,s4,s3,s2,s1,s0,outerAfter,start,encoded]; rfl
  change (run w validateCode blocks 0 start).map (· 0) = _
  have eqFuel : blocks = blocks-6+6 := by omega
  have hRun : (run w validateCode (blocks-6+6) 0 start).map (· 0) =
        some (readResult (validateAnchors (.concat xs sp))) := by
    rw [run_next (c := validateCode[0]) rfl (by decide) h0,
      run_next (c := validateCode[3]) rfl (by decide) h3,
      run_next (c := validateCode[4]) rfl (by decide) h4,
      run_next (c := validateCode[5]) rfl (by decide) h5,
      run_next (c := validateCode[6]) rfl (by decide) h6,
      run_next (c := validateCode[7]) rfl (by decide) h7]
    simpa [remaining,validateAnchors] using outer_loop newOK unsupportedOK recs width xs.length (blocks-6) 0 s5 (by omega) (by omega) owner held vec
  rwa [← eqFuel] at hRun

theorem outer_concat {img : Array String} (ok : validateCheck img = true)
    (newOK : FrontendErrors.newCheck img = true)
    (unsupportedOK : FrontendErrors.unsupportedCheck img = true)
    (xs : List Expr) (sp : Span) (blocks depth : Nat)
    (recs : ∀ x ∈ xs, execute img blocks depth (encoded x) = some (readResult (nested x)))
    (width : xs.length < word) (fuel : 10*xs.length+10 ≤ blocks) :
    runOuter img blocks depth (.concat xs sp) = some (readResult (validateAnchors (.concat xs sp))) := by
  simpa only [runOuter,ok,↓reduceIte] using
    outer_concat_with newOK unsupportedOK xs sp blocks (execute img blocks depth) recs width fuel

def outerDispatch : Expr → Nat
  | .concat .. => 3
  | .anchorStart _ | .anchorEnd _ => 2
  | _ => 1

def topWidth : Expr → Prop
  | .concat xs _ => xs.length < word
  | _ => True

theorem outer_nonconcat_with {img : Array String}
    (blocks : Nat) (recurse : Val → Option Val) (x : Expr) (kind : outerDispatch x ≠ 3)
    (fuel : 3 ≤ blocks)
    (recur : recurse (encoded x) = some (readResult (nested x))) :
    (run (outerWorld img recurse) validateCode blocks 0 (frame (encoded x))).map (· 0) =
      some (readResult (validateAnchors x)) := by
  let w := outerWorld img recurse
  let start := frame (encoded x)
  let t := outerAfter w 0 start
  have h0 : advance w validateCode[0] start = some (outerDispatch x,t) := by
    cases x <;> simp only [t,outerAfter,start,encoded,encode_repeat,outerDispatch] <;> rfl
  change (run w validateCode blocks 0 start).map (· 0) = _
  have eqFuel : blocks = blocks-3+3 := by omega
  have rest : (run w validateCode (blocks-3+3) 0 start).map (· 0) =
      some (readResult (validateAnchors x)) := by
    rw [run_next (c := validateCode[0]) rfl (by decide) h0]
    by_cases anchor : outerDispatch x = 2
    · rw [anchor]
      have h2 : advance w validateCode[2] t = some (25,t.set 0 okay) := rfl
      rw [run_next (c := validateCode[2]) rfl (by decide) h2]
      cases x <;> simp [outerDispatch] at anchor <;> rfl
    · have other : outerDispatch x = 1 := by cases x <;> simp [outerDispatch] at kind anchor ⊢
      rw [other]
      have root : t 1 = .ref 40 [] ∧ t 40 = encoded x := by
        constructor <;> cases x <;> simp only [t,outerAfter,start,encoded,encode_repeat] <;> rfl
      have h1 : advance w validateCode[1] t = some (25,t.set 0 (readResult (nested x))) := by
        change advance w ⟨[],call 0 recurseName [a 1] 25⟩ t = _
        simp [w,advance,outerWorld,outerCall,recurseName,baseCall,call,a,l,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,root.1,root.2,recur]
      rw [run_next (c := validateCode[1]) rfl (by decide) h1]
      cases x <;> simp [outerDispatch] at other <;> rfl
  rwa [← eqFuel] at rest

theorem outer_nonconcat {img : Array String} (ok : validateCheck img = true)
    (blocks depth : Nat) (x : Expr) (kind : outerDispatch x ≠ 3)
    (fuel : 3 ≤ blocks)
    (recur : execute img blocks depth (encoded x) = some (readResult (nested x))) :
    runOuter img blocks depth x = some (readResult (validateAnchors x)) := by
  simpa only [runOuter,ok,↓reduceIte] using
    outer_nonconcat_with (img := img) blocks (execute img blocks depth) x kind fuel recur

/-- All top-level anchor cases plus the fully recursive inner checker. The
width premise is the model-domain condition for the actual usize index. -/
theorem outer_exact {img : Array String}
    (outerOK : validateCheck img = true) (innerOK : nestedCheck img = true)
    (newOK : FrontendErrors.newCheck img = true)
    (unsupportedOK : FrontendErrors.unsupportedCheck img = true)
    (x : Expr) (blocks depth : Nat) (budget : 10*sizeOf x+11 ≤ blocks)
    (deep : sizeOf x ≤ depth) (width : topWidth x) :
    runOuter img blocks depth x = some (readResult (validateAnchors x)) := by
  by_cases root : outerDispatch x = 3
  · obtain ⟨xs,sp,h⟩ : ∃ xs sp, x = .concat xs sp := by cases x <;> simp [outerDispatch] at root ⊢
    subst x
    have lower : sizeOf xs < sizeOf (.concat xs sp : Expr) := by rw [Expr.concat.sizeOf_spec]; omega
    have len := length_size xs
    refine outer_concat outerOK newOK unsupportedOK xs sp blocks depth ?_ width (by omega)
    intro y mem
    have lt := List.sizeOf_lt_of_mem mem
    exact full_exact innerOK newOK unsupportedOK y blocks depth (by omega) (by omega)
  · exact outer_nonconcat outerOK blocks depth x root (by omega)
      (full_exact innerOK newOK unsupportedOK x blocks depth (by omega) deep)

end RegexRel.OneReader.AnchorReader
