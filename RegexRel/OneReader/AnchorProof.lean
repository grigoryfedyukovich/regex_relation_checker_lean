import RegexRel.OneReader.AnchorReader

namespace RegexRel.OneReader.AnchorReader
open RustAstAdapter (Expr Span)
open RustParserAnchors (AnchorError nested isAnchor)
open RustSourceCandidates (subexprs)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def runBody (img : Array String) (recurse : Val → Option Val) (blocks : Nat) (x : Expr) : Option Val :=
  (run (world img recurse) nestedCode blocks 0 (frame (encoded x))).map (· 0)

theorem run_empty (img : Array String) (recurse : Val → Option Val) (sp : Span) (k : Nat) :
    runBody img recurse (k+3) (.empty sp) = some okay := by simp only [runBody,encoded]; rfl

theorem run_literal (img : Array String) (recurse : Val → Option Val) (c : Scalar) (sp : Span) (k : Nat) :
    runBody img recurse (k+3) (.literal c sp) = some okay := by simp only [runBody,encoded]; rfl

theorem run_charset (img : Array String) (recurse : Val → Option Val) (c : RustAstAdapter.CheckedSet) (sp : Span) (k : Nat) :
    runBody img recurse (k+3) (.charSet c sp) = some okay := by simp only [runBody,encoded]; rfl


theorem run_next {w : World} {g : List Code} {pc next fuel : Nat} {s t : Store} {c : Code}
    (at_ : g[pc]? = some c) (live : c.last ≠ .ret)
    (step : advance w c s = some (next,t)) :
    run w g (fuel+1) pc s = run w g fuel next t := by
  simp only [advance,Option.bind_eq_some_iff] at step
  obtain ⟨middle,body,tail⟩ := step
  simp [run,at_,body,live,tail]

def after (w : World) (pc : Nat) (s : Store) : Store :=
  ((nestedCode[pc]?.bind fun c => advance w c s).map Prod.snd).getD s

theorem run_anchor {img : Array String} (n : FrontendErrors.newCheck img = true)
    (u : FrontendErrors.unsupportedCheck img = true) (recurse : Val → Option Val) (sp : Span) (k : Nat)
    (kind : Bool) :
    runBody img recurse (k+4) (if kind then .anchorStart sp else .anchorEnd sp) =
      some (failure message sp) := by
  let e := FrontendErrors.error (.node "Unsupported" []) message sp.start sp.stop FrontendErrors.absent
  have externalCall : FrontendErrors.unsupported img message (spanVal sp) = some e :=
    FrontendErrors.unsupported_exact n u message sp.start sp.stop
  let w := world img recurse
  let start := frame (encoded (if kind then .anchorStart sp else .anchorEnd sp))
  let t := after w 0 start
  let r := (t.set 5 (spanVal sp)).set 4 e
  have h0 : advance w nestedCode[0] start = some (5,t) := by
    cases kind <;> simp only [t,after,start,encoded,Bool.false_eq_true,↓reduceIte] <;> rfl
  have h5 : advance w nestedCode[5] t = some (6,r) := by
    have arg : assignAll w t nestedCode[5].body = some (t.set 5 (spanVal sp)) := by
      cases kind <;> simp only [t,after,start,encoded,Bool.false_eq_true,↓reduceIte] <;> rfl
    rw [advance,arg]
    simp only [Option.bind_some]
    have callEq : w.call unsupportedName [.str message, spanVal sp] (t.set 5 (spanVal sp)) =
      some (e,t.set 5 (spanVal sp)) := by
      change (do let v ← FrontendErrors.unsupported img message (spanVal sp); return (v,t.set 5 (spanVal sp))) = _
      rw [externalCall]
      rfl
    have endEq : nestedCode[5].last = .call (l 4) unsupportedName [.str message,a 5] 6 := rfl
    rw [endEq]
    simp [End.next,Arg.eval,load,locate,sub,l,a,store,callEq,Store.set,r,put]
  have h6 : advance w nestedCode[6] r = some (17,r.set 0 (.node "Err" [e])) := by rfl
  change (run w nestedCode (k+4) 0 start).map (· 0) = _
  rw [run_next (c := nestedCode[0]) rfl (by decide) h0]
  rw [run_next (c := nestedCode[5]) rfl (by decide) h5]
  rw [run_next (c := nestedCode[6]) rfl (by decide) h6]
  rfl

theorem encode_repeat (x : Expr) (lo : Nat) (hi : Option Nat) (sp : Span) :
    encoded (.repeat x lo hi sp) = .node "Expr" [.node "Repeat"
      [.node "Box" [.boxPointer "ast::Expr" 8 40 [0,0,1],encoded x],.nat lo,
        match hi with | none => .node "None" [] | some h => .node "Some" [.nat h]],spanVal sp] := by
  cases hi <;> simp only [encoded]

theorem run_repeat (img : Array String) (recurse : Val → Option Val) (x : Expr)
    (lo : Nat) (hi : Option Nat) (sp : Span) (k : Nat) (out : Val)
    (h : recurse (encoded x) = some out) :
    runBody img recurse (k+5) (.repeat x lo hi sp) = some out := by
  let w := world img recurse
  let start := frame (encoded (.repeat x lo hi sp))
  let s1 := after w 0 start
  let s2 := after w 2 s1
  let s3 := after w 18 s2
  have h0 : advance w nestedCode[0] start = some (2,s1) := by simp only [s1,after,start,encode_repeat]; rfl
  have h2 : advance w nestedCode[2] s1 = some (18,s2) := by simp only [s2,s1,after,start,encode_repeat]; rfl
  have h18 : advance w nestedCode[18] s2 = some (19,s3) := by simp only [s3,s2,s1,after,start,encode_repeat]; rfl
  let s4 := (s3.set 19 (.ref 40 [0,0,1])).set 0 out
  have h19 : advance w nestedCode[19] s3 = some (17,s4) := by
    have assign : assignAll w s3 nestedCode[19].body = some (s3.set 19 (.ref 40 [0,0,1])) := by
      simp only [s3,s2,s1,after,start,encode_repeat]
      rfl
    rw [advance,assign]
    have call_eq : w.call recurseName [.ref 40 [0,0,1]] (s3.set 19 (.ref 40 [0,0,1])) =
         some (out,s3.set 19 (.ref 40 [0,0,1])) := by
      have subeq : sub ((s3.set 19 (.ref 40 [0,0,1])) 40) [0,0,1] = some (encoded x) := by
        simp only [s3,s2,s1,after,start,encode_repeat]
        rfl
      change (do
        let x ← sub ((s3.set 19 (.ref 40 [0,0,1])) 40) [0,0,1]
        let v ← recurse x
        return (v,s3.set 19 (.ref 40 [0,0,1]))) = _
      rw [subeq]
      simp [h]
    have endEq : nestedCode[19].last = .call (l 0) recurseName [a 19] 17 := rfl
    simp [End.next,Arg.eval,load,locate,sub,l,a,store,call_eq,Store.set,endEq,s4,put]
  change (run w nestedCode (k+5) 0 start).map (· 0) = _
  rw [run_next (c := nestedCode[0]) rfl (by decide) h0]
  rw [run_next (c := nestedCode[2]) rfl (by decide) h2]
  rw [run_next (c := nestedCode[18]) rfl (by decide) h18]
  rw [run_next (c := nestedCode[19]) rfl (by decide) h19]
  rfl

end RegexRel.OneReader.AnchorReader
