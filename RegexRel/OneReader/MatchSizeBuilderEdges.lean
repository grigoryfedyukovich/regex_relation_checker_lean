import RegexRel.OneReader.MatchSizeBuilderCalls
import RegexRel.OneReader.MatchRouteCode

namespace RegexRel.OneReader.MatchSizeBuilderCalls

open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

def requiredFrame (s : Store) (cap : Nat) : Store := (s.set 25 (.ref 6 [])).set 26 (.nat cap)
def requiredAfter (s : Store) (cap : Nat) (out : Val) : Store := (requiredFrame s cap).set 24 out
def builderFrame (s : Store) : Store := s.set 38 (.ref 6 [])
def builderAfter (s : Store) (out : Val) : Store := (builderFrame s).set 37 out

/-- Execute the actual pinned caller bb12: copy the cap through the live
Config reference, borrow the actual parser expression, and execute the
three-way raw size result. The child store is not substituted by the model. -/
theorem required_edge {w : World} {img : Array String} {e : Expr} {s : Store}
    (held : s 6 = ParserGroup.modelValue e) (a : Val) (cap fuel B R depth entryFuel : Nat)
    (rest : List Val) (confRef : s 3 = .ref 70 [])
    (conf : s 70 = MatchRoute.config a cap rest)
    (gate : SizeRec.check img = true) (width : cap < SizeRec.word) (enough : 2*sizeOf e+1 ≤ fuel) :
    advance (install w img (fuel+1) B R depth entryFuel) MatchRoute.coreCode[12] s =
      some (13,requiredAfter s cap (SizeRec.outcome (required e cap))) := by
  have h : requiredFrame s cap 6 = ParserGroup.modelValue e := by simp [requiredFrame,held]
  have called := installed_required (w:=w) (img:=img) h cap fuel B R depth entryFuel gate width enough
  simp [advance,MatchRoute.coreCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    confRef,conf,MatchRoute.config,requiredAfter,requiredFrame] at called ⊢
  rw [called]; rfl

/-- Execute actual caller bb17. The graph is obtained through the captured
from_expr body and retained in the caller's local 37 for later worker call. -/
theorem builder_edge {w : World} {img : Array String} {cfg : NativeConfig} {pattern : String}
    {tree : Parsed} {n : Nat} {s : Store}
    (held : s 6 = ParserGroup.modelValue tree.expr)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n) (small : cfg.cap.toNat ≤ 2^20)
    (entryGate : BuilderEntry.check img = true) (builderGate : repeatGate img = true)
    (sizeFuel extra : Nat) :
    advance (install w img sizeFuel (bodyFuel tree.expr).1 (bodyFuel tree.expr).2
      (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra)) MatchRoute.coreCode[17] s =
      (SourceMatch.Build.run (ArenaPlan.reserve tree) tree).map
        (fun g => (18,builderAfter s (BuilderEntry.encodeNfa g))) := by
  have h : builderFrame s 6 = ParserGroup.modelValue tree.expr := by simp [builderFrame,held]
  have called := installed_builder (w:=w) (img:=img) h parsed sized small entryGate builderGate sizeFuel extra
  simp [advance,MatchRoute.coreCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    builderAfter,builderFrame] at called ⊢
  rw [called]
  cases SourceMatch.Build.run (ArenaPlan.reserve tree) tree <;> rfl

/-- Both actual size outcomes branch through bb13, exactly on the raw
compiled discriminant, even if subsequent builder capture is invalid. -/
theorem size_branch {w : World} {img : Array String} {s : Store} (value : Except Refusal Nat)
    (sized : s 24 = SizeRec.outcome value) (sizeFuel B R depth entryFuel : Nat)
    (okTag : w.tagNumber "Ok" = 0) (errTag : w.tagNumber "Err" = 1) :
    advance (install w img sizeFuel B R depth entryFuel) MatchRoute.coreCode[13] s =
      some (match value with
        | .ok _ => (15,s.set 27 (.nat 0))
        | .error _ => (14,s.set 27 (.nat 1))) := by
  cases value with
  | ok n => simp [advance,MatchRoute.coreCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,install,sized,SizeRec.outcome,SizeRec.ok,SizeRec.err,okTag,errTag]
  | error why =>
    cases why <;> simp [advance,MatchRoute.coreCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,install,sized,SizeRec.outcome,SizeRec.ok,SizeRec.err,okTag,errTag]

theorem size_keeps_expression (s : Store) (cap : Nat) (out : Val) :
    requiredAfter s cap out 6 = s 6 := by simp [requiredAfter,requiredFrame]
theorem builder_keeps_expression (s : Store) (out : Val) :
    builderAfter s out 6 = s 6 := by simp [builderAfter,builderFrame]

end RegexRel.OneReader.MatchSizeBuilderCalls
