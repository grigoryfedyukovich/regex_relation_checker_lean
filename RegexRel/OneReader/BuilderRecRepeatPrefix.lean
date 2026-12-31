import RegexRel.OneReader.BuilderRecRepeatRequired

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderBuildLeaf BuilderLeaves BuilderRecRepeatCapture
open EscapeLiteral (Within)
open Decimal (bound)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
/-- Initialize the actual repeat body through the two-state epsilon fragment
and the concrete Range object. The required cursor starts at zero. -/
theorem requiredPrefix {img child owner tree lo hi entry exit one fuel P}
    (fit : lo < bound)
    (empty : runEmpty img owner = some (fragVal entry exit,one))
    (rest : ∀ t, reqInv t tree one lo hi 0 entry exit none →
      Within (repeatWorld img child) repeatCode fuel 3 t P) :
    Within (repeatWorld img child) repeatCode (fuel+3) 0 (repeatFrame owner tree lo hi) P := by
  let s := repeatFrame owner tree lo hi
  let a := (s.set builderOwner one).set 5 (fragVal entry exit)
  let aa := (a.set 6 (optFrag none)).set 8 (range 0 lo)
  let b := aa.set 7 (range 0 lo)
  let c := b.set 9 (range 0 lo)
  have he := callEmpty (img:=img) (child:=child) s owner (fragVal entry exit) one
    (by simp [s,repeatFrame,buildFrame,frame,Store.set,builderOwner,exprOwner]) empty
  have h0 : advance (repeatWorld img child) repeatCode[0] s = some (1,a) := by
    change ((recWorld img child).call "nfa::Builder::empty" [builderRef] s).bind
      (fun (v,t) => some (1,t.set 5 v)) = _
    rw [he]; rfl
  have h1 : advance (repeatWorld img child) repeatCode[1] a = some (2,b) := by
    have ha : assignAll (repeatWorld img child) a repeatCode[1].body = some aa := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        aa,a,s,repeatFrame,buildFrame,frame,builderOwner,exprOwner,optFrag,range]
    unfold advance
    rw [ha]
    change ((repeatWorld img child).call "<std::ops::Range<usize> as IntoIterator>::into_iter"
      [range 0 lo] aa).bind (fun (v,t) => some (2,t.set 7 v)) = _
    have z : 0 < bound := by omega
    simp [repeatWorld,range,guard,fit,z,b]
  have h2 : advance (repeatWorld img child) repeatCode[2] b = some (3,c) := rfl
  have inv : reqInv c tree one lo hi 0 entry exit none := by
    simp [reqInv,c,b,aa,a,s,repeatFrame,buildFrame,frame,Store.set,builderOwner,exprOwner]
  exact Within.back rfl (by decide) h0 (Within.back rfl (by decide) h1
    (Within.back rfl (by decide) h2 (rest c inv)))

end RegexRel.OneReader.BuilderRecRepeat
