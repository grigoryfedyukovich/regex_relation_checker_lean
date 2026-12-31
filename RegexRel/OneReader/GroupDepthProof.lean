import RegexRel.OneReader.GroupDepthOutside
import RegexRel.OneReader.GroupDepthRefusal

namespace RegexRel.OneReader.GroupDepth

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem depth_preserved (st : ScanState) (ch : Char) (h : st.depth ≤ 128)
    (pass : (opening st.pos st.escaped ch && st.depth == 128) = false) :
    (step st ch).depth ≤ 128 := by
  rcases st with ⟨p,e,d⟩
  change d ≤ 128 at h
  cases e
  · cases p
    · by_cases bracket : ch = '['
      · simpa [step,bracket] using h
      · by_cases paren : ch = '('
        · have ne : d ≠ 128 := by
            intro hd; subst d
            simp [opening,paren] at pass
          simpa [step,bracket,paren] using (show d+1 ≤ 128 by omega)
        · by_cases close : ch = ')'
          · simpa [step,bracket,paren,close] using (show d-1 ≤ 128 by omega)
          · simpa [step,bracket,paren,close] using h
    · simpa [step] using h
    · simpa [step] using h
    · simpa [step] using h
  · simpa [step] using h

theorem loop_exact {img : Array String}
    (spanOK : Leaves.Id.spanNew.capture.check img = true)
    (newOK : FrontendErrors.newCheck img = true)
    (unsupportedOK : FrontendErrors.unsupportedCheck img = true)
    (hintOK : FrontendErrors.hintCheck img = true)
    (cs : List Char) (st : ScanState) (off : Nat) (s : Store)
    (inv : Inv s st off cs) (dep : st.depth ≤ 128) (width : off + bytes cs < 2^64) :
    Returns (world img) code 3 s (fun t => t 0 = scan st off cs) := by
  induction cs generalizing st off s with
  | nil => exact nil_returns inv
  | cons ch cs ih =>
    have bound : off + ch.utf8Size < 2^64 := by
      simp [bytes] at width; omega
    have tailBound : off + ch.utf8Size + bytes cs < 2^64 := by
      simp [bytes] at width ⊢; omega
    rcases st with ⟨p,e,d⟩
    cases e
    · refine read_cons inv bound ?_
      change Returns (world img) code 9 (entered s ⟨p,false,d⟩ off ch cs) _
      refine dispatch_next inv ?_
      intro t ready
      cases p
      · change Returns (world img) code 13 t _
        refine outside_flow ready dep ?_ ?_
        · intro u ru hd hc
          change d = 128 at hd
          have fail : (opening .outside false ch && d == 128) = true := by simp [opening,hd,hc]
          have charBytes : ('(' : Char).utf8Size = 1 := rfl
          have one : off+1 < 2^64 := by simpa [hc,charBytes] using bound
          simpa [scan,fail] using (refuse_returns ru one spanOK newOK unsupportedOK hintOK)
        · intro noerr u hu
          have pass : (opening .outside false ch && d == 128) = false := by
            by_cases paren : ch = '('
            · have nd : d ≠ 128 := fun hd => noerr ⟨hd,paren⟩
              simp [opening,paren,beq_eq_false_iff_ne.mpr nd]
            · simp [opening,beq_eq_false_iff_ne.mpr paren]
          have fits := depth_preserved ⟨.outside,false,d⟩ ch dep pass
          simpa only [scan,pass,Bool.false_eq_true,↓reduceIte] using
            (ih (step ⟨.outside,false,d⟩ ch) (off+ch.utf8Size) u hu fits tailBound)
      · change Returns (world img) code 12 t _
        refine opened_flow ready ?_
        intro u hu
        have hui : Inv u (step ⟨.opened,false,d⟩ ch) (off+ch.utf8Size) cs := by
          simpa [step] using hu
        have fits := depth_preserved ⟨.opened,false,d⟩ ch dep (by rfl)
        simpa only [scan,opening,Bool.false_and,Bool.false_eq_true,↓reduceIte] using
          (ih (step ⟨.opened,false,d⟩ ch) (off+ch.utf8Size) u hui fits tailBound)
      · change Returns (world img) code 10 t _
        refine negated_flow ready ?_
        intro u hu
        have hui : Inv u (step ⟨.negated,false,d⟩ ch) (off+ch.utf8Size) cs := by
          simpa [step] using hu
        have fits := depth_preserved ⟨.negated,false,d⟩ ch dep (by rfl)
        simpa only [scan,opening,Bool.false_and,Bool.false_eq_true,↓reduceIte] using
          (ih (step ⟨.negated,false,d⟩ ch) (off+ch.utf8Size) u hui fits tailBound)
      · change Returns (world img) code 11 t _
        refine inside_flow ready ?_
        intro u hu
        have hui : Inv u (step ⟨.inside,false,d⟩ ch) (off+ch.utf8Size) cs := by
          simpa [step] using hu
        have fits := depth_preserved ⟨.inside,false,d⟩ ch dep (by rfl)
        simpa only [scan,opening,Bool.false_and,Bool.false_eq_true,↓reduceIte] using
          (ih (step ⟨.inside,false,d⟩ ch) (off+ch.utf8Size) u hui fits tailBound)
    · refine read_cons inv bound ?_
      change Returns (world img) code 8 (entered s ⟨p,true,d⟩ off ch cs) _
      refine escaped_step inv rfl ?_
      intro u hu
      have none : (opening p true ch && d == 128) = false := by cases p <;> rfl
      have fits := depth_preserved ⟨p,true,d⟩ ch dep none
      simpa only [scan,none,Bool.false_eq_true,↓reduceIte] using
        (ih (step ⟨p,true,d⟩ ch) (off+ch.utf8Size) u hu fits tailBound)

theorem start_exact {img : Array String} {text : String} {s : Store}
    (h1 : s 1 = .str text) (h80 : s 80 = .nat 128)
    (spanOK : Leaves.Id.spanNew.capture.check img = true)
    (newOK : FrontendErrors.newCheck img = true)
    (unsupportedOK : FrontendErrors.unsupportedCheck img = true)
    (hintOK : FrontendErrors.hintCheck img = true)
    (width : bytes text.toList < 2^64) :
    Returns (world img) code 0 s (fun t => t 0 = scan initial 0 text.toList) := by
  let w := world img
  let t := (((s.set 2 (.node "Outside" [])).set 3 (.bool false)).set 4 (.nat 0)).set 6 (iterator 0 text.toList)
  let u := t.set 5 (iterator 0 text.toList)
  let v := u.set 7 (iterator 0 text.toList)
  have h0 : advance w b0 s = some (1,t) := by
    simp [w,t,b0,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,truth,
      world,call,Store.set,h1]
  have h1' : advance w b1 t = some (2,u) := by
    simp [w,t,u,b1,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,truth,
      world,call,Store.set,iterator]
  have h2 : advance w b2 u = some (3,v) := by
    simp [w,t,u,v,b2,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,truth,
      world,Store.set]
  have inv : Inv v initial 0 text.toList := by
    simp [Inv,t,u,v,Store.set,initial,posVal,h80]
  have loop := loop_exact spanOK newOK unsupportedOK hintOK text.toList initial 0 v inv
    (by decide) (by simpa using width)
  exact Returns.back (c := b0) rfl (by decide) h0
    (Returns.back (c := b1) rfl (by decide) h1'
    (Returns.back (c := b2) rfl (by decide) h2 loop))

def runChecked (img : Array String) (fuel : Nat) (text : String) : Option Val :=
  if check img then
    (initialFrame img text).bind fun s => (run (world img) code fuel 0 s).map (· 0)
  else none

theorem checked_exact {img : Array String} (ok : check img = true)
    (text : String) (width : bytes text.toList < 2^64) :
    ∃ n, ∀ k, runChecked img (n+k) text = some (scan initial 0 text.toList) := by
  have gate := ok
  simp only [check,Bool.and_eq_true] at gate
  rcases gate with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,prom⟩,spanOK⟩,newOK⟩,unsupportedOK⟩,hintOK⟩
  let s := (blank.set 80 (.nat 128)).set 1 (.str text)
  have init : initialFrame img text = some s := by
    simp [initialFrame,limitPayload_exact prom,s]
  obtain ⟨n,t,result,runEq⟩ := start_exact (s := s) (by simp [s,Store.set])
    (by simp [s,Store.set]) spanOK newOK unsupportedOK hintOK width
  refine ⟨n,fun k => ?_⟩
  simp only [runChecked,ok,↓reduceIte,init,Option.bind_some,runEq k,Option.map_some,result]

theorem edit_refused {img : Array String} (bad : check img = false) (fuel : Nat) (text : String) :
    runChecked img fuel text = none := by simp [runChecked,bad]

end RegexRel.OneReader.GroupDepth
