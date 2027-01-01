import RegexRel.OneReader.ReportAssumptionsSteps

namespace RegexRel.OneReader.ReportAssumptions
open ReportAssumptionsCapture
open MatchJSON (Settings dec)
open Decimal (bound readRef)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem group8 (img : Array String) (c : Settings) (fit : c.cap < bound) (fuel : Nat) :
    OneReader.run (world img 8) assumptionsCode (fuel+4) 8 (st8 c) =
      OneReader.run (world img 8) assumptionsCode fuel 12 (st12 c) := by
  let r := Val.ref 80 [1]
  let t0 := (((st8 c).set 21 r).set 20 (.node "," [r])).set 54 r
  let t1 := t0.set 23 (argumentVal "DisplayUsize" r)
  let t2 := (((t1.set 22 (.node "[]" [argumentVal "DisplayUsize" r])).set 24 (.str "b\"\\x1fNFA and product-state limit is \\xc0\\x00")).set 25 (.ref 22 [])).set 19
    (formatArgs "NFA and product-state limit is " "" "DisplayUsize" r)
  let text := String.ofList ("NFA and product-state limit is ".toList ++ (String.ofList (dec c.cap)).toList ++ "".toList)
  let t3 := t2.set 18 (.str text)
  have h0 : advance (world img 8) assumptionsCode[8] (st8 c) = some (9,t1) := by

    have hv : readRef t0 r = some (.nat c.cap) := rfl
    change ((world img 8).call "core::fmt::rt::Argument::<'_>::new_display::<usize>" [r] t0).bind
      (fun (v,t) => some (9,t.set 23 v)) = _
    have callEq : (world img 8).call "core::fmt::rt::Argument::<'_>::new_display::<usize>" [r] t0 =
        some (argumentVal "DisplayUsize" r,t0) := by
      have harg : argument "DisplayUsize" t0 r = some (argumentVal "DisplayUsize" r) := by
        unfold argument
        rw [hv]
        simp only [Option.bind_some]
        change ((do guard (decide (c.cap < bound) = true); return argumentVal "DisplayUsize" r) : Option Val) = _
        rw [decide_eq_true fit]; rfl
      change (argument "DisplayUsize" t0 r).bind (fun v => some (v,t0)) = _
      rw [harg]; rfl
    rw [callEq]; rfl
  have h1 : advance (world img 8) assumptionsCode[9] t1 = some (10,t2) := rfl
  have h2 : advance (world img 8) assumptionsCode[10] t2 = some (11,t3) := by

    have hv : readRef t2 r = some (.nat c.cap) := rfl
    have callEq : (world img 8).call "format" [formatArgs "NFA and product-state limit is " "" "DisplayUsize" r] t2 =
        some (.str text,t2) := by
      have hfmt : formatCall img t2 (formatArgs "NFA and product-state limit is " "" "DisplayUsize" r) = some (.str text) := by
        unfold formatCall
        simp only [formatArgs,argumentVal,hv,Option.bind_some]
        change ((formatScalar img "DisplayUsize" (.nat c.cap)).bind
          (fun a => some (Val.str (String.ofList ("NFA and product-state limit is ".toList ++ a.toList ++ "".toList))))) = _
        have hscalar : formatScalar img "DisplayUsize" (.nat c.cap) = some (String.ofList (dec c.cap)) := by
          change ((do guard (c.cap < bound); return String.ofList (dec c.cap)) : Option String) = _
          simp only [guard,if_pos fit]; rfl
        rw [hscalar]; rfl
      change (formatCall img t2 (formatArgs "NFA and product-state limit is " "" "DisplayUsize" r)).bind (fun v => some (v,t2)) = _
      rw [hfmt]; rfl
    change ((world img 8).call "format" [formatArgs "NFA and product-state limit is " "" "DisplayUsize" r] t2).bind
      (fun (v,t) => some (11,t.set 18 v)) = _
    rw [callEq]; rfl
  have h3 : advance (world img 8) assumptionsCode[11] t3 = some (12,st12 c) := rfl
  rw [show fuel+4=(fuel+3)+1 by omega,step (fuel+3) rfl (by decide) h0,
    show fuel+3=(fuel+2)+1 by omega,step (fuel+2) rfl (by decide) h1,
    show fuel+2=(fuel+1)+1 by omega,step (fuel+1) rfl (by decide) h2,
    step fuel rfl (by decide) h3]

theorem group12 (img : Array String) (c : Settings) (fit : c.timeout < bound) (fuel : Nat) :
    OneReader.run (world img 8) assumptionsCode (fuel+4) 12 (st12 c) =
      OneReader.run (world img 8) assumptionsCode fuel 16 (st16 c) := by
  let r := Val.ref 80 [2]
  let t0 := (((st12 c).set 30 r).set 29 (.node "," [r])).set 55 r
  let t1 := t0.set 32 (argumentVal "DisplayU64" r)
  let t2 := (((t1.set 31 (.node "[]" [argumentVal "DisplayU64" r])).set 33 (.str "b\"\\x0btimeout is \\xc0\\x03 ms\\x00")).set 34 (.ref 31 [])).set 28
    (formatArgs "timeout is " " ms" "DisplayU64" r)
  let text := String.ofList ("timeout is ".toList ++ (String.ofList (dec c.timeout)).toList ++ " ms".toList)
  let t3 := t2.set 27 (.str text)
  have h0 : advance (world img 8) assumptionsCode[12] (st12 c) = some (13,t1) := by

    have hv : readRef t0 r = some (.nat c.timeout) := rfl
    change ((world img 8).call "core::fmt::rt::Argument::<'_>::new_display::<u64>" [r] t0).bind
      (fun (v,t) => some (13,t.set 32 v)) = _
    have callEq : (world img 8).call "core::fmt::rt::Argument::<'_>::new_display::<u64>" [r] t0 =
        some (argumentVal "DisplayU64" r,t0) := by
      have harg : argument "DisplayU64" t0 r = some (argumentVal "DisplayU64" r) := by
        unfold argument
        rw [hv]
        simp only [Option.bind_some]
        change ((do guard (decide (c.timeout < bound) = true); return argumentVal "DisplayU64" r) : Option Val) = _
        rw [decide_eq_true fit]; rfl
      change (argument "DisplayU64" t0 r).bind (fun v => some (v,t0)) = _
      rw [harg]; rfl
    rw [callEq]; rfl
  have h1 : advance (world img 8) assumptionsCode[13] t1 = some (14,t2) := rfl
  have h2 : advance (world img 8) assumptionsCode[14] t2 = some (15,t3) := by

    have hv : readRef t2 r = some (.nat c.timeout) := rfl
    have callEq : (world img 8).call "format" [formatArgs "timeout is " " ms" "DisplayU64" r] t2 =
        some (.str text,t2) := by
      have hfmt : formatCall img t2 (formatArgs "timeout is " " ms" "DisplayU64" r) = some (.str text) := by
        unfold formatCall
        simp only [formatArgs,argumentVal,hv,Option.bind_some]
        change ((formatScalar img "DisplayU64" (.nat c.timeout)).bind
          (fun a => some (Val.str (String.ofList ("timeout is ".toList ++ a.toList ++ " ms".toList))))) = _
        have hscalar : formatScalar img "DisplayU64" (.nat c.timeout) = some (String.ofList (dec c.timeout)) := by
          change ((do guard (c.timeout < bound); return String.ofList (dec c.timeout)) : Option String) = _
          simp only [guard,if_pos fit]; rfl
        rw [hscalar]; rfl
      change (formatCall img t2 (formatArgs "timeout is " " ms" "DisplayU64" r)).bind (fun v => some (v,t2)) = _
      rw [hfmt]; rfl
    change ((world img 8).call "format" [formatArgs "timeout is " " ms" "DisplayU64" r] t2).bind
      (fun (v,t) => some (15,t.set 27 v)) = _
    rw [callEq]; rfl
  have h3 : advance (world img 8) assumptionsCode[15] t3 = some (16,st16 c) := rfl
  rw [show fuel+4=(fuel+3)+1 by omega,step (fuel+3) rfl (by decide) h0,
    show fuel+3=(fuel+2)+1 by omega,step (fuel+2) rfl (by decide) h1,
    show fuel+2=(fuel+1)+1 by omega,step (fuel+1) rfl (by decide) h2,
    step fuel rfl (by decide) h3]

theorem group16 (img : Array String) (c : Settings) (fit : c.repeatBound < bound) (fuel : Nat) :
    OneReader.run (world img 8) assumptionsCode (fuel+4) 16 (st16 c) =
      OneReader.run (world img 8) assumptionsCode fuel 20 (st20 c) := by
  let r := Val.ref 80 [3]
  let t0 := (((st16 c).set 39 r).set 38 (.node "," [r])).set 56 r
  let t1 := t0.set 41 (argumentVal "DisplayUsize" r)
  let t2 := (((t1.set 40 (.node "[]" [argumentVal "DisplayUsize" r])).set 42 (.str "b\"\\x0emax_repeat is \\xc0\\x00")).set 43 (.ref 40 [])).set 37
    (formatArgs "max_repeat is " "" "DisplayUsize" r)
  let text := String.ofList ("max_repeat is ".toList ++ (String.ofList (dec c.repeatBound)).toList ++ "".toList)
  let t3 := t2.set 36 (.str text)
  have h0 : advance (world img 8) assumptionsCode[16] (st16 c) = some (17,t1) := by

    have hv : readRef t0 r = some (.nat c.repeatBound) := rfl
    change ((world img 8).call "core::fmt::rt::Argument::<'_>::new_display::<usize>" [r] t0).bind
      (fun (v,t) => some (17,t.set 41 v)) = _
    have callEq : (world img 8).call "core::fmt::rt::Argument::<'_>::new_display::<usize>" [r] t0 =
        some (argumentVal "DisplayUsize" r,t0) := by
      have harg : argument "DisplayUsize" t0 r = some (argumentVal "DisplayUsize" r) := by
        unfold argument
        rw [hv]
        simp only [Option.bind_some]
        change ((do guard (decide (c.repeatBound < bound) = true); return argumentVal "DisplayUsize" r) : Option Val) = _
        rw [decide_eq_true fit]; rfl
      change (argument "DisplayUsize" t0 r).bind (fun v => some (v,t0)) = _
      rw [harg]; rfl
    rw [callEq]; rfl
  have h1 : advance (world img 8) assumptionsCode[17] t1 = some (18,t2) := rfl
  have h2 : advance (world img 8) assumptionsCode[18] t2 = some (19,t3) := by

    have hv : readRef t2 r = some (.nat c.repeatBound) := rfl
    have callEq : (world img 8).call "format" [formatArgs "max_repeat is " "" "DisplayUsize" r] t2 =
        some (.str text,t2) := by
      have hfmt : formatCall img t2 (formatArgs "max_repeat is " "" "DisplayUsize" r) = some (.str text) := by
        unfold formatCall
        simp only [formatArgs,argumentVal,hv,Option.bind_some]
        change ((formatScalar img "DisplayUsize" (.nat c.repeatBound)).bind
          (fun a => some (Val.str (String.ofList ("max_repeat is ".toList ++ a.toList ++ "".toList))))) = _
        have hscalar : formatScalar img "DisplayUsize" (.nat c.repeatBound) = some (String.ofList (dec c.repeatBound)) := by
          change ((do guard (c.repeatBound < bound); return String.ofList (dec c.repeatBound)) : Option String) = _
          simp only [guard,if_pos fit]; rfl
        rw [hscalar]; rfl
      change (formatCall img t2 (formatArgs "max_repeat is " "" "DisplayUsize" r)).bind (fun v => some (v,t2)) = _
      rw [hfmt]; rfl
    change ((world img 8).call "format" [formatArgs "max_repeat is " "" "DisplayUsize" r] t2).bind
      (fun (v,t) => some (19,t.set 36 v)) = _
    rw [callEq]; rfl
  have h3 : advance (world img 8) assumptionsCode[19] t3 = some (20,st20 c) := rfl
  rw [show fuel+4=(fuel+3)+1 by omega,step (fuel+3) rfl (by decide) h0,
    show fuel+3=(fuel+2)+1 by omega,step (fuel+2) rfl (by decide) h1,
    show fuel+2=(fuel+1)+1 by omega,step (fuel+1) rfl (by decide) h2,
    step fuel rfl (by decide) h3]

theorem group20 (img : Array String) (c : Settings) (fuel : Nat) :
    OneReader.run (world img 8) assumptionsCode (fuel+4) 20 (st20 c) =
      OneReader.run (world img 8) assumptionsCode fuel 24 (st24 c) := by
  let r := Val.ref 80 [4]
  let t0 := (((st20 c).set 48 r).set 47 (.node "," [r])).set 57 r
  let t1 := t0.set 50 (argumentVal "DisplayBool" r)
  let t2 := (((t1.set 49 (.node "[]" [argumentVal "DisplayBool" r])).set 51 (.str "b\"\\x17dot_matches_newline is \\xc0\\x00")).set 52 (.ref 49 [])).set 46
    (formatArgs "dot_matches_newline is " "" "DisplayBool" r)
  let text := String.ofList ("dot_matches_newline is ".toList ++ (toString c.dotNewline).toList ++ "".toList)
  let t3 := t2.set 45 (.str text)
  have h0 : advance (world img 8) assumptionsCode[20] (st20 c) = some (21,t1) := by
    rfl
  have h1 : advance (world img 8) assumptionsCode[21] t1 = some (22,t2) := rfl
  have h2 : advance (world img 8) assumptionsCode[22] t2 = some (23,t3) := by
    rfl
  have h3 : advance (world img 8) assumptionsCode[23] t3 = some (24,st24 c) := rfl
  rw [show fuel+4=(fuel+3)+1 by omega,step (fuel+3) rfl (by decide) h0,
    show fuel+3=(fuel+2)+1 by omega,step (fuel+2) rfl (by decide) h1,
    show fuel+2=(fuel+1)+1 by omega,step (fuel+1) rfl (by decide) h2,
    step fuel rfl (by decide) h3]

end RegexRel.OneReader.ReportAssumptions
