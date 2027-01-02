import RegexRel.OneReader.RelationCliPatchWorld

/-! The entire 27-block byte-oriented JSON patch refines the existing
first-occurrence edit model, including missing-marker failure, native
usize overflow assertion, updated String owner and both destructor
receipts. No serialized JSON shape is required for this equality. -/
namespace RegexRel.OneReader.RelationCliPatch
open RegexRel.SourceMatch.JsonOut
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def dropReceipt (field : String) (old new : Nat) : Val :=
  MatchRoute.record (MatchRoute.record .released 16 (.str (needle field new))) 5 (.str (needle field old))

def expected (draft field : String) (old new : Nat) : Option (Val × Val × Val) := do
  let e ← edit field old new draft.toByteArray
  match e with
  | .error err => some (.node "Err" [.node "" [.nat err.code.toNat,.str (String.ofList err.message)]],
      .str draft,dropReceipt field old new)
  | .ok bytes => do
    let text ← String.fromUTF8? bytes
    return (.node "Ok" [unitVal],.str text,dropReceipt field old new)

private theorem run_step {w code p q s t c fuel} (at_ : code[p]? = some c)
    (live : c.last ≠ .ret) (moved : advance w c s = some (q,t)) :
    run w code (fuel+1) p s = run w code fuel q t := by
  unfold advance at moved
  obtain ⟨mid,body,step⟩ := Option.bind_eq_some_iff.mp moved
  simp [run,at_,live,body,step]

theorem run_exact (draft field : String) (old new : Nat) (fit : draft.toByteArray.size < 2^64) :
    (run world patchCode 27 0 (frame draft field old new)).map observe = expected draft field old new := by
  rw [format_prefix]
  let a := afterFormat draft field old new
  let b := a.set 41 (.ref 5 [])
  change (run world patchCode 16 15 a).map observe = _
  cases found : find draft.toByteArray (formatArg field old) with
  | none =>
    have moved : advance world patchCode[15] a = some (16,b.set 38 (.node "None" [])) := by
      change (some ((match find draft.toByteArray (needle field old).toByteArray with
        | none => Val.node "None" [] | some i => Val.node "Some" [.nat i]),b)).bind
          (fun ans => some (16,ans.2.set 38 ans.1)) = _
      rw [needle_bytes,found]
      rfl
    rw [run_step (code:=patchCode) (p:=15) (fuel:=15) rfl (by decide) moved]
    simp only [expected,edit,found]
    rfl
  | some i =>
    let c := b.set 38 (.node "Some" [.nat i])
    have moved : advance world patchCode[15] a = some (16,c) := by
      change (some ((match find draft.toByteArray (needle field old).toByteArray with
        | none => Val.node "None" [] | some i => Val.node "Some" [.nat i]),b)).bind
          (fun ans => some (16,ans.2.set 38 ans.1)) = _
      rw [needle_bytes,found]
      rfl
    rw [run_step (code:=patchCode) (p:=15) (fuel:=15) rfl (by decide) moved]
    let d := c.set 42 (.nat 1)
    have sw : advance world patchCode[16] c = some (17,d) := rfl
    rw [run_step (code:=patchCode) (p:=16) (fuel:=14) rfl (by decide) sw]
    let len := (needle field old).toByteArray.size
    let e := ((d.set 37 (.nat i)).set 47 (.ref 5 [])).set 46 (.nat len)
    have readLen : advance world patchCode[17] d = some (19,e) := rfl
    rw [run_step (code:=patchCode) (p:=17) (fuel:=13) rfl (by decide) readLen]
    have endFit : i + len < 2^64 := by
      change i + (needle field old).toByteArray.size < 2^64
      rw [needle_bytes]
      exact find_checked_end fit found
    have iFit : i < 2^64 := by omega
    have lenFit : len < 2^64 := by omega
    let f := e.set 48 (.node "" [.nat (i+len),.bool false])
    have add : advance world patchCode[19] e = some (20,f) := by
      have body : assignAll world e patchCode[19].body = (wordBinary "AddWithOverflow" 64 i len).map (e.set 48) := by
        have at37 : load e ⟨37,[]⟩ = some (.nat i) := rfl
        have at46 : load e ⟨46,[]⟩ = some (.nat len) := rfl
        change assignAll world e [(⟨48,[]⟩,.wordOp "AddWithOverflow" 64 (.at ⟨37,[]⟩) (.at ⟨46,[]⟩))] = _
        simp only [assignAll,List.foldlM_cons,List.foldlM_nil,Rhs.eval,Arg.eval,at37,at46,Option.bind_some]
        cases val : wordBinary "AddWithOverflow" 64 i len <;> simp [val,store,locate,put]
      unfold advance
      rw [body]
      have addValue : wordBinary "AddWithOverflow" 64 i len = some (.node "" [.nat (i+len),.bool false]) := by
        simp [wordBinary,iFit,lenFit,Nat.mod_eq_of_lt endFit,Nat.not_le_of_lt endFit]
        omega
      rw [addValue]
      rfl
    rw [run_step (code:=patchCode) (p:=19) (fuel:=12) rfl (by decide) add]
    let g := (((f.set 45 (.nat (i+len))).set 44 (.node "Range" [.nat i,.nat (i+len)])).set 50 (.ref 16 [])).set 49 (.str (needle field new))
    have range : advance world patchCode[20] f = some (21,g) := rfl
    rw [run_step (code:=patchCode) (p:=20) (fuel:=11) rfl (by decide) range]
    let changed := MatchBytes.replaceRange draft.toByteArray (needle field new).toByteArray i (i+len)
    have runReplace : run world patchCode 11 21 g =
      ((changed.bind String.fromUTF8?).map (fun text => (g.set 80 (.str text)).set 43 unitVal)).bind
        (fun t => run world patchCode 10 22 t) := by
      have emptyBody : assignAll world g patchCode[21].body = some g := rfl
      let c21 : Code := ⟨[],.call ⟨43,[]⟩ "std::string::String::replace_range::<std::ops::Range<usize>>" [.at ⟨1,[]⟩,.at ⟨44,[]⟩,.at ⟨49,[]⟩] 22⟩
      rw [run]
      rw [show patchCode[21]? = some c21 from rfl]
      have reduced : (do
          let c ← some c21
          let u ← assignAll world g c.body
          if c.last = .ret then some u else do
            let (pc,t) ← c.last.next world u
            run world patchCode 10 pc t) = (c21.last.next world g).bind (fun (pc,t) => run world patchCode 10 pc t) := rfl
      rw [reduced]
      have step : c21.last.next world g =
          ((changed.bind String.fromUTF8?).map (fun text => (22,(g.set 80 (.str text)).set 43 unitVal))) := by
        change ((do
          let bytes ← changed
          let text ← String.fromUTF8? bytes
          pure (unitVal,g.set 80 (.str text))).bind _) = _
        cases changed with
        | none => rfl
        | some bytes => cases hd : String.fromUTF8? bytes <;> simp [hd,store,locate,put]
      rw [step]
      cases changed with
      | none => rfl
      | some bytes => cases hd : String.fromUTF8? bytes <;> simp [hd,store,locate,put]
    rw [runReplace]
    have rewriteModel : edit field old new draft.toByteArray = changed.map Except.ok := by
      have lenEq : len = (formatArg field old).size := congrArg ByteArray.size (needle_bytes field old)
      simp only [edit,found,changed,lenEq,needle_bytes]
    rw [expected,rewriteModel]
    cases changed with
    | none => rfl
    | some bytes =>
      cases decoded : String.fromUTF8? bytes with
      | none => simp [decoded]
      | some text =>
        simp [decoded,Option.bind_some,Option.map_some]
        refine ⟨_, rfl, rfl⟩

theorem invoke_exact {cli : Array String} (gate : check cli = true)
    (draft field : String) (old new : Nat) (fieldOK : (field == "rendering_ms" || field == "total_ms") = true)
    (oldFit : old < 2^128) (newFit : new < 2^128) (fit : draft.toByteArray.size < 2^64) :
    invoke cli draft field old new = expected draft field old new := by
  simp only [invoke,gate,fieldOK,oldFit,newFit,fit,and_self,decide_true,guard]
  rw [compiled gate]
  exact run_exact draft field old new fit

end RegexRel.OneReader.RelationCliPatch
