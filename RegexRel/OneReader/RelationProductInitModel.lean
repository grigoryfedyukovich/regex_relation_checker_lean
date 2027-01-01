import RegexRel.OneReader.RelationProductInitExact

/-! The actual product initialization path refines the independent source
initialization function. Its starting keys exist from the source theorem,
so the caller need not supply the two subset results. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State rootStore initSearch initialize_contract cap_reserves)
open RustSearchStorage (forCap nodeAt)
open TimedWorker (graphReserve NfaChecks)
open RelationFrontend (Reaches)
open RelationSearchCapture (productCode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

theorem productInit_model {img k l r svc b cap ms a rest}
    (checks : NfaChecks img) (validL : NfaWF (graphReserve l) l) (validR : NfaWF (graphReserve r) r)
    (cg : (RelationKeys.cloneId (.product k l r)).body.check img = true)
    (gate : RelationKeys.gate img (.product k l r) = true)
    (positive : 0 < cap) (bsvc : svc.box = some b) (adm : BoxAdmissible b) :
    ∃ left right,
      initSearch ((tightSide l validL,tightSide r validR) : RustSearchMachine.Profile (.product k l r)) cap (forCap cap) =
        some (productRootState k l r (left,right)) ∧
      Reaches (proofWorld img (.product k l r) svc) productCode [0,1,2,3,4,5,6,88,89,7,8,9,10,11]
        (initial (.product k l r) (.node "Config" (a::.nat cap::.nat ms::rest)))
        (ProductRootFrame k l r svc (.node "Config" (a::.nat cap::.nat ms::rest)) ms (left,right)) := by
  let profile : RustSearchMachine.Profile (.product k l r) := (tightSide l validL,tightSide r validR)
  obtain ⟨key,st,initialized,store,_,_,_,_,_,edges,_,gen,obs⟩ := initialize_contract profile cap (forCap cap) positive (cap_reserves cap positive)
  rcases key with ⟨left,right⟩
  have rootRead : nodeAt st.store 0 = some ⟨(left,right),none⟩ := by rw [store]; rfl
  have started := edges.initialized _ rootRead
  change (do let x ← RustNfaStep.startSubset l l.states.length
             let y ← RustNfaStep.startSubset r r.states.length
             return (x,y)) = some (left,right) at started
  cases hl : RustNfaStep.startSubset l l.states.length with
  | none => simp [hl] at started
  | some actualL =>
    cases hr : RustNfaStep.startSubset r r.states.length with
    | none => simp [hl,hr] at started
    | some actualR =>
      have keys : actualL = left ∧ actualR = right := by simpa [hl,hr] using started
      have hl' : RustNfaStep.startSubset l l.states.length = some left := hl.trans (congrArg some keys.1)
      have hr' : RustNfaStep.startSubset r r.states.length = some right := hr.trans (congrArg some keys.2)
      have eqState : st = productRootState k l r (left,right) := by
        cases st with
        | mk data generated observations =>
          simp only [State.store,State.generated,State.observations] at store gen obs
          subst data; subst generated; subst observations; rfl
      refine ⟨left,right,?_,productInit_exact checks validL validR cg gate hl' hr' bsvc adm⟩
      simpa [profile,eqState] using initialized

end RegexRel.OneReader.RelationSearch
