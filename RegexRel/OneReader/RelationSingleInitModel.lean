import RegexRel.OneReader.RelationSingleInitExact

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State rootStore initSearch initialize_contract cap_reserves)
open RustSearchStorage (forCap nodeAt)
open TimedWorker (graphReserve NfaChecks)
open RelationFrontend (Reaches)
open RelationSearchCapture (singleCode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

theorem singleInit_model {img g svc b cap ms a rest}
    (checks : NfaChecks img) (valid : NfaWF (graphReserve g) g)
    (cg : (RelationKeys.cloneId (.single g)).body.check img = true)
    (gate : RelationKeys.gate img (.single g) = true)
    (positive : 0 < cap) (bsvc : svc.box = some b) (adm : BoxAdmissible b) :
    ∃ key,
      initSearch (tightSide g valid) cap (forCap cap) = some (singleRootState g key) ∧
      Reaches (proofWorld img (.single g) svc) singleCode [0,1,2,3,4,5,76,77,6,7,8,9,10]
        (initial (.single g) (.node "Config" (a::.nat cap::.nat ms::rest)))
        (SingleRootFrame g svc (.node "Config" (a::.nat cap::.nat ms::rest)) ms key) := by
  let profile : RustSearchMachine.Profile (.single g) := tightSide g valid
  obtain ⟨key,st,initialized,store,_,_,_,_,_,edges,_,gen,obs⟩ := initialize_contract profile cap (forCap cap) positive (cap_reserves cap positive)
  have rootRead : nodeAt st.store 0 = some ⟨key,none⟩ := by rw [store]; rfl
  have started := edges.initialized _ rootRead
  change RustNfaStep.startSubset g g.states.length = some key at started
  have eqState : st = singleRootState g key := by
    cases st with
    | mk data generated observations =>
      simp only [State.store,State.generated,State.observations] at store gen obs
      subst data; subst generated; subst observations; rfl
  exact ⟨key,by simpa [profile,eqState] using initialized,singleInit_exact checks valid cg gate started bsvc adm⟩

end RegexRel.OneReader.RelationSearch
