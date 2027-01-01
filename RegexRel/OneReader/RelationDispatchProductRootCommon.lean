import RegexRel.OneReader.RelationDispatchProductDriverFacts
import RegexRel.OneReader.RelationProductInitModel

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State initSearch initialize_contract cap_reserves)
open RustSearchStorage (forCap nodeAt)
open RustSearchExpand (Ready)
open RelationFrontend (Reaches)
open RelationSearchCapture (productCode)
open TimedWorker (NfaChecks graphReserve)

theorem product_root_common {q l r svc cap ms a rest key s}
    (h : ProductRootFrame q l r svc (.node "Config" (a::.nat cap::.nat ms::rest)) ms key s) :
    ProductCommon q l r (productRootState q l r key) svc cap (ms*1000000) a (.nat ms::rest) s :=
  ⟨h.state,h.query,h.leftRef,h.rightRef,h.configRef,h.leftGraph,h.rightGraph,h.config,h.started,h.duration,
    h.cursor,⟨_,h.clockLog⟩,⟨[],h.dropLog⟩⟩

/-- The actual initialized product state is also exactly the source
root, ready for the model's independent FIFO driver. -/
theorem product_root_start_ready {q l r cap key vl vr}
    (positive : 0 < cap)
    (initialized : initSearch ((tightSide l vl,tightSide r vr) : RustSearchMachine.Profile (.product q l r))
      cap (forCap cap) = some (productRootState q l r key)) :
    RustSearchMachine.start (.product q l r) (tightSide l vl,tightSide r vr) = some key ∧
      Ready (query:=.product q l r) (tightSide l vl,tightSide r vr) cap (productRootState q l r key) := by
  obtain ⟨root,st,ran,shape,fit,safe,valid,agrees,parents,edges,word,gen,obs⟩ :=
    initialize_contract (query:=.product q l r) ((tightSide l vl,tightSide r vr) : RustSearchMachine.Profile (.product q l r))
      cap (forCap cap) positive (cap_reserves cap positive)
  rw [initialized] at ran
  cases ran
  have read : nodeAt (productRootState q l r key).store 0 = some ⟨key,none⟩ := rfl
  exact ⟨edges.initialized _ read,⟨safe,parents,edges,rfl,by simp [productRootState,RustSearchInit.rootStore]⟩⟩

end RegexRel.OneReader.RelationSearch
