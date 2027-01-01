import RegexRel.OneReader.RelationProductInitBox
import RegexRel.OneReader.RelationProductInitCollections

/-! Checked product-BFS entry for all three relation queries. The original
MIR state at bb11 agrees exactly with the source search root, including both
live NFA owners, configuration, clock observation and Box retirement. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State rootStore)
open TimedWorker (graphReserve NfaChecks vec)
open RelationFrontend (Reaches)
open RelationSearchCapture (productCode)
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

def productRootState (k : ProductQuery) (l r : Nfa) (key : List Nat × List Nat) : State (.product k l r) := ⟨rootStore key,0,0⟩

def productRootMatches (k : ProductQuery) (l r : Nfa) (st : State (.product k l r)) (s : Store) : Prop :=
  s 11 = actualNodes (.product k l r) st.store ∧ s 17 = visited (.product k l r) st.store.visited ∧
    s 20 = queue st.store.queue ∧ s 22 = .nat st.generated

structure ProductRootFrame (k : ProductQuery) (l r : Nfa) (svc : Services) (cfg : Val) (ms : Nat)
    (key : List Nat × List Nat) (s : Store) : Prop where
  state : productRootMatches k l r (productRootState k l r key) s
  query : s 1 = RelationValidator.queryValue k
  leftRef : s 2 = .ref 505 []
  leftGraph : s 505 = BuilderEntry.encodeNfa l
  rightRef : s 3 = .ref 506 []
  rightGraph : s 506 = BuilderEntry.encodeNfa r
  configRef : s 4 = .ref 507 []
  config : s 507 = cfg
  started : s 5 = .nat (svc.now 0)
  duration : s 6 = .nat (ms*1000000)
  cursor : s cursorSlot = .nat 1
  clockLog : s clockSlot = .node "Clock" [.node "Now" [.nat (svc.now 0)]]
  dropLog : s dropSlot = .node "Drops" []
  boxFreed : s boxSlot = .released

/-- Both start subsets are actual first-party calls, and the new node and
visited key are actual ProductKey constructions. No starting product key or
storage content is a supplied compiled return. -/
theorem productInit_exact {img k l r svc b left right cap ms a rest}
    (checks : NfaChecks img) (validL : NfaWF (graphReserve l) l) (validR : NfaWF (graphReserve r) r)
    (cg : (RelationKeys.cloneId (.product k l r)).body.check img = true)
    (gate : RelationKeys.gate img (.product k l r) = true)
    (startL : RustNfaStep.startSubset l l.states.length = some left)
    (startR : RustNfaStep.startSubset r r.states.length = some right)
    (bsvc : svc.box = some b) (adm : BoxAdmissible b) :
    Reaches (proofWorld img (.product k l r) svc) productCode [0,1,2,3,4,5,6,88,89,7,8,9,10,11]
      (initial (.product k l r) (.node "Config" (a::.nat cap::.nat ms::rest)))
      (ProductRootFrame k l r svc (.node "Config" (a::.nat cap::.nat ms::rest)) ms (left,right)) := by
  let q := Query.product k l r
  let cfg := Val.node "Config" (a::.nat cap::.nat ms::rest)
  let s0 := initial q cfg
  let s1 := productClock s0 (svc.now 0)
  let s2 := productDuration s1 ms
  let s3 := s2.set 9 (vec left)
  let s4 := s3.set 10 (vec right)
  let s5 := productBox q s4 left right b
  let s6 := productClone s5 left right
  let s88 := productAlign k l r s6 left right b
  let s89 := productNonNull s88 b
  let s7 := productBoxDone s89 (productRootNode k l r left right)
  let s8 := s7.set 17 (visited q [])
  let s9 := productInitInserted k l r s8 left right
  let s10 := productInitQueue s9
  let s11 := s10.set 22 (.nat 0)
  have cursor0 : s0 cursorSlot = .nat 0 := by simp [s0,q,initial,Store.set,cursorSlot]
  have clock0 : s0 clockSlot = .node "Clock" [] := by simp [s0,q,initial,Store.set,clockSlot,cursorSlot]
  have r1 : s1 4 = .ref 507 [] := by simp [s1,s0,q,productClock,initial,Store.set,clockSlot,cursorSlot]
  have cfg1 : s1 507 = cfg := by simp [s1,s0,q,productClock,initial,Store.set,clockSlot,cursorSlot,dropSlot]
  have gr2 : s2 2 = .ref 505 [] := by simp [s2,s1,s0,q,productDuration,productClock,initial,Store.set,clockSlot,cursorSlot]
  have g2 : s2 505 = BuilderEntry.encodeNfa l := by simp [s2,s1,s0,q,productDuration,productClock,initial,Store.set,clockSlot,cursorSlot]
  have gr3 : s3 3 = .ref 506 [] := by simp [s3,s2,s1,s0,q,productDuration,productClock,initial,Store.set,clockSlot,cursorSlot]
  have g3 : s3 506 = BuilderEntry.encodeNfa r := by simp [s3,s2,s1,s0,q,productDuration,productClock,initial,Store.set,clockSlot,cursorSlot]
  have free4 : s4 boxSlot = .released := by simp [s4,s3,s2,s1,s0,q,productDuration,productClock,initial,Store.set,boxSlot,clockSlot,cursorSlot,dropSlot]
  have left4 : s4 9 = vec left := by simp [s4,s3,Store.set]
  have right4 : s4 10 = vec right := by simp [s4,Store.set]
  have key5 : s5 8 = RelationKeys.product left right := by simp [s5,productBox,Store.set,boxSlot]
  have box6 : s6 12 = boxValue q b := by simp [s6,s5,productClone,productBox,Store.set,boxSlot]
  have back6 : s6 boxSlot = backing := by simp [s6,s5,productClone,productBox,Store.set,boxSlot]
  have clone6 : s6 14 = RelationKeys.product left right := by simp [s6,productClone,Store.set]
  have ptr88 : s88 136 = productPtrValue b := by simp [s88,productAlign,Store.set]
  have ptr89 : s89 136 = productPtrValue b := by simp [s89,productNonNull,Store.set,ptr88]
  have box89 : s89 12 = boxValue q b := by simp [s89,s88,productNonNull,productAlign,Store.set,box6]
  have back89 : s89 boxSlot = backing := by simp [s89,s88,productNonNull,productAlign,Store.set,boxSlot,show s6 503 = backing from back6]
  have node89 : s89 13 = productRootNode k l r left right := by simp [s89,s88,productNonNull,productAlign,Store.set]
  have tab8 : s8 17 = visited q [] := by simp [s8,Store.set]
  have key8 : s8 8 = RelationKeys.product left right := by
    simp [s8,s7,s89,s88,s6,productBoxDone,productNonNull,productAlign,productClone,Store.set,boxSlot,key5]
  have post : ProductRootFrame k l r svc cfg ms (left,right) s11 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [productRootMatches,productRootState,actualNodes,RelationActualNodes.nodesVal,rootStore,
        s11,s10,s9,s8,s7,s89,s88,s6,s5,s4,s3,s2,s1,s0,q,productInitQueue,productInitInserted,productBoxDone,productNonNull,
        productAlign,productClone,productBox,productDuration,productClock,initial,Store.set,cursorSlot,clockSlot,dropSlot,boxSlot,productRootNode]
  apply Reaches.step rfl (productInitClock0 cursor0 clock0)
  apply Reaches.step rfl (productInitDuration1 r1 cfg1)
  apply Reaches.step rfl (productInitStart2 checks validL gr2 g2 startL)
  apply Reaches.step rfl (productInitStart3 checks validR gr3 g3 startR)
  apply Reaches.step rfl (productInitBox4 bsvc left4 right4 free4)
  apply Reaches.step rfl (productInitClone5 cg key5)
  apply Reaches.step rfl (productInitAlign6 bsvc adm box6 back6 clone6)
  apply Reaches.step rfl (productInitNonNull88 bsvc adm ptr88)
  apply Reaches.step rfl (productInitFinish89 bsvc adm ptr89 box89 back89 node89)
  apply Reaches.step rfl (productInitSet7 (s:=s7))
  apply Reaches.step rfl (productInitInsert8 gate tab8 key8)
  apply Reaches.step rfl (productInitQueue9 (s:=s9))
  apply Reaches.step rfl (productInitCounter10 (s:=s10))
  exact Reaches.stop post

end RegexRel.OneReader.RelationSearch
