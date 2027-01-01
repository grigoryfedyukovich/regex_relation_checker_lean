import RegexRel.OneReader.RelationSingleInitBase

/-! Original two-graph BFS initialization: one clock, both checked NFA start
subsets, one admitted Box allocation, and an actual checked ProductKey clone.
The Box receipt is E3 input, not a theorem about allocation success. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RelationSearchCapture (productCode)
open TimedWorker (graphReserve NfaChecks vec)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

def productClock (s : Store) (now : Nat) : Store :=
  (((s.set cursorSlot (.nat 1)).set clockSlot (.node "Clock" [.node "Now" [.nat now]])).set 5 (.nat now))

theorem productInitClock0 {img k l r svc s} (h : s cursorSlot = .nat 0) (j : s clockSlot = .node "Clock" []) :
    advance (proofWorld img (.product k l r) svc) productCode[0] s = some (1,productClock s (svc.now 0)) := by
  have cl : (proofWorld img (.product k l r) svc).call "Instant::now" [] s =
      some (.nat (svc.now 0),(s.set cursorSlot (.nat 1)).set clockSlot (.node "Clock" [.node "Now" [.nat (svc.now 0)]])) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_now]
    simp [consumeClock,clockCursor,events,h,j]
  simp [advance,productCode,assignAll,End.next,store,locate,walk,put,cl,productClock]

def productDuration (s : Store) (ms : Nat) : Store := (s.set 7 (.nat ms)).set 6 (.nat (ms*1000000))

theorem productInitDuration1 {img k l r svc s ms a cap rest} (ref : s 4 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: .nat ms :: rest)) :
    advance (proofWorld img (.product k l r) svc) productCode[1] s = some (2,productDuration s ms) := by
  let t := s.set 7 (.nat ms)
  have called : (proofWorld img (.product k l r) svc).call "Duration::from_millis" [.nat ms] t =
      some (.nat (ms*1000000),t) := by rw [proofWorld_other _ _ _ _ _ _ (by decide),call_duration]
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[1].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,ref,cfg]
  rw [advance,assigned]
  have h : t 7 = .nat ms := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,h,called,productDuration,t]

theorem productInitStart2 {img k l r svc s ks} (checks : NfaChecks img)
    (valid : NfaWF (graphReserve l) l) (ref : s 2 = .ref 505 [])
    (graph : s 505 = BuilderEntry.encodeNfa l)
    (start : RustNfaStep.startSubset l l.states.length = some ks) :
    advance (proofWorld img (.product k l r) svc) productCode[2] s = some (3,s.set 9 (vec ks)) := by
  have read : deref s (.ref 505 []) = some (BuilderEntry.encodeNfa l) := by simp [deref,sub,graph]
  have called : (proofWorld img (.product k l r) svc).call "Nfa::start_subset" [.ref 505 []] s = some (vec ks,s) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_start,startCall_exact checks read valid,start]
    rfl
  simp [advance,productCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,ref,called]

theorem productInitStart3 {img k l r svc s ks} (checks : NfaChecks img)
    (valid : NfaWF (graphReserve r) r) (ref : s 3 = .ref 506 [])
    (graph : s 506 = BuilderEntry.encodeNfa r)
    (start : RustNfaStep.startSubset r r.states.length = some ks) :
    advance (proofWorld img (.product k l r) svc) productCode[3] s = some (4,s.set 10 (vec ks)) := by
  have read : deref s (.ref 506 []) = some (BuilderEntry.encodeNfa r) := by simp [deref,sub,graph]
  have called : (proofWorld img (.product k l r) svc).call "Nfa::start_subset" [.ref 506 []] s = some (vec ks,s) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_start,startCall_exact checks read valid,start]
    rfl
  simp [advance,productCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,ref,called]

def productBox (q : Query) (s : Store) (left right : List Nat) (b : BoxReceipt) : Store :=
  (((s.set 8 (RelationKeys.product left right)).set boxSlot backing).set 12 (boxValue q b))

theorem productInitBox4 {img k l r svc s left right b} (bsvc : svc.box = some b)
    (hl : s 9 = vec left) (hr : s 10 = vec right) (free : s boxSlot = .released) :
    advance (proofWorld img (.product k l r) svc) productCode[4] s = some (5,productBox (.product k l r) s left right b) := by
  let t := s.set 8 (RelationKeys.product left right)
  have called : (proofWorld img (.product k l r) svc).call "Box::<[analysis::SearchNode<analysis::ProductKey>; 1]>::new_uninit" [] t =
      some (boxValue (.product k l r) b,t.set boxSlot backing) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change newBox (.product k l r) svc.box t = _
    change s 503 = .released at free
    simp [newBox,bsvc,t,Store.set,boxSlot,free]
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[4].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,hl,hr,RelationKeys.product]
  rw [advance,assigned]
  simp [productCode,End.next,store,locate,walk,put,called,productBox,t]

def productClone (s : Store) (left right : List Nat) : Store :=
  (s.set 15 (.ref 8 [])).set 14 (RelationKeys.product left right)

theorem productInitClone5 {img k l r svc s left right} (gate : (RelationKeys.cloneId (.product k l r)).body.check img = true)
    (h : s 8 = RelationKeys.product left right) :
    advance (proofWorld img (.product k l r) svc) productCode[5] s = some (6,productClone s left right) := by
  let t := s.set 15 (.ref 8 [])
  have read : deref t (.ref 8 []) = some (RelationKeys.encode (.product k l r) (left,right)) := by
    simp [t,deref,sub,Store.set,h,RelationKeys.encode]
  have cloned := cloneCall_exact gate (left,right) read
  have called : (proofWorld img (.product k l r) svc).call "<analysis::ProductKey as Clone>::clone" [.ref 8 []] t =
      some (RelationKeys.product left right,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (cloneCall img (.product k l r) t (.ref 8 [])).map _ = _
    rw [cloned]
    rfl
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[5].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have ref : t 15 = .ref 8 [] := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,ref,called,productClone,t]

end RegexRel.OneReader.RelationSearch
