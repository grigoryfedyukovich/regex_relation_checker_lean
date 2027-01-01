import RegexRel.OneReader.RelationSingleAttemptExact

/-! Search initialization through the original clock, NFA start, and Box
allocation call. The abstract Box receipt is explicitly an E3 premise;
this does not assert allocator success or physical layout. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RelationSearchCapture (singleCode)
open TimedWorker (graphReserve NfaChecks vec)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

structure BoxAdmissible (b : BoxReceipt) : Prop where
  alignmentPositive : 0 < b.alignment
  alignmentBound : b.alignment < 2^64
  alignmentPower : Nat.land b.alignment (b.alignment-1) = 0
  addressPositive : 0 < b.address
  addressBound : b.address < 2^64
  addressMask : Nat.land b.address (b.alignment-1) = 0
  aligned : b.address % b.alignment = 0
  sizeBound : b.size < 2^64

def singleClock (s : Store) (now : Nat) : Store :=
  (((s.set cursorSlot (.nat 1)).set clockSlot (.node "Clock" [.node "Now" [.nat now]])).set 3 (.nat now))

theorem initClock0 {img g svc s} (h : s cursorSlot = .nat 0) (j : s clockSlot = .node "Clock" []) :
    advance (proofWorld img (.single g) svc) singleCode[0] s =
      some (1,singleClock s (svc.now 0)) := by
  have cl : (proofWorld img (.single g) svc).call "Instant::now" [] s =
      some (.nat (svc.now 0),(s.set cursorSlot (.nat 1)).set clockSlot (.node "Clock" [.node "Now" [.nat (svc.now 0)]])) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_now]
    simp [consumeClock,clockCursor,events,h,j]
  simp [advance,singleCode,assignAll,End.next,store,locate,walk,put,cl,singleClock]

def singleDuration (s : Store) (ms : Nat) : Store := (s.set 5 (.nat ms)).set 4 (.nat (ms*1000000))

theorem initDuration1 {img g svc s ms a cap rest} (r : s 2 = .ref 507 [])
    (cfg : s 507 = .node "Config" (a :: .nat cap :: .nat ms :: rest)) :
    advance (proofWorld img (.single g) svc) singleCode[1] s = some (2,singleDuration s ms) := by
  let t := s.set 5 (.nat ms)
  have called : (proofWorld img (.single g) svc).call "Duration::from_millis" [.nat ms] t =
      some (.nat (ms*1000000),t) := by rw [proofWorld_other _ _ _ _ _ _ (by decide),call_duration]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[1].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,r,cfg]
  rw [advance,assigned]
  have h : t 5 = .nat ms := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,h,called,singleDuration,t]

theorem initStart2 {img g svc s ks} (checks : NfaChecks img)
    (valid : NfaWF (graphReserve g) g) (r : s 1 = .ref 505 [])
    (graph : s 505 = BuilderEntry.encodeNfa g)
    (start : RustNfaStep.startSubset g g.states.length = some ks) :
    advance (proofWorld img (.single g) svc) singleCode[2] s = some (3,s.set 7 (vec ks)) := by
  have read : deref s (.ref 505 []) = some (BuilderEntry.encodeNfa g) := by simp [deref,sub,graph]
  have called : (proofWorld img (.single g) svc).call "Nfa::start_subset" [.ref 505 []] s = some (vec ks,s) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_start,startCall_exact checks read valid,start]
    rfl
  simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called]

def singleBox (g : Nfa) (s : Store) (key : List Nat) (b : BoxReceipt) : Store :=
  (((s.set 6 (RelationKeys.subset key)).set boxSlot backing).set 9 (boxValue (.single g) b))

theorem initBox3 {img g svc s key b} (bsvc : svc.box = some b) (h : s 7 = vec key)
    (free : s boxSlot = .released) :
    advance (proofWorld img (.single g) svc) singleCode[3] s = some (4,singleBox g s key b) := by
  let t := s.set 6 (RelationKeys.subset key)
  have called : (proofWorld img (.single g) svc).call "Box::<[analysis::SearchNode<SubsetKey>; 1]>::new_uninit" [] t =
      some (boxValue (.single g) b,t.set boxSlot backing) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change newBox (.single g) svc.box t = _
    change s 503 = .released at free
    simp [newBox,bsvc,t,Store.set,boxSlot,free]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[3].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,h,RelationKeys.subset]
  rw [advance,assigned]
  simp [singleCode,End.next,store,locate,walk,put,called,singleBox,t]

def singleClone (s : Store) (key : List Nat) : Store :=
  (s.set 12 (.ref 6 [])).set 11 (RelationKeys.subset key)

theorem initClone4 {img g svc s key} (gate : (RelationKeys.cloneId (.single g)).body.check img = true)
    (h : s 6 = RelationKeys.subset key) :
    advance (proofWorld img (.single g) svc) singleCode[4] s = some (5,singleClone s key) := by
  let t := s.set 12 (.ref 6 [])
  have read : deref t (.ref 6 []) = some (RelationKeys.encode (.single g) key) := by
    simp [t,deref,sub,Store.set,h,RelationKeys.encode]
  have cloned := cloneCall_exact gate key read
  have called : (proofWorld img (.single g) svc).call "<SubsetKey as Clone>::clone" [.ref 6 []] t =
      some (RelationKeys.subset key,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    change (cloneCall img (.single g) t (.ref 6 [])).map _ = _
    rw [cloned]
    rfl
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[4].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 12 = .ref 6 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,singleClone,t]

end RegexRel.OneReader.RelationSearch
