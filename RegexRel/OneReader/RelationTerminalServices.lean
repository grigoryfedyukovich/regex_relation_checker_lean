import RegexRel.OneReader.RelationSearchWorldFacts
import RegexRel.OneReader.RelationActualNodes

/-! Shared exact service equations for the actual search terminal branches.
Clock values are E3 receipts; the original stopped_result body executes with
those receipts. Every Drop event records the pre-drop owner and marks the
place released in the live value store. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def elapsedEvent (old current : Nat) : Val := .node "Elapsed" [.nat old,.nat current,.nat (current-old)]
def nowEvent (current : Nat) : Val := .node "Now" [.nat current]
def terminalClock (s : Store) (i : Nat) (log : List Val) (event : Val) : Store :=
  (s.set cursorSlot (.nat (i+1))).set clockSlot (.node "Clock" (log++[event]))

theorem elapsedReceipt_exact {svc s old i log} (cursor : s cursorSlot = .nat i)
    (journal : s clockSlot = .node "Clock" log) (mono : old ≤ svc.now i) :
    consumeClock svc s (some old) = some (svc.now i-old,terminalClock s i log (elapsedEvent old (svc.now i))) := by
  simp [consumeClock,clockCursor,events,cursor,journal,mono,terminalClock,elapsedEvent]

theorem nowReceipt_exact {svc s i log} (cursor : s cursorSlot = .nat i)
    (journal : s clockSlot = .node "Clock" log) :
    consumeClock svc s none = some (svc.now i,terminalClock s i log (nowEvent (svc.now i))) := by
  simp [consumeClock,clockCursor,events,cursor,journal,terminalClock,nowEvent]

theorem terminalElapsedCall {img q svc s r old i log} (read : deref s r = some (.nat old))
    (cursor : s cursorSlot = .nat i) (journal : s clockSlot = .node "Clock" log) (mono : old ≤ svc.now i) :
    (proofWorld img q svc).call "Instant::elapsed" [r] s =
      some (.nat (svc.now i-old),terminalClock s i log (elapsedEvent old (svc.now i))) := by
  rw [proofWorld_other _ _ _ _ _ _ (by decide),call_elapsed _ _ _ _ _ _ read,elapsedReceipt_exact cursor journal mono]
  rfl

theorem terminalNowCall {img q svc s i log} (cursor : s cursorSlot = .nat i)
    (journal : s clockSlot = .node "Clock" log) :
    (proofWorld img q svc).call "Instant::now" [] s =
      some (.nat (svc.now i),terminalClock s i log (nowEvent (svc.now i))) := by
  rw [proofWorld_other _ _ _ _ _ _ (by decide),call_now,nowReceipt_exact cursor journal]
  rfl

theorem terminalStoppedCall {img q svc s status vis gen old i log} (gate : RelationStopped.body.check img = true)
    (cursor : s cursorSlot = .nat i) (journal : s clockSlot = .node "Clock" log) (mono : old ≤ svc.now i) :
    (proofWorld img q svc).call "analysis::stopped_result" [status,.nat vis,.nat gen,.nat old] s =
      some (RelationStopped.expected status vis gen (svc.now i-old),terminalClock s i log (elapsedEvent old (svc.now i))) := by
  rw [proofWorld_other _ _ _ _ _ _ (by decide)]
  change (do let (elapsed,t) ← consumeClock svc s (some old)
             return (← RelationStopped.invoke img status vis gen old elapsed,t)) = _
  rw [elapsedReceipt_exact cursor journal mono]
  simp [RelationStopped.exact gate]

def directDrop (s : Store) (slot : Nat) : Val := .node "Drop" [.ref slot [],s slot]
def terminalDropStore (s : Store) (slot : Nat) (log : List Val) : Store :=
  (s.set dropSlot (.node "Drops" (log++[directDrop s slot]))).set slot .released

theorem terminalDrop_exact {img q svc s slot next log} (journal : s dropSlot = .node "Drops" log) :
    advance (proofWorld img q svc) ⟨[],.drop ⟨slot,[]⟩ next⟩ s = some (next,terminalDropStore s slot log) := by
  have call : (proofWorld img q svc).call "@drop" [.ref slot [],s slot] s =
      some (unit,s.set dropSlot (.node "Drops" (log++[directDrop s slot]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_drop]
    simp [dropCall,events,journal,directDrop,unit]
  simp [advance,assignAll,End.next,dropArgs,finishDrop,locate,sub,put,call,terminalDropStore,unit,bind]

theorem terminalDrop_log {s : Store} {slot : Nat} (ne : dropSlot ≠ slot) (log : List Val) :
    terminalDropStore s slot log dropSlot = .node "Drops" (log++[directDrop s slot]) := by
  simp [terminalDropStore,Store.set,ne]

theorem terminalDrop_other {s : Store} {slot k : Nat} (drop : k ≠ dropSlot) (ne : k ≠ slot) (log : List Val) :
    terminalDropStore s slot log k = s k := by simp [terminalDropStore,Store.set,drop,ne]

end RegexRel.OneReader.RelationSearch
