import RegexRel.OneReader.RefusalFitAssumptionsWorld
import RegexRel.OneReader.RefusalFitAssumptionsBody

namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ClosedImage ValueMemory ClosedCallbacks ReportAssumptions ReportAssumptionsCapture
open MatchJSON (Settings)
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000

theorem assumptions_call (cfg : Setup) (obs : Bool) (caller : String) (d : Nat)
    {address journal} (ext : ReportE3 cfg address journal) (allocation : AllocationFit address)
    (gate : descendantsGate cfg.pin cfg.img = true) (alphabet : alphabetGate cfg.img = true)
    (notBackend : caller ≠ SyncWorker.backendName) (notWorker : caller ≠ SyncWorker.workerName)
    (funded : 29 ≤ cfg.fuel) (s : Store) (root : Nat) (c : Settings) (tail : List Val)
    (held : s root = reportConfig c tail) (tailInert : ∀ k, tail.map (ClosedStack.push k) = tail)
    (words : WordFit c) :
    (inside cfg obs (d+2) caller).call "assumptions" [.ref root []] s = some (expectedVec c,s) := by
  apply child_eval cfg obs caller .assumptions (descendants_ready cfg gate .assumptions)
    notBackend notWorker (d+1) [.ref root []] s rfl
  intro k wide
  let initial := ClosedStack.enter k [.ref root []] s
  have arg : initial 1 = .ref (root+k) [] :=
    ClosedStack.argument (args := [.ref root []]) (v := .ref root []) s (by omega : 0+1 < k) rfl
  have initialCfg : initial (root+k) = reportConfig c tail := by
    simp only [initial,enter_parent_slot,held,push_reportConfig _ _ _ (tailInert k)]
  have unset : initial slot = .released := by
    have small : 90 < k := by omega
    simp [initial,ClosedStack.enter,slot,small,push_released]
  have ops := assumptions_ops cfg obs d ext alphabet c (root+k) tail words
  obtain ⟨out,ran,res,kept⟩ := assumptions_body_exact ops initial funded (by omega : 91 < k) (by omega)
    arg initialCfg unset allocation.nonzero allocation.word allocation.aligned allocation.masked
  change (run (inside cfg obs (d+1) "assumptions") assumptionsCode cfg.fuel 0 initial).bind (ClosedStack.finish k) = _
  rw [ran]
  exact finish_plain rfl kept (by rw [res]; exact pop_inert (by simp [expectedVec,push_node,push_strings,push_string]))

end RegexRel.OneReader.RefusalFit
