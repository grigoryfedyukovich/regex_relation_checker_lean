import RegexRel.OneReader.RelationOutcomeCallerPacket

/-! Both relation constructor captures have no direct drop terminator. The
logging interpreter proves that fact about a returning execution instead of
silently discarding a journal. Nested services retain their own obligations. -/
namespace RegexRel.OneReader.RelationOutcomeCaller
open RelationOutcome RelationOutcomeCapture
open MatchRelA4BaseReport (Runtime Value)
open ReportDropJournal (Journal runLogged nextLogged)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def noDrop : End → Bool
  | .drop .. => false
  | _ => true

private theorem next_noDrop (w : World) (s : Store) (e : End) (h : noDrop e = true) :
    nextLogged w s e = (e.next w s).map (·,([] : Journal)) := by
  cases e <;> simp [noDrop,nextLogged] at h ⊢

private theorem run_noDrop (w : World) (g : List Code) (safe : ∀ c ∈ g, noDrop c.last = true)
    (fuel pc : Nat) (s : Store) :
    runLogged w g fuel pc s = (run w g fuel pc s).map (·,([] : Journal)) := by
  induction fuel generalizing pc s with
  | zero => rfl
  | succ fuel ih =>
    cases hc : g[pc]? with
    | none => simp [runLogged,run,hc]
    | some c =>
      have member := List.mem_of_getElem? hc
      cases hs : assignAll w s c.body with
      | none => simp [runLogged,run,hc,hs]
      | some mid =>
        simp only [runLogged,run,hc,hs,bind,Option.bind_some]
        by_cases ret : c.last = .ret
        · simp [ret]
        · simp only [ret,if_false]
          rw [next_noDrop w mid c.last (safe c member)]
          cases hn : c.last.next w mid with
          | none => rfl
          | some pair =>
            obtain ⟨next,store⟩ := pair
            simp only [Option.map_some,Option.bind_some]
            rw [ih next store]
            cases run w g fuel next store <;> rfl

private theorem selected_noDrop (q : RustSearchMachine.Query) :
    ∀ c ∈ (selectedBody q).code, noDrop c.last = true := by
  cases q
  · exact List.all_eq_true.mp (show emptyCode.all (fun c => noDrop c.last) = true by decide)
  · exact List.all_eq_true.mp (show binaryCode.all (fun c => noDrop c.last) = true by decide)

theorem invokeLogged_emptyJournal (img : Array String) (r : Runtime) (enc : Value → Val) (q : Request) :
    invokeLogged img r enc q = (invoke img r enc q).map (·,([] : Journal)) := by
  by_cases gate : admitted img q.task = true
  · obtain ⟨body,_,_,_,_⟩ := admitted_parts gate
    have compiled := (selectedBody q.task).compiled body
    simp only [invokeLogged,invoke,gate,guard,ite_true,compiled,bind,pure,Option.bind_some]
    rw [run_noDrop _ _ (selected_noDrop q.task)]
    cases run (world img r enc) (selectedBody q.task).code (selectedBody q.task).code.length 0
      (frame q BaseReport.scratch) <;> rfl
  · simp [invokeLogged,invoke,gate,guard]

end RegexRel.OneReader.RelationOutcomeCaller
