import RegexRel.OneReader.RelationTerminalDrops

namespace RegexRel.OneReader.RelationSearch
open MatchReport (RawResult)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

structure TerminalReturn (raw : RawResult) (i : Nat) (clock drops : List Val) (released : List Nat) (s : Store) : Prop where
  packet : s 0 = BaseReport.outcomeValue raw
  cursor : s cursorSlot = .nat i
  clockLog : s clockSlot = .node "Clock" clock
  dropLog : s dropSlot = .node "Drops" drops
  retired : ∀ slot ∈ released, s slot = .released

/-- The exact original destructor path returns the same result and clock
journal and appends precisely the pre-drop owner values. -/
theorem terminalReturn_exact {img q svc code pc slots s raw i clock log}
    (route : DropRoute code pc slots) (distinct : slots.Nodup) (zero : 0 ∉ slots)
    (cursorAway : cursorSlot ∉ slots) (clockAway : clockSlot ∉ slots) (dropAway : dropSlot ∉ slots)
    (packet : s 0 = BaseReport.outcomeValue raw) (cursor : s cursorSlot = .nat i)
    (clockLog : s clockSlot = .node "Clock" clock) (journal : s dropSlot = .node "Drops" log) :
    Returns (proofWorld img q svc) code pc s
      (TerminalReturn raw i clock (log++slots.map (directDrop s)) slots) := by
  obtain ⟨fuel,t,eq,ran⟩ := dropRoute_returns (img:=img) (q:=q) (svc:=svc) route s log journal
  refine ⟨fuel,t,?_,ran⟩
  rw [eq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [dropMany_other _ _ _ _ (by decide) zero,packet]
  · rw [dropMany_other _ _ _ _ (by decide) cursorAway,cursor]
  · rw [dropMany_other _ _ _ _ (by decide) clockAway,clockLog]
  · rw [dropMany_log s log slots dropAway journal,dropMany_journal s log slots distinct dropAway]
  · intro slot member
    have ne : slot ≠ dropSlot := by intro h; subst slot; contradiction
    exact dropMany_release s log slots slot ne member

end RegexRel.OneReader.RelationSearch
