import RegexRel.OneReader.RelationTerminalServices
import RegexRel.OneReader.RelationFrontendPath

/-! A reusable exact proof of the original owner-drop tail. No destructor
is suppressed. The final journal contains the old log followed by the
pre-drop owner values in the actual MIR order. -/
namespace RegexRel.OneReader.RelationSearch
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def dropMany (s : Store) (log : List Val) : List Nat → Store × List Val
  | [] => (s,log)
  | slot::rest => dropMany (terminalDropStore s slot log) (log++[directDrop s slot]) rest

theorem dropMany_other (s : Store) (log : List Val) (slots : List Nat) (k : Nat)
    (different : k ≠ dropSlot) (notIn : k ∉ slots) : (dropMany s log slots).1 k = s k := by
  induction slots generalizing s log with
  | nil => rfl
  | cons slot slots ih =>
    have ne : k ≠ slot := by simp at notIn; exact notIn.1
    have rest : k ∉ slots := by simp at notIn; exact notIn.2
    rw [dropMany,ih _ _ rest,terminalDrop_other different ne]

theorem dropMany_log (s : Store) (log : List Val) (slots : List Nat) (live : dropSlot ∉ slots)
    (journal : s dropSlot = .node "Drops" log) :
    (dropMany s log slots).1 dropSlot = .node "Drops" (dropMany s log slots).2 := by
  induction slots generalizing s log with
  | nil => exact journal
  | cons slot slots ih =>
    have ne : dropSlot ≠ slot := by simp at live; exact live.1
    have rest : dropSlot ∉ slots := by simp at live; exact live.2
    exact ih _ _ rest (terminalDrop_log ne log)

theorem dropMany_release (s : Store) (log : List Val) (slots : List Nat) (k : Nat)
    (different : k ≠ dropSlot) (member : k ∈ slots) : (dropMany s log slots).1 k = .released := by
  induction slots generalizing s log with
  | nil => simp at member
  | cons slot slots ih =>
    by_cases later : k ∈ slots
    · exact ih _ _ later
    · have eq : k = slot := by simpa [later] using member
      rw [dropMany,dropMany_other _ _ _ _ different later]
      simp [terminalDropStore,Store.set,eq]

private theorem directDrop_map (s : Store) (log : List Val) (slot : Nat) (slots : List Nat)
    (outside : slot ∉ slots) (live : dropSlot ∉ slots) :
    slots.map (directDrop (terminalDropStore s slot log)) = slots.map (directDrop s) := by
  induction slots with
  | nil => rfl
  | cons k rest ih =>
    have ne : k ≠ slot := by intro eq; subst k; exact outside (by simp)
    have other : k ≠ dropSlot := by intro eq; subst k; exact live (by simp)
    have outsideRest : slot ∉ rest := by simp at outside; exact outside.2
    have liveRest : dropSlot ∉ rest := by simp at live; exact live.2
    rw [List.map_cons,List.map_cons,ih outsideRest liveRest]
    simp [directDrop,terminalDrop_other other ne]

theorem dropMany_journal (s : Store) (log : List Val) (slots : List Nat) (distinct : slots.Nodup)
    (live : dropSlot ∉ slots) : (dropMany s log slots).2 = log++slots.map (directDrop s) := by
  induction slots generalizing s log with
  | nil => simp [dropMany]
  | cons slot slots ih =>
    obtain ⟨outside,rest⟩ := List.nodup_cons.mp distinct
    have liveRest : dropSlot ∉ slots := by simp at live; exact live.2
    rw [dropMany,ih _ _ rest liveRest,directDrop_map s log slot slots outside liveRest]
    simp [List.append_assoc]

/-- The proof identifies each reached native Drop terminator and the actual
return block; no path is an input to the interpreter. -/
inductive DropRoute (code : List Code) : Nat → List Nat → Prop where
  | done (pc : Nat) (found : code[pc]? = some ⟨[],.ret⟩) : DropRoute code pc []
  | step (pc next slot : Nat) (rest : List Nat) (found : code[pc]? = some ⟨[],.drop ⟨slot,[]⟩ next⟩)
      (live : dropSlot ≠ slot) (tail : DropRoute code next rest) : DropRoute code pc (slot::rest)

theorem dropRoute_returns {img q svc code pc slots} (route : DropRoute code pc slots) (s : Store) (log : List Val)
    (journal : s dropSlot = .node "Drops" log) :
    Returns (proofWorld img q svc) code pc s (fun t => t = (dropMany s log slots).1) := by
  induction route generalizing s log with
  | done pc found => exact Returns.done found rfl rfl rfl
  | step pc next slot rest found live tail ih =>
    apply Returns.back found (by intro h; cases h) (terminalDrop_exact journal)
    exact ih _ _ (terminalDrop_log live log)

end RegexRel.OneReader.RelationSearch
