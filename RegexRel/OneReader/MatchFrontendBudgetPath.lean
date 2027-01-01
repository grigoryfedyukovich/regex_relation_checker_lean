import RegexRel.OneReader.MatchFrontendBuilt
import RegexRel.OneReader.MatchBudgetEdges

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

/-- The checked path is unchanged if every actually executed block has
the same transition in either world. The final PC is not executed. -/
theorem follow_congr {w v : World} {code : List Code} (pcs : List Nat) (s : Store)
    (same : ∀ p ∈ pcs, ∀ c, code[p]? = some c → ∀ t, advance w c t = advance v c t) :
    follow w code pcs s = follow v code pcs s := by
  induction pcs generalizing s with
  | nil => rw [follow,follow]
  | cons p ps ih =>
    cases ps with
    | nil => rw [follow_last,follow_last]
    | cons q rest =>
      rw [follow,follow]
      cases hc : code[p]? with
      | none => rfl
      | some c =>
        have step := same p (by simp) c hc s
        cases ha : advance w c s with
        | none => simp [hc,ha,← step]
        | some result =>
          obtain ⟨next,t⟩ := result
          by_cases h : next = q
          · simp [hc,ha,← step,guard,h]
            exact ih t (fun r hr => same r (by simp [hr]))
          · simp [hc,ha,← step,guard,h]

/-- Installing the later remaining_budget service changes none of the
actual earlier frontend blocks. Thus the same caller prefix is checked
with the real budget service already installed, not spliced by injection. -/
theorem budget_independent_prefix (w : World) (img : Array String) (cfg : NativeConfig)
    (form : ConfigForm) (s : Store) :
    follow (installBudget w img cfg form) MatchRoute.coreCode [0,1,2,5,12,13,15,17,18] s =
      follow w MatchRoute.coreCode [0,1,2,5,12,13,15,17,18] s := by
  apply follow_congr
  intro p member c found t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [MatchRoute.coreCode] at found <;> subst c <;> rfl

def afterBudget (s : Store) (cfg : NativeConfig) (form : ConfigForm) (ms : Nat) : Store :=
  let answer := (SourceMatch.Guarded.remaining cfg ms).map (fun w => form.packet w)
  budgetBranchStore (budgetAfter (buildElapsedAfter s (.nat ms)) answer) answer

/-- Actual post-builder caller steps, stopping at the actual funded or
late-build-timeout branch. No caller-supplied remaining Config is used. -/
theorem budgetSuffix {w : World} {img : Array String} {cfg : NativeConfig} {s : Store}
    (form : ConfigForm) (ms : Nat) (confRef : s 3 = .ref 70 [])
    (conf : s 70 = form.packet cfg)
    (clock : w.call "Instant::elapsed" [.ref 36 []] (buildElapsedFrame s) =
      some (.nat ms,buildElapsedFrame s))
    (budgetGate : RemainingBudget.admitted img = true) (width : ms < 2^128)
    (someTag : w.tagNumber "Some" = 1) (noneTag : w.tagNumber "None" = 0) :
    follow (installBudget w img cfg form) MatchRoute.coreCode [18,19,21,
      if (SourceMatch.Guarded.remaining cfg ms).isSome then 22 else 23] s =
      some (afterBudget s cfg form ms) := by
  let t := buildElapsedAfter s (.nat ms)
  let answer := (SourceMatch.Guarded.remaining cfg ms).map (fun w => form.packet w)
  let u := budgetAfter t answer
  have h18 := buildElapsed_edge (img:=img) (cfg:=cfg) form (.nat ms) clock
  have r : t 3 = .ref 70 [] := by simp [t,buildElapsedAfter,buildElapsedFrame,confRef]
  have c : t 70 = form.packet cfg := by simp [t,buildElapsedAfter,buildElapsedFrame,conf]
  have elapsed : t 39 = .nat ms := by simp [t,buildElapsedAfter]
  have h19 := budget_edge (w:=w) (img:=img) form ms r c elapsed budgetGate width
  have ret : u 49 = MatchRoute.packRemaining answer := by simp [u,budgetAfter]
  have h21 := budget_branch (w:=w) (img:=img) (cfg:=cfg) form answer ret someTag noneTag
  have tag : answer.isSome = (SourceMatch.Guarded.remaining cfg ms).isSome := by
    simp [answer]
  rw [follow_step (by rfl) h18,follow_step (by rfl) h19]
  rw [← tag]
  exact (follow_step (by rfl) h21 []).trans (follow_last _ _ _ _)

end RegexRel.OneReader.MatchSizeBuilderCalls
