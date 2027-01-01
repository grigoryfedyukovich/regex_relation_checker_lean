import RegexRel.OneReader.ReportAssumptionsAdapter

namespace RegexRel.OneReader.ReportAssumptionsAdapter
open MatchJSON (Settings)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def CallSafe (local_ : Nat) (name : String) (args : List Val) : Prop :=
  name ≠ "Timings::refresh_total" ∨
    ∃ root path, args = [.ref root path] ∧ root ≠ local_ ∧ root ≠ 45

def SafeWorld (w : World) (local_ : Nat) : Prop :=
  ∀ name args s v t, CallSafe local_ name args → w.call name args s = some (v,t) →
    t local_ = s local_ ∧ t 45 = s 45

theorem base_safe (img r enc local_) : SafeWorld (BaseReport.world img r enc) local_ := by
  intro name args s v t safe ran
  unfold BaseReport.world at ran
  dsimp only at ran
  split at ran
  · rename_i a
    cases h : receiver s a with
    | none => simp [h] at ran
    | some x =>
      rcases x with ⟨metadata,value⟩
      cases metadata <;> cases value <;> simp [h] at ran
      all_goals obtain ⟨_,rfl⟩ := ran; exact ⟨rfl,rfl⟩
  · obtain ⟨x,h,eq⟩ := Option.map_eq_some_iff.mp ran
    have ht := (Prod.mk.inj eq).2
    subst t; exact ⟨rfl,rfl⟩
  · rename_i root path
    change ((sub (s root) path).bind fun timing =>
      (BaseReport.refreshValue img timing).bind fun refreshed =>
      (put refreshed (s root) path).bind fun updated => some (Val.node "()" [],s.set root updated)) = some (v,t) at ran
    simp only [Option.bind_eq_some_iff] at ran
    obtain ⟨timing,_,new,_,value,_,eq⟩ := ran
    have ht := (Prod.mk.inj (Option.some.inj eq)).2
    subst t
    have safeRoot : root ≠ local_ ∧ root ≠ 45 := by
      simp [CallSafe] at safe
      exact safe
    simp [Store.set,Ne.symm safeRoot.1,Ne.symm safeRoot.2]
  · cases ran; exact ⟨rfl,rfl⟩
  · cases ran; exact ⟨rfl,rfl⟩
  · cases ran; exact ⟨rfl,rfl⟩
  · cases ran; exact ⟨rfl,rfl⟩
  · cases ran; exact ⟨rfl,rfl⟩
  · rename_i cfg
    change (BaseReport.resolveConfig s cfg).bind (fun _ => some (enc r.assumptions,s)) = some (v,t) at ran
    simp only [Option.bind_eq_some_iff] at ran
    obtain ⟨cfg,_,eq⟩ := ran
    cases eq; exact ⟨rfl,rfl⟩
  · rename_i cfg
    change ((BaseReport.resolveConfig s cfg).bind fun config =>
      (ReportHelpers.semanticsBody.invoke img (ReportHelpers.semanticsWorld r)
        (ReportHelpers.semanticsInput BaseReport.scratch config)).bind (fun v => some (v,s))) = some (v,t) at ran
    simp only [Option.bind_eq_some_iff] at ran
    obtain ⟨cfg,_,sem,_,eq⟩ := ran
    cases eq; exact ⟨rfl,rfl⟩
  · cases ran; exact ⟨rfl,rfl⟩
  · contradiction

theorem unsupported_safe (img r enc local_) : SafeWorld (UnsupportedReport.world img r enc) local_ := by
  intro name args s v t safe ran
  by_cases h : name = "<std::string::String as Clone>::clone"
  · simp only [UnsupportedReport.world,h,ite_true] at ran
    split at ran
    · rename_i root path
      cases h : sub (s root) path with
      | none => simp [h] at ran
      | some value =>
        cases value <;> simp [h] at ran
        obtain ⟨_,rfl⟩ := ran; exact ⟨rfl,rfl⟩
    · contradiction
  · exact base_safe img r enc local_ name args s v t safe (by simpa [UnsupportedReport.world,h] using ran)

end RegexRel.OneReader.ReportAssumptionsAdapter
