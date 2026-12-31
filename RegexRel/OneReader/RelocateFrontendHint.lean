import RegexRel.OneReader.RelocateFrontendModel

namespace RegexRel.OneReader.Relocate
open ValueMemory FrontendErrors
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def setHint : Val → String → Option (Val × Val)
  | .node t (a::b::c::d::old::xs), msg => some (.node t (a::b::c::d::present msg::xs),old)
  | _,_ => none

theorem hint_result {img : Array String} (gate : hintCheck img = true) (e : Val) (msg : String) :
    withHint img e msg = setHint e msg := by
  unfold withHint
  rw [gate]
  cases e <;> try rfl
  rename_i tag xs
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      cases xs with
      | nil => rfl
      | cons c xs =>
        cases xs with
        | nil => rfl
        | cons d xs => cases xs <;> rfl

theorem hint_some {img : Array String} {e v drop : Val} {msg : String} :
    withHint img e msg = some (v,drop) ↔ hintCheck img = true ∧
      ∃ t a b c d xs, e = .node t (a::b::c::d::drop::xs) ∧
        v = .node t (a::b::c::d::present msg::xs) := by
  cases gate : hintCheck img
  · simp [withHint,gate]
  rw [hint_result gate]
  constructor
  · intro h
    unfold setHint at h
    split at h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl,_,_,_,_,_,_,rfl,rfl⟩
    · contradiction
  · rintro ⟨_,t,a,b,c,d,xs,rfl,rfl⟩
    rfl

end RegexRel.OneReader.Relocate
