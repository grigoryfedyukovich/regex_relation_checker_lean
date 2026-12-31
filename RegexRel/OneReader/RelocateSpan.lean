import RegexRel.OneReader.RelocateFrontend

namespace RegexRel.OneReader.Relocate
open ValueMemory ClassParser
set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

def combineBounds (l r : Val) : Option Val := do
  let .node _ (a::ls) := l | none
  let .node _ (c::rs) := r | none
  let .nat a := a | none
  let .nat c := c | none
  let b::_ := ls | none
  let d::_ := rs | none
  let .nat b := b | none
  let .nat d := d | none
  return span (min a c) (max b d)

theorem span_result {img : Array String} (gate : spanJoinCheck img = true) (l r : Val) :
    runSpanJoin img l r = combineBounds l r := by
  unfold runSpanJoin
  rw [gate]
  cases l <;> try rfl
  rename_i lt ls
  cases ls with
  | nil => rfl
  | cons a ls =>
    cases r <;> try rfl
    rename_i rt rs
    cases rs with
    | nil => rfl
    | cons c rs =>
      cases a <;> try rfl
      cases c <;> try rfl
      cases ls with
      | nil => rfl
      | cons b ls =>
        cases rs with
        | nil => rfl
        | cons d ds =>
          cases b <;> try rfl
          cases d <;> rfl

theorem join_some {img : Array String} {l r v : Val} :
    runSpanJoin img l r = some v ↔ spanJoinCheck img = true ∧
      ∃ lt a b ls rt c d rs, l = .node lt (.nat a :: .nat b :: ls) ∧
        r = .node rt (.nat c :: .nat d :: rs) ∧ v = span (min a c) (max b d) := by
  cases gate : spanJoinCheck img
  · simp [runSpanJoin,gate]
  rw [span_result gate]
  constructor
  · intro h
    unfold combineBounds at h
    repeat split at h
    all_goals try contradiction
    cases h
    exact ⟨rfl,_,_,_,_,_,_,_,_,rfl,rfl,rfl⟩
  · rintro ⟨_,lt,a,b,ls,rt,c,d,rs,rfl,rfl,rfl⟩
    rfl

end RegexRel.OneReader.Relocate
