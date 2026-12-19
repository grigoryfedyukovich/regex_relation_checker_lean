module

public import RegexRel.MatchRelA1Image

@[expose] public section
namespace RegexRel.MatchRelA1Operands

open MatchRelA1Image

theorem decode_at {c : Closure} {raw : List RawBlock} {blocks : List Block}
    (ok : raw.mapM (decodeBlock c) = some blocks) (k : Nat) :
    raw[k]?.bind (decodeBlock c) = blocks[k]? := by
  induction raw generalizing blocks k with
  | nil =>
    have hb : blocks = [] := Option.some.inj ok.symm
    subst blocks
    simp
  | cons a raw ih =>
    cases ha : decodeBlock c a with
    | none => simp [ha] at ok
    | some b =>
      cases ht : raw.mapM (decodeBlock c) with
      | none => simp [ha, ht] at ok
      | some tail =>
        have hb : blocks = b :: tail := by simpa [ha, ht] using ok.symm
        subst blocks
        cases k with
        | zero => exact ha
        | succ k => exact ih ht k

theorem consumes_image {r : RawImage} {p : Image} (h : decode r = some p) :
    ∃ rawClosure c, r.closures = [rawClosure] ∧ decodeClosure rawClosure = some c ∧
      (r.blocks.mapM (decodeBlock c) = some p.blocks) ∧
      ∀ k : Nat, r.blocks[k]?.bind (decodeBlock c) = p.blocks[k]? := by
  obtain ⟨rawClosure, c, _, hc, ok, blocks, _, _, rfl⟩ := decoded_body h
  exact ⟨rawClosure, c, hc, ok, blocks, decode_at blocks⟩

theorem scalar_endpoint_index_distinct (c : Closure) (k : Nat) :
    decodeBlock c (.cast (Local.code .value) k) = none ∧
    decodeBlock c (.cast (Local.code .insertion) k) = none ∧
    decodeBlock c (.subtract (Local.code .scalar) 1 k k) = none ∧
    decodeBlock c (.subtract (Local.code .value) 1 k k) = none ∧
    decodeBlock c (.endpoint (Local.code .interval) (Local.code .scalar) .finish .ge) = none ∧
    decodeBlock c (.endpoint (Local.code .interval) (Local.code .predecessor) .finish .ge) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recover_operands (c : Closure) (r s v f k : Nat) :
    (decodeBlock c (.project r k) = some (.project .receiver k) ↔
      r = Local.code .receiver) ∧
    (decodeBlock c (.partition s f k) = some (.partition .slice c k) ↔
      s = Local.code .slice ∧ f = 0) ∧
    (decodeBlock c (.cast v k) = some (.cast .scalar k) ↔
      v = Local.code .scalar) := by
  constructor
  · by_cases h : r = Local.code .receiver <;> simp [decodeBlock, h]
  constructor
  · by_cases h : s = Local.code .slice ∧ f = 0 <;> simp [decodeBlock, h]
  · by_cases h : v = Local.code .scalar <;> simp [decodeBlock, h]

theorem decode_guard (c : Closure) (op : Comparison) (z y n : Nat) :
    decodeBlock c (.guard (Local.code .insertion) op z y n) =
      some (.guard .insertion op z y n) := rfl

theorem offset_is_data (c : Closure) (offset k bad : Nat) :
    decodeBlock c (.subtract (Local.code .insertion) offset k bad) =
      some (.subtract .insertion offset k bad) := rfl

theorem offset_change (c : Closure) {offset changed : Nat} (h : offset ≠ changed)
    (k bad : Nat) :
    decodeBlock c (.subtract (Local.code .insertion) offset k bad) ≠
      decodeBlock c (.subtract (Local.code .insertion) changed k bad) := by
  simp [offset_is_data, h]

end RegexRel.MatchRelA1Operands
