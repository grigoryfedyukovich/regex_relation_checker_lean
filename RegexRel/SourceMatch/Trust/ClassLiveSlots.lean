module

public import RegexRel.SourceMatch.Trust.ClassFramesRows
public import RegexRel.SourceMatch.Trust.NestedParserStorage

/-! A maximal signed byte budget admits every typed class union, even
while the old accumulator, the operand and both endpoints overlap. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLiveSlots

open ClassUnionStorage (Buffer ready)
open ClassUnionBudget (makeFrame)
open RegexSourceLanguage (ClassItem)
open NestedParserStorage (ceiling)

theorem operand_bound (tok : ClassItem) (n : Nat) :
    ClassUnionBudget.operandCapacity tok n ≤ max 4 (2*n) := by
  cases tok with
  | range => simp only [ClassUnionBudget.operandCapacity]; omega
  | unit t =>
    cases t with
    | raw => simp only [ClassUnionBudget.operandCapacity]; omega
    | escaped c =>
      unfold ClassUnionBudget.operandCapacity
      split
      · exact ClassUnionStorage.push_capacity_bound n
      · omega

theorem endpoint_bound (tok : ClassItem) : ClassUnionBudget.endpointSlots tok ≤ 2 := by
  cases tok <;> simp [ClassUnionBudget.endpointSlots]

theorem frame_fits (tok : ClassItem) (before : Buffer) (incoming : List Interval)
    (old : ready before.rows) (fresh : ready incoming) (space : before.capacity ≤ 2^33) :
    (makeFrame tok before incoming).after.capacity ≤ 2^33 ∧
    (makeFrame tok before incoming).liveBytes ≤ ceiling-1 := by
  have slots := (ClassUnionStorage.union_width old fresh).1
  have input := MatchRelA3Charset.normalized_interval_count incoming fresh.1 fresh.2
  have operand := operand_bound tok incoming.length
  have endpoints := endpoint_bound tok
  refine ⟨slots,?_⟩
  change 8*before.capacity + 8*ClassUnionBudget.operandCapacity tok incoming.length +
    8*ClassUnionBudget.endpointSlots tok + 8*(before.rows.length + incoming.length) ≤ ceiling-1
  unfold ceiling
  omega

end RegexRel.SourceMatch.Trust.ClassLiveSlots
