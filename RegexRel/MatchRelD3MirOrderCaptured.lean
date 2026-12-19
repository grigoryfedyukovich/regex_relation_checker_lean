module

public import RegexRel.MatchRelD3MirOrderDecode

@[expose] public section
namespace RegexRel.MatchRelD3MirOrder

/-- Captured rank MIR SHA-256 `b6ebe98ce8b25c76cc59b51f984a5a9ff26897939cafb6e5bb697bed6ce950f5`,
recursive order MIR SHA-256 `13aa2810e1858e5027f2183d7a8a3cf0db390101a5b9ba65ae850d7a9c86f4c1`, and flatten MIR SHA-256 `dea22f7cceaa948db6d5eefb82d48423328e2905853d692821ffacece7a8dd18`. -/
def capturedOrder : Image := ⟨0,1,2,3,4,5⟩

theorem captured_ranks :
    [capturedOrder.nullRank,capturedOrder.epsRank,capturedOrder.atomRank,capturedOrder.concatRank,
      capturedOrder.altRank,capturedOrder.starRank] = [0,1,2,3,4,5] := rfl

end RegexRel.MatchRelD3MirOrder
