module

public import RegexRel.MatchRelD3MirDagDecode

@[expose] public section
namespace RegexRel.MatchRelD3MirDag

/-- Captured visit MIR SHA-256 `f6db94340049ee4ca3ebc8aee8a4ec97cb966e0d5d08f7e5f09cfebfcd80fbe0`.
Captured walk MIR SHA-256 `9ee02d4c1b9f601ad5632e2dba84ad40ff7e492e0401e8bbe8ef606f54052900`. -/
def capturedWalk : Image := ⟨1,1,0,1,true,true,true,true⟩

theorem captured_tag_operands :
    [capturedWalk.memoEpsTag,capturedWalk.leafEpsTag,capturedWalk.discardTag,
      capturedWalk.composeEpsTag] = [1,1,0,1] := rfl

end RegexRel.MatchRelD3MirDag
