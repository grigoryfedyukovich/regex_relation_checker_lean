module

public import RegexRel.MatchRelD3MirRawConstructDecode

@[expose] public section
namespace RegexRel.MatchRelD3MirRawConstruct

/-- empty MIR SHA-256 `ce12f465e528eb28448262a0fc920f4143e0a87ed8176979d6f950cf1abebc62`.
singleton MIR SHA-256 `bf821eadfae391f2eb52cdc5c8c6fdbceb57b182d1c3f2b28250e3654c287263`.
union MIR SHA-256 `a4964713eb5fe7c273b9401d152f57abb038d21360c0584b4b9c208dfadc4885`.
union_many MIR SHA-256 `86f92c035547f6f9ed764f8e758e122444fcc1a620eae1f36d5830183a165e6b`.
then_all MIR SHA-256 `0ee9783a7362814bc243c32918bb0a008f81e6c95cd6a16b2228b71688789487`. -/
def capturedRaw : Image := ⟨0,0,0,0,0,1,0⟩

theorem captured_raw_operands :
    [capturedRaw.singletonNull,capturedRaw.leftEmpty,capturedRaw.rightEmpty,capturedRaw.groupEmpty,
      capturedRaw.absorbTail,capturedRaw.identityTail,capturedRaw.thenEmpty] = [0,0,0,0,0,1,0] := rfl

end RegexRel.MatchRelD3MirRawConstruct
