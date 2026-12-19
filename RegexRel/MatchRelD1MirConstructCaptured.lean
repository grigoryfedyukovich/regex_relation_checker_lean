module

public import RegexRel.MatchRelD1MirConstructDecode

@[expose] public section
namespace RegexRel.MatchRelD1MirConstruct

/-- kind MIR SHA-256 `38957e823097dcb1e59ca0d2057248b11d290b578a03fea9f7a64c0e825fd430`.
wrap MIR SHA-256 `e33506518aa5d5371eb409079b4015d6d359013caba899c5aae03acda5b07cd3`.
null MIR SHA-256 `a8ac6175a34a6dcdff79338f9d5e7a9aed1cee217fd9412d7590a27f911ed33f`.
eps MIR SHA-256 `760ccf6df83a174fc8a2ff9357698f75151a620164362f02e04e4b9f2d57899f`.
concat MIR SHA-256 `4a2c936f612033ea13f676bab18052d8beefb797d5b2d3d6b256eade01c7293e`.
alt MIR SHA-256 `cbc554bf431f4bb82f2a3544ec8a3a7be94da09a9e1ed2c5398a079f02df9971`.
then MIR SHA-256 `4a0a997cdb0db219b0db19afb9cc942f7bf3995c528b83277e3b254e1e5dcf15`. -/
def capturedConstruct : Image := ⟨0,1,.null,.eps,0,.null,false⟩

theorem captured_concat_controls :
    capturedConstruct.absorbTag = 0 ∧ capturedConstruct.skipConcatTag = 1 ∧
      capturedConstruct.swapThen = false := ⟨rfl,rfl,rfl⟩

end RegexRel.MatchRelD1MirConstruct
