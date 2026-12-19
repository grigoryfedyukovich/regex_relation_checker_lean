module

public import RegexRel.MatchRelA4ClosureDecode

@[expose] public section
namespace RegexRel.MatchRelA4Closure

/-- Main MIR body SHA-256 `cfd0504fcc78a91dba7a3f4863fca3bbd65ed4597af25855b5553851dd77c0ed`.
Filter-map closure MIR body SHA-256 `182c7794596363c12013c7bde1b4f4608f803e2ba693a90158f5f53eda13f204`. -/
def capturedClosure : Program := ⟨false, true, true, true, true, true⟩

theorem captured_operand_values :
    [capturedClosure.initialBit,capturedClosure.seedSkipWhen,capturedClosure.seedWrite,
      capturedClosure.targetSkipWhen,capturedClosure.targetWrite,capturedClosure.keepWhen] =
        [false, true, true, true, true, true] := rfl

end RegexRel.MatchRelA4Closure
