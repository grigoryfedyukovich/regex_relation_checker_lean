module

public import RegexRel.MatchRelD3MirAntimirovDecode

@[expose] public section
namespace RegexRel.MatchRelD3MirAntimirov

/-- Captured worker MIR SHA-256 `a9f9c58ebf62a5b69fdcae14e06c8508ba66e3b02714a50183e757d45431c493`.
Captured facade MIR SHA-256 `72a2cf76b5fd8f934a96548e2545615dfa3423b95918a662ccdd1bcc9c9b392e`. -/
def captured : Image := ⟨
  0,0,1,true,true,true,true,
  .timeout,.limit,.found,.exhausted,
  0,0,0,0,"in_language"⟩

theorem captured_polls_and_charges :
    captured.inclusive = true ∧ captured.timeoutWhen = true ∧
    captured.increment = 1 := ⟨rfl,rfl,rfl⟩

end RegexRel.MatchRelD3MirAntimirov
