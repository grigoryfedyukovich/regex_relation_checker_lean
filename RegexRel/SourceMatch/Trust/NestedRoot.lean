module

public import RegexRel.SourceMatch.Trust.NestedFrames
public import RegexRel.SourceMatch.Trust.LeafRootDiagnostics

/-! Reconstructed from the receipt consumers in LedgerGrammar and NestedOwnership.
Both projections come from the same invocation of RecursiveFrames.attach. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedFrames

open RustParserRecursive (Parsed)
variable {mir : String}

structure Receipt where
  frame : RecursiveFrames.Receipt
  events : List RecursiveCleanup.Event

def Receipt.visible (r : Receipt) : RecursiveCleanup.ParsedRun :=
  ⟨r.frame.outer,r.events⟩

def complete (hint : HintOwnership.Certificate mir) (log : Trace)
    (out : Option (ParserCleanup.Result Parsed)) : Option Receipt := do
  let root ← out
  let frame ← RecursiveFrames.attach hint log.returns root
  return ⟨frame,log.events⟩

end RegexRel.SourceMatch.Trust.NestedFrames
