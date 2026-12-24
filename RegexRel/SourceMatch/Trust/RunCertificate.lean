module
public import RegexRel.SourceMatch.Trust.LiveForward
public import RegexRel.SourceMatch.Trust.ReachCatalog

/-! Load the ordinary SiteMatch and guard programs once. The two additional
clone bodies needed for call closure are checked in the very same bytes. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Match42

structure Certificate (files : PublicPin.Files) where
  live : Live.Certificate files
  additional : PublicPin.checkImage files.nfa.mir Reach.supplements = true

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let live ← Live.certify files
  if ok : PublicPin.checkImage files.nfa.mir Reach.supplements = true then
    some ⟨live,ok⟩
  else none

end RegexRel.SourceMatch.Trust.Match42
