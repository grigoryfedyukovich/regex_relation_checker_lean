module

public import RegexRel.RustNfaMatch

@[expose] public section
namespace RegexRel.MatchRelE1

open RustNfaMatch

/-- The key at index zero is the starting state. Truncating after `n`
scalars retains that key and up to `n` successors. -/
theorem route_take {g slots start w keys} (path : Route g slots start w keys) (n : Nat) :
    Route g slots start (w.take n) (keys.take (n + 1)) := by
  induction path generalizing n with
  | done current => simpa using (Route.done (graph := g) (slots := slots) current)
  | next moved rest ih =>
    cases n with
    | zero => exact .done _
    | succ n => exact .next moved (ih n)

end RegexRel.MatchRelE1
