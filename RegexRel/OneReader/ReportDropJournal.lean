import RegexRel.OneReader.MirRun

/-! Execute the same MIR interpreter with a journal of successful drop
terminators. Each entry is the actual two arguments sent to the destructor
contract: resolved reference and pre-drop value. This journal is local to
one invocation; it does not falsely claim to describe all allocations or
transitive callee drops. -/
namespace RegexRel.OneReader.ReportDropJournal

abbrev Journal := List (List Val)

def nextLogged (w : World) (s : Store) : End → Option ((Nat × Store) × Journal)
  | .drop d n => do
    let args ← dropArgs s d
    let result ← (w.call "@drop" args s).bind (finishDrop s d n)
    return (result,[args])
  | other => (other.next w s).map (·,[])

theorem next_value (w : World) (s : Store) (e : End) :
    (nextLogged w s e).map Prod.fst = e.next w s := by
  cases e <;> try simp [nextLogged,Option.map_map,Function.comp_def]
  rfl

def runLogged (w : World) (g : List Code) : Nat → Nat → Store → Option (Store × Journal)
  | 0, _, _ => none
  | fuel + 1, pc, s => do
    let c ← g[pc]?
    let s ← assignAll w s c.body
    if c.last = .ret then some (s,[]) else
    let ((pc,s),events) ← nextLogged w s c.last
    let (final,rest) ← runLogged w g fuel pc s
    return (final,events ++ rest)

/-- The journal does not change either refusal or the interpreter's final
store. Events only come from completed drops on a returning execution. -/
theorem run_value (w : World) (g : List Code) (fuel pc : Nat) (s : Store) :
    (runLogged w g fuel pc s).map Prod.fst = run w g fuel pc s := by
  induction fuel generalizing pc s with
  | zero => rfl
  | succ fuel ih =>
    cases hc : g[pc]? with
    | none => simp [runLogged,run,hc]
    | some c =>
      cases hs : assignAll w s c.body with
      | none => simp [runLogged,run,hc,hs]
      | some mid =>
        simp only [runLogged,run,hc,bind,Option.bind_some,hs]
        by_cases ret : c.last = .ret
        · simp [ret]
        · simp only [ret,if_false]
          have agreed := next_value w mid c.last
          cases hn : nextLogged w mid c.last with
          | none =>
            have refused : c.last.next w mid = none := by simpa [hn] using agreed.symm
            simp [refused]
          | some pair =>
            rcases pair with ⟨⟨next,t⟩,events⟩
            rw [hn] at agreed
            simp only [Option.map_some] at agreed
            rw [← agreed]
            simp only [hn,Option.bind_some]
            have tail := ih next t
            rw [← tail]
            cases runLogged w g fuel next t <;> rfl

def asValue (journal : Journal) : Val :=
  .node "Drops" (journal.map fun args => .node "Drop" args)

end RegexRel.OneReader.ReportDropJournal
