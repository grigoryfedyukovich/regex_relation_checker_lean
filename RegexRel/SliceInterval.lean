module

public import RegexRel.SliceGrammar

@[expose] public section
namespace RegexRel.SliceInterval

open SliceGrammar RustIntervals RustAstAdapter

abbrev Program := Bool × Bool × Bool × Bool

def grammar : Codec Program :=
  pair (frame "    pub fn contains(&self, ch: char) -> bool {\n        let value = ch as u32;\n        let insertion = self\n            .intervals\n            .partition_point(|interval| interval.start <"
    (branch '=' ' ' " " "") "value);\n        insertion >")
    (pair (frame "" (branch ' ' '=' "" " ") "0 && self.intervals[insertion - ")
      (pair (branch '1' '0' "" "")
        (frame "].end >" (branch '=' ' ' " " "") "value\n    }\n")))

def original : Program := (true,true,true,true)
def source := printCode grammar original

/-- The four fields select the lower comparison, zero guard, predecessor
offset and upper comparison. A failed index read is observable. -/
def execute (p : Program) (xs : List Interval) (v : Nat) : Option Bool := do
  let k := if p.1 then MatchPartitionCut.insertion xs v
    else (xs.takeWhile (fun i => decide (i.lo < v))).length
  if (if p.2.1 then decide (k > 0) else decide (k ≥ 0)) then
    let i ← xs[k - (if p.2.2.1 then 1 else 0)]?
    return if p.2.2.2 then decide (i.hi ≥ v) else decide (i.hi > v)
  else return false

def run (text : String) (xs : List Interval) (v : Nat) :=
  (decode grammar text).bind (fun p => execute p xs v)

theorem execute_eq (xs : List Interval) (v : Nat) :
    execute original xs v = MatchGuardedLookup.eval MatchGuardedLookup.captured xs v := by
  simp [execute, original, MatchGuardedLookup.eval, MatchGuardedLookup.captured]

theorem pinned (xs : List Interval) (v : Nat) :
    run source xs v = MatchGuardedLookup.eval MatchGuardedLookup.captured xs v := by
  rw [run, source, roundtrip, Option.bind_some, execute_eq]

theorem correct (xs : CheckedSet) (v : Nat) :
    run source xs.val v = some true ↔ ∃ i ∈ xs.val, i.lo ≤ v ∧ v ≤ i.hi := by
  rw [pinned, MatchGuardedLookup.eval_checked, Option.some.injEq]
  exact containsRaw_iff _ _ xs.property.1 xs.property.2

/-- The endpoint test distinguishes three independent mutations. The empty
vector distinguishes a non-strict zero guard. -/
theorem controls :
    run source [⟨97,97⟩] 97 = some true ∧
    run (printCode grammar (false,true,true,true)) [⟨97,97⟩] 97 = some false ∧
    run (printCode grammar (true,false,true,true)) [] 97 = none ∧
    run (printCode grammar (true,true,false,true)) [⟨97,97⟩] 97 = none ∧
    run (printCode grammar (true,true,true,false)) [⟨97,97⟩] 97 = some false := by
  simp only [run, source, roundtrip, Option.bind_some]
  decide +kernel

end RegexRel.SliceInterval
