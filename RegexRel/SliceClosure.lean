module

public import RegexRel.SliceMark
public import RegexRel.MatchClosureStep

@[expose] public section
namespace RegexRel.SliceClosure

open SliceGrammar RustNfaArena MatchTransitionScan RustNfaSubset

abbrev Program := Bool × SliceMark.Program × SliceMark.Program × Bool

def grammar : Codec Program :=
  pair (frame "    pub(crate) fn epsilon_closure<I>(&self, initial: I) -> Vec<usize>\n    where\n        I: IntoIterator<Item = usize>,\n    {\n        let mut visited = vec!["
    boolean "; self.states.len()];\n        let mut stack = Vec::new();\n        for state in initial {\n            if ")
    (pair (frame "" (SliceMark.grammar "visited[state]" "stack" "state" "            ")
        "\n        }\n        while let Some(state) = stack.pop() {\n            for target in &self.states[state].epsilon {\n                if ")
      (pair (frame "" (SliceMark.grammar "visited[*target]" "stack" "*target" "                ")
        "\n            }\n        }\n        visited\n            .into_iter()\n            .enumerate()\n            .filter_map(|(state, included)| ")
        (frame "" (branch 'i' '(' "ncluded" "!included)") ".then_some(state))\n            .collect()\n    }\n")))

def original : Program := (false,SliceMark.original,SliceMark.original,true)
def source := printCode grammar original

def scan (p : SliceMark.Program) (slots : Nat) : List Nat → Scan → Option Scan
  | [], s => some s
  | i :: rest, s => (SliceMark.execute p slots i s).bind (scan p slots rest)

def drain (p : SliceMark.Program) (g : Nfa) (slots : Nat) : Nat → Scan → Option Scan
  | 0, s => if s.hits.isEmpty then some s else none
  | fuel+1, s =>
    match s.hits.getLast? with
    | none => some s
    | some i => do
      let r ← g.states.toArray[i]?
      let next ← scan p slots r.epsilon ⟨s.seen, s.hits.dropLast⟩
      drain p g slots fuel next

def collect (keep : Bool) (marks : List Bool) (k : Nat) : List Nat :=
  (marks.zipIdx k).filterMap (fun (b,i) => if b == keep then some i else none)

def execute (p : Program) (g : Nfa) (slots : Nat) (seeds : List Nat) : Option (List Nat) := do
  let s ← scan p.2.1 slots seeds ⟨List.replicate g.states.length p.1, []⟩
  let t ← drain p.2.2.1 g slots g.states.length s
  return collect p.2.2.2 t.seen 0

theorem scan_eq (slots : Nat) (ids : List Nat) :
    scan SliceMark.original slots ids = MatchClosureStep.seedScan slots ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih => funext s; rw [scan, MatchClosureStep.seedScan, SliceMark.refines, ih]

theorem drain_eq (g : Nfa) (slots fuel : Nat) :
    drain SliceMark.original g slots fuel = MatchClosureStep.popLoop g slots fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext s
    rw [drain, MatchClosureStep.popLoop]
    simp only [List.getElem?_toArray, scan_eq, ih]
    cases s.hits.getLast? <;> rfl

theorem collect_eq (xs : List Bool) (k : Nat) :
    collect true xs k = enumerateFrom k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons b xs ih =>
    unfold collect at *
    cases b <;> simp [List.zipIdx_cons, enumerateFrom] <;> simpa using ih (k+1)

theorem refines (g : Nfa) (slots : Nat) (seeds : List Nat) :
    execute original g slots seeds = MatchClosureStep.close g slots seeds := by
  simp only [execute, original, scan_eq, drain_eq, collect_eq, MatchClosureStep.close,
    enumerateMarks]

theorem pinned (g : Nfa) (slots : Nat) (seeds : List Nat) :
    (decode grammar source).bind (fun p => execute p g slots seeds) =
      closureSubset g slots seeds := by
  rw [source, roundtrip, Option.bind_some, refines, MatchClosureStep.close_eq]

end RegexRel.SliceClosure
