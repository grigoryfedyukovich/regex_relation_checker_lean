module

public import RegexRel.SliceBoundary
public import RegexRel.MatchSubjectIdentity

@[expose] public section
namespace RegexRel.SliceReplay

open SliceGrammar RustNfaArena RustNfaSubset
open RustPublicParsedMatch (sourceWord)

def grammar : Codec (Bool × Bool) :=
  pair (frame "    pub fn matches(&self, input: &str) -> bool {\n        let mut subset = self.start_subset();\n        for ch in input.chars() {\n            subset = self.step(&subset, ch);\n            if "
    (branch 's' '!' "ubset.is_empty()" "subset.is_empty()") " {\n                return ")
    (frame "" boolean ";\n            }\n        }\n        self.is_accepting(&subset)\n    }\n")

def source := printCode grammar (true,false)

structure Code where
  test : SliceInterval.Program
  close : SliceClosure.Program
  step : SliceTransition.Program
  start : Bool
  accept : Bool × Bool
  replay : Bool × Bool
  deriving DecidableEq

def original : Code :=
  ⟨SliceInterval.original,SliceClosure.original,SliceTransition.original,true,(true,true),(true,false)⟩

def Code.initial (p : Code) := SliceBoundary.start p.start p.close

def Code.move (p : Code) := SliceTransition.execute p.test p.close p.step

def Code.finalTest (p : Code) := SliceBoundary.accept p.accept

def walk (p : Code) (debug : Bool) (g : Nfa) (slots : Nat) :
    List Scalar → List Nat → Option (Bool × Nat)
  | [], ids => (p.finalTest debug g ids).map (fun b => (b,0))
  | c :: cs, ids => do
    let next ← p.move g slots ids c
    if next.isEmpty == p.replay.1 then return (p.replay.2,1)
    else (walk p debug g slots cs next).map (fun res => (res.1,res.2+1))

def run (p : Code) (debug : Bool) (g : Nfa) (slots : Nat) (s : String) :=
  (p.initial g slots).bind (walk p debug g slots (sourceWord s))

theorem initial_eq (g : Nfa) (slots : Nat) :
    original.initial g slots = MatchClosureStep.close g slots [g.start] :=
  SliceBoundary.start_eq g slots

theorem move_eq (g : Nfa) (slots : Nat) (ids : List Nat) (c : Scalar) :
    original.move g slots ids c = MatchClosureStep.move g slots ids c :=
  SliceTransition.refines g slots ids c

theorem final_eq {g : Nfa} {ids : List Nat} (debug : Bool) (ok : Canonical g.states.length ids) :
    original.finalTest debug g ids = accepting g ids := SliceBoundary.accept_eq ok debug

theorem walk_eq {r g slots} (wf : NfaWF r g) (room : g.states.length ≤ slots)
    (debug : Bool) (w : List Scalar) (ids : List Nat) (ok : Canonical g.states.length ids) :
    walk original debug g slots w ids = MatchEarlyExit.walk g slots w ids := by
  induction w generalizing ids with
  | nil => rw [walk, MatchEarlyExit.walk, final_eq debug ok]
  | cons c cs ih =>
    obtain ⟨next,moved,sorted,_⟩ := MatchClosureStep.move_semantics wf slots room ids ok c
    rw [walk, MatchEarlyExit.walk, move_eq, moved]
    simp only [Option.bind_eq_bind, Option.bind_some, ih next sorted]
    cases next.isEmpty <;> rfl

theorem refines {r g slots} (wf : NfaWF r g) (room : g.states.length ≤ slots)
    (debug : Bool) (s : String) :
    run original debug g slots s = MatchEarlyExit.replay g slots (sourceWord s) := by
  obtain ⟨ids,start,ok,_⟩ := RustNfaStep.start_semantic wf slots room
  rw [run, initial_eq, MatchEarlyExit.replay, MatchClosureStep.close_eq]
  unfold RustNfaStep.startSubset at start
  rw [start, Option.bind_some, Option.bind_some, walk_eq wf room debug _ ids ok]

theorem correct {r g slots} (wf : NfaWF r g) (room : g.states.length ≤ slots)
    (debug : Bool) (s : String) :
    ∃ b k, run original debug g slots s = some (b,k) ∧
      (b = true ↔ sourceWord s ∈ (interpret g wf).toMathlib.accepts) ∧
      k ≤ s.length ∧ (k < s.length → b = false) := by
  obtain ⟨b,k,result,meaning,bound,_,_,early⟩ := MatchSubjectIdentity.replay_bytes wf slots room s
  exact ⟨b,k,(refines wf room debug s).trans result,meaning,bound,early⟩

end RegexRel.SliceReplay
