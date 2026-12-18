module

public import RegexRel.SliceTransition

@[expose] public section
namespace RegexRel.SliceBoundary

open SliceGrammar RustNfaArena RustNfaSubset

def startGrammar : Codec Bool :=
  frame "    pub fn start_subset(&self) -> Vec<usize> {\n        self.epsilon_closure([self."
    (branch 's' 'a' "tart" "ccept") "])\n    }\n"

def acceptGrammar : Codec (Bool × Bool) :=
  pair (frame "    pub fn is_accepting(&self, subset: &[usize]) -> bool {\n        debug_assert!(\n            subset.windows(2).all(|window| window[0] "
    (branch '<' '>' "" "") " window[1]),\n            \"NFA subsets must be sorted and duplicate-free\"\n        );\n        subset.binary_search(&self.accept).is_")
    (frame "" (branch 'o' 'e' "k" "rr") "()\n    }\n")

def startText := printCode startGrammar true
def acceptText := printCode acceptGrammar (true,true)

def start (useStart : Bool) (p : SliceClosure.Program) (g : Nfa) (slots : Nat) :=
  SliceClosure.execute p g slots [if useStart then g.start else g.accept]

def windows (lt : Bool) : List Nat → Bool
  | [] | [_] => true
  | i :: j :: rest => (if lt then decide (i < j) else decide (i > j)) && windows lt (j :: rest)

theorem windows_iff (xs : List Nat) : windows true xs = true ↔ xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp [windows]
  | cons i xs ih =>
    cases xs with
    | nil => simp [windows]
    | cons j rest =>
      rw [windows, Bool.and_eq_true, ih]
      conv_rhs => rw [List.pairwise_cons]
      simp only [↓reduceIte, decide_eq_true_eq]
      constructor
      · rintro ⟨lt,ordered⟩
        refine ⟨?_,ordered⟩
        intro k mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact lt
        · exact Nat.lt_trans lt ((List.pairwise_cons.mp ordered).1 k tail)
      · exact fun h => ⟨h.1 j (by simp), h.2⟩

def accept (p : Bool × Bool) (debug : Bool) (g : Nfa) (ids : List Nat) : Option Bool :=
  if debug && !(windows p.1 ids) then none
  else (checkedSearch ids g.accept).map fun answer =>
    match answer with
    | .ok _ => p.2
    | .error _ => !p.2

theorem start_eq (g : Nfa) (slots : Nat) :
    start true SliceClosure.original g slots = MatchClosureStep.close g slots [g.start] :=
  SliceClosure.refines g slots [g.start]

theorem accept_eq {g : Nfa} {ids : List Nat}
    (ok : Canonical g.states.length ids) (debug : Bool) :
    accept (true,true) debug g ids = accepting g ids := by
  have h := (windows_iff ids).mpr ok.1
  unfold accept
  simp only [h, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem membership {g : Nfa} {ids : List Nat}
    (ok : Canonical g.states.length ids) (debug : Bool) :
    (decode acceptGrammar acceptText).bind (fun p => accept p debug g ids) =
      some (decide (g.accept ∈ ids)) := by
  rw [acceptText, roundtrip, Option.bind_some, accept_eq ok, isAccepting_correct g ids ok]

theorem rejects_unsorted (g : Nfa) (ids : List Nat) (bad : ¬ ids.Pairwise (· < ·)) :
    accept (true,true) true g ids = none := by
  have no : windows true ids = false := Bool.eq_false_iff.mpr (mt (windows_iff ids).mp bad)
  simp [accept, no]

end RegexRel.SliceBoundary
