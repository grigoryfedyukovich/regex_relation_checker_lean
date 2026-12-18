module

public import RegexRel.MatchTransitionScan

@[expose] public section
namespace RegexRel.MatchClosureStep

open RustNfaArena MatchTransitionScan RustNfaSubset RustNfaClosure

def seedScan (slots : Nat) : List Nat → Scan → Option Scan
  | [], s => some s
  | i :: more, s => (pushFresh slots i s).bind (seedScan slots more)

theorem seed_refines (slots : Nat) (seeds : List Nat) (s : Scan) :
    (seedScan slots seeds s).map view = scan slots seeds (view s) := by
  induction seeds generalizing s with
  | nil => rfl
  | cons i more ih =>
    rw [seedScan, scan, ← push_refines]
    cases pushFresh slots i s <;> simp [ih]

/-- The vector tail is the top. The budget counts pops, including repeated cycles
only when a previously unmarked state has actually been pushed. -/
def popLoop (g : Nfa) (slots : Nat) : Nat → Scan → Option Scan
  | 0, s => if s.hits.isEmpty then some s else none
  | fuel+1, s =>
    match s.hits.getLast? with
    | none => some s
    | some i => do
      let r ← g.states[i]?
      let next ← seedScan slots r.epsilon ⟨s.seen, s.hits.dropLast⟩
      popLoop g slots fuel next

theorem pop_refines (g : Nfa) (slots fuel : Nat) (s : Scan) :
    (popLoop g slots fuel s).map view = drain g slots fuel (view s) := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | mk seen ids =>
      cases ids <;> simp [popLoop, drain, view]
  | succ fuel ih =>
    obtain ⟨seen, ids⟩ := s
    induction ids using List.reverseRecOn with
    | nil => rfl
    | append_singleton ids i _ =>
      simp only [popLoop, drain, view, List.getLast?_concat,
        List.dropLast_concat, List.reverse_append, List.reverse_singleton,
        List.singleton_append, readState]
      cases h : g.states[i]? with
      | none => rfl
      | some r =>
        have checked := seed_refines slots r.epsilon ⟨seen, ids⟩
        simp only [view] at checked
        simp only [Option.bind_eq_bind, Option.bind_some, ← checked]
        cases seedScan slots r.epsilon ⟨seen, ids⟩ <;> simp [ih]

def close (g : Nfa) (slots : Nat) (seeds : List Nat) : Option (List Nat) := do
  let s ← seedScan slots seeds ⟨List.replicate g.states.length false, []⟩
  let final ← popLoop g slots g.states.length s
  pure (enumerateMarks final.seen)

theorem close_eq (g : Nfa) (slots : Nat) (seeds : List Nat) :
    close g slots seeds = closureSubset g slots seeds := by
  let init : Scan := ⟨List.replicate g.states.length false, []⟩
  unfold close closureSubset closureMarks
  rw [show initial g.states.length = view init from rfl, ← seed_refines]
  change (do let s ← seedScan slots seeds init; _) = _
  cases seedScan slots seeds init with
  | none => rfl
  | some s =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ← pop_refines]
    cases popLoop g slots g.states.length s <;> rfl

def move (g : Nfa) (slots : Nat) (ids : List Nat) (c : Scalar) : Option (List Nat) :=
  (collect g slots ids c).bind (close g slots)

theorem move_eq (g : Nfa) (slots : Nat) (ids : List Nat) (c : Scalar) :
    move g slots ids c = RustNfaStep.step g slots ids c := by
  rw [move, exact_targets, RustNfaStep.step, funext (close_eq g slots)]

theorem move_semantics {r g} (wf : NfaWF r g) (slots : Nat) (room : g.states.length ≤ slots)
    (ids : List Nat) (ok : Canonical g.states.length ids) (c : Scalar) :
    ∃ next, move g slots ids c = some next ∧ Canonical g.states.length next ∧
      RustNfaStep.represented g next =
        (interpret g wf).toMathlib.stepSet (RustNfaStep.represented g ids) c := by
  rw [move_eq]
  exact RustNfaStep.step_semantic wf slots room ids c ok

end RegexRel.MatchClosureStep
