module

public import RegexRel.MatchArena
public import RegexRel.MatchRelE1Threshold

@[expose] public section
namespace RegexRel.MatchRelE1

open RustNfaArena RustNfaMatch
open MatchArena (routedGraph)
open MatchOrient (Mode send)
open RustPublicParsedMatch (sourceWord)

/-- The ideal profile uses the same selected graph and subject as the
oriented worker, and ignores state capacity and the clock. -/
def orientedProfile (g : Nfa) (slots : Nat) (orientation : Mode) (s : String) : Option (List Key) := do
  let graph := routedGraph g orientation
  let start ← RustNfaStep.startSubset graph slots
  prefixStates graph slots (sourceWord (send orientation s)) start

theorem oriented_profile_unique {g slots orientation s left right}
    (a : orientedProfile g slots orientation s = some left)
    (b : orientedProfile g slots orientation s = some right) : left = right :=
  Option.some.inj (a.symm.trans b)

theorem oriented_profile_exists {rs g} (orientation : Mode) (s : String)
    (wf : NfaWF rs g) :
    ∃ start keys, RustNfaStep.startSubset (routedGraph g orientation) rs.stateSlots = some start ∧
      Route (routedGraph g orientation) rs.stateSlots start (sourceWord (send orientation s)) keys ∧
      orientedProfile g rs.stateSlots orientation s = some keys := by
  have graphWf : NfaWF rs (routedGraph g orientation) := by
    cases orientation with
    | auto | forward => exact wf
    | reversed => exact MatchArena.mirror_wf wf
  obtain ⟨start, atStart, canonical, _⟩ := RustNfaStep.start_semantic graphWf rs.stateSlots graphWf.stateSlots
  obtain ⟨keys, states, route, _⟩ := checked_prefix_states (word := sourceWord (send orientation s)) graphWf graphWf.stateSlots canonical
  refine ⟨start,keys,atStart,route,?_⟩
  simp [orientedProfile,atStart,states]

theorem oriented_profile_take {g slots orientation s keys}
    (whole : orientedProfile g slots orientation s = some keys) (n : Nat) :
    ∃ start, RustNfaStep.startSubset (routedGraph g orientation) slots = some start ∧
      prefixStates (routedGraph g orientation) slots ((sourceWord (send orientation s)).take n) start =
        some (keys.take (n + 1)) := by
  obtain ⟨start,atStart,rest⟩ := Option.bind_eq_some_iff.mp whole
  have route_of_states {graph slots w current keys}
      (computed : prefixStates graph slots w current = some keys) : Route graph slots current w keys := by
    induction w generalizing current keys with
    | nil =>
      have equal : [current] = keys := Option.some.inj computed
      subst keys
      exact .done current
    | cons c cs ih =>
      obtain ⟨next,step,remainder⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨tail,profile,eq⟩ := Option.bind_eq_some_iff.mp remainder
      have equal : current :: tail = keys := Option.some.inj eq
      subst keys
      exact .next step (ih profile)
  exact ⟨start,atStart,MatchExactAdmission.route_function (route_take (route_of_states rest) n)⟩

end RegexRel.MatchRelE1
