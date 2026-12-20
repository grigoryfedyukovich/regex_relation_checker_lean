module

public import RegexRel.SourceMatch.BuildCapacity

/-!
# Primitive order, mutable indices and label ownership

The two state allocations precede label initialization. Transition bb4
uses the drop flag to distinguish a moved set from an empty one. The
mutable read and its target are in bounds at the point of the call.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Build

open RustNfaArena (Resources Arena readState)
open RustAstAdapter (CheckedSet)
open RustNfaBuilderPrimitives (appendTransition)
open MatchRelC2Compile
open MatchRelC2Compile.Trace (History)
open MatchRelA3Charset (pinnedVectorCalls)

variable {rs : Resources} {arena : Arena}

/-- The by-value input is obtained only after both endpoint IDs. -/
def initLabel (p : AtomProgram) (storage : Trace.Storage rs) (mk : Unit → CheckedSet) :
    Option (Trace.Fragment rs) := do
  let (a, first) ← Trace.state storage
  let (b, pair) ← Trace.state first
  let value := mk ()
  let inserted ← Trace.transition pinnedBuilder.primitives pair
    (p.edgeFrom.select a b) (p.edgeTo.select a b) value
  return ⟨inserted, p.start.select a b, p.finish.select a b⟩

theorem literal_order (box : Box) (recur : Trace.TracedBuilder) (s : Trace.Storage rs)
    (ch : Scalar) (span : RustAstAdapter.Span) :
    dispatch box recur rs s (.literal ch span) =
      initLabel pinnedBuilder.literal s (fun _ => literal box ch) := rfl

theorem charset_order (box : Box) (recur : Trace.TracedBuilder) (s : Trace.Storage rs)
    (label : CheckedSet) (span : RustAstAdapter.Span) :
    dispatch box recur rs s (.charSet label span) =
      initLabel pinnedBuilder.charset s (fun _ => cloned label) := rfl

inductive Disposition where
  | dropped
  | moved

def transitionCall (rows : Array Row) (a b : Nat) (set : CheckedSet) :
    Option (Array Row × Disposition) := do
  let empty ← pinnedVectorCalls.emptyTest set.val
  if empty then return (rows, .dropped)
  let state ← rows[a]?
  let inserted := state.transitions.push ⟨set, b⟩
  return (rows.setIfInBounds a {state with transitions := inserted}, .moved)

theorem transition_order (rows : Array Row) (a b : Nat) (set : CheckedSet) :
    transitionCall rows a b set =
      (insertTransition rows a b set).map
        (fun next => (next, if set.val.isEmpty then .dropped else .moved)) := by
  cases empty : set.val.isEmpty <;> cases read : rows[a]? <;>
    simp [transitionCall, is_empty_eq, insertTransition, empty, read]

/-- Bounds at the pre-write length, even for a target that is only
copied as data and will first be dereferenced by a later search. -/
def Addressed (rows : Array Row) : Write → Prop
  | .state id => id = rows.size
  | .epsilon a b | .transition a b _ => a < rows.size ∧ b < rows.size

def AllAddressed : List Write → Prop
  | [] => True
  | w :: prior => AllAddressed prior ∧ ∃ rows, replay prior = some rows ∧ Addressed rows w

theorem transition_ids {after : Arena} {a b : Nat} {set : CheckedSet}
    (ran : appendTransition rs arena a b set = some after) :
    a < arena.length ∧ b < arena.length := by
  cases read : readState arena a with
  | none => simp [appendTransition, read] at ran
  | some row =>
    refine ⟨(List.getElem?_eq_some_iff.mp read).1, ?_⟩
    by_contra invalid
    simp [appendTransition, read, invalid] at ran

theorem all_addressed (h : History rs arena) : AllAddressed (writes h) := by
  induction h with
  | start => trivial
  | state prev id ran ih =>
    refine ⟨ih, _, replay_exact prev, ?_⟩
    exact (congrArg Prod.fst (state_eq ran)).symm
  | epsilon prev a b ran ih =>
    obtain ⟨_, read, target, _⟩ := RustNfaBuilderPrimitives.epsilon_effect ran
    refine ⟨ih, _, replay_exact prev, ?_⟩
    simp only [Addressed, pack, List.size_toArray, List.length_map]
    exact ⟨(List.getElem?_eq_some_iff.mp read).1, target⟩
  | transition prev a b label ran ih =>
    refine ⟨ih, _, replay_exact prev, ?_⟩
    simpa only [Addressed, pack, List.size_toArray, List.length_map] using transition_ids ran

/-- No branch of the captured Rust root handles insufficient logical
room. An absent witness delimits the qualification domain. -/
theorem domain (rs : Resources) (tree : RustParserRecursive.Parsed) :
    (∃ g, run rs tree = some g) ↔ MatchArena.FitsPlan rs tree.expr := by
  rw [run, fromExpr_eq]
  exact MatchArena.compile_iff rs tree.expr

/-- Allocation allowance calculated before parsing. The graph reserve is
independent of the work cap and of any eventual answer. -/
def inputBytes (cfg : MatchRelG3RawNfa.NativeConfig) (pattern : String) : Nat :=
  2 * byteBound (bound cfg pattern) (2 * bound cfg pattern) +
    MatchRelC1ReverseSeed.intervalBytes * 0x110000

theorem input_peak {cfg : MatchRelG3RawNfa.NativeConfig} {pattern : String}
    {tree : RustParserRecursive.Parsed} (rs : Resources)
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree) :
    peakBytes rs tree ≤ inputBytes cfg pattern := by
  obtain ⟨states, edges⟩ := input_costs (cfg := cfg) parsed rs.wordMax
  have request := MatchRelC1NfaResource.request_ceiling_mono (minimum := 4) states
  have bytes : plannedBytes rs tree ≤ byteBound (bound cfg pattern) (2 * bound cfg pattern) :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ request)
      (Nat.mul_le_mul_left _ states)) (Nat.mul_le_mul_left _ edges)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ bytes) _

/-- A sufficient stack allowance given a bound on bytes per active
build and its optional repeat helper, and a separate fixed allowance
for from_expr, leaf helpers and library calls. -/
def stackBytes (pattern : String) (fixed perLevel : Nat) : Nat :=
  fixed + perLevel * (pattern.toList.length + 2)

theorem Evidence.stack_bytes {pattern : String} {tree : RustParserRecursive.Parsed}
    {g : RustNfaArena.Nfa} (ev : Evidence rs pattern tree g)
    {child : RustAstAdapter.Expr} {frames : Nat} (live : Active tree.expr child frames)
    (fixed perLevel : Nat) :
    fixed + perLevel * frames ≤ stackBytes pattern fixed perLevel :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (ev.stack _ _ live)) _

end RegexRel.SourceMatch.Build
