module

public import RegexRel.MatchRelA1LookupArrays
public import RegexRel.MatchRelA4AcceptArrays
public import RegexRel.MatchRelD2MirCharsetBounds

@[expose] public section
namespace RegexRel.MatchRelA4ArrayLookup

open RustAstAdapter (CheckedSet)
open RustNfaArena (Nfa NfaWF Resources State Transition readState)
open MatchRelA1MirCaptured (captured)
open MatchRelA1MirDecode (Lookup)
open MatchRelA4ClosureStorage (offer arrays)
open MatchRelA4StepArrays (Scratch)
open MatchRelA4StepDecode (Plan ClosureCall)

def lookup (label : CheckedSet) (scalar : Scalar) : MatchRelA1Execute.Outcome :=
  MatchRelA1LookupArrays.eval captured label.val.toArray scalar

def scanRow (p : Plan) (capacity : Nat) (scalar : Scalar) : List Transition → Scratch → Option Scratch
  | [], work => some work
  | edge :: more, work => do
    let hit ← (lookup edge.label scalar).toOption
    if hit == p.testSeenOnHit then
      let moved ← offer arrays (!p.pushOnSeen) p.writtenSeen capacity edge.target work
      scanRow p capacity scalar more moved
    else scanRow p capacity scalar more work

def scanSubset (p : Plan) (g : Nfa) (capacity : Nat) (scalar : Scalar) :
    List Nat → Scratch → Option Scratch
  | [], work => some work
  | id :: more, work => do
    let state ← readState g.states id
    let moved ← scanRow p capacity scalar state.transitions work
    scanSubset p g capacity scalar more moved

def targets (p : Plan) (g : Nfa) (capacity : Nat) (subset : List Nat) (scalar : Scalar) :
    Option (List Nat) :=
  (scanSubset p g capacity scalar subset ⟨Array.replicate g.states.length p.initialSeen, #[]⟩).map
    (fun work => work.pending.toList)

def step (p : Plan) (close : ClosureCall) (g : Nfa) (capacity : Nat) (subset : List Nat) (scalar : Scalar) :
    Option (List Nat) :=
  (targets p g capacity subset scalar).bind (close g capacity)

private theorem row_eq (p : Plan) (capacity : Nat) (scalar : Scalar) (row : List Transition) :
    scanRow p capacity scalar row = MatchRelA4StepArrays.scanRow p captured.lower capacity scalar row := by
  induction row with
  | nil => rfl
  | cons edge more ih =>
    funext work
    simp only [scanRow, MatchRelA4StepArrays.scanRow, lookup, MatchRelA1LookupArrays.captured_eval_eq, ih]

private theorem subset_eq (p : Plan) (g : Nfa) (capacity : Nat) (scalar : Scalar) (ids : List Nat) :
    scanSubset p g capacity scalar ids =
      MatchRelA4StepArrays.scanSubset p captured.lower g capacity scalar ids := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    funext work
    simp only [scanSubset, MatchRelA4StepArrays.scanSubset, row_eq, ih]

theorem step_eq (p : Plan) (close : ClosureCall) (g : Nfa) (capacity : Nat) (subset : List Nat) (scalar : Scalar) :
    step p close g capacity subset scalar =
      MatchRelA4StepArrays.execute p captured.lower close g capacity subset scalar := by
  simp only [step, MatchRelA4StepArrays.execute, targets, MatchRelA4StepArrays.targets, subset_eq]

def methods : MatchRelA4Matches.Methods :=
  {MatchRelA4AcceptArrays.methods with
    advance := step MatchRelA4StepCaptured.captured
      (MatchRelA4ClosureStorage.execute arrays MatchRelA4Closure.capturedClosure)}

theorem methods_eq : methods = MatchRelA4AcceptArrays.methods := by
  have stepSame :
      step MatchRelA4StepCaptured.captured
        (MatchRelA4ClosureStorage.execute arrays MatchRelA4Closure.capturedClosure) =
        MatchRelA4AcceptArrays.methods.advance := by
    funext g capacity subset scalar
    exact step_eq _ _ g capacity subset scalar
  unfold methods
  rw [stepSame]

/-- The stored-label invariant bounds the actual interval array. The
    insertion index and the selected predecessor are exact machine words. -/
theorem edge_word_indices {r : Resources} {g : Nfa} (wf : NfaWF r g)
    (state : State) (stored : state ∈ g.states)
    (edge : Transition) (owned : edge ∈ state.transitions) (scalar : Scalar) :
    let cut := captured.cut edge.label.val scalar
    edge.label.val.toArray.size < 2^64 ∧
      cut.toUInt64.toNat = cut ∧ (cut - captured.offset).toUInt64.toNat = cut - captured.offset ∧
      (captured.subtracts cut = true →
        ∃ interval, edge.label.val.toArray[cut - captured.offset]? = some interval) := by
  have bounded := (MatchRelD2MirFromExpr.admitted_label_width edge.label (wf.labels state stored edge owned)).1
  have width : edge.label.val.length < 2^64 := bounded.trans_lt (by decide)
  have words := MatchRelA1MirRefine.captured_word_projection edge.label.val scalar width
  refine ⟨by simpa only [List.size_toArray] using width, words.2.1, words.2.2, ?_⟩
  intro chosen
  obtain ⟨_, interval, found⟩ := MatchRelA1MirRefine.captured_safe_predecessor edge.label.val scalar chosen
  exact ⟨interval, by simpa only [List.getElem?_toArray] using found⟩

end RegexRel.MatchRelA4ArrayLookup
