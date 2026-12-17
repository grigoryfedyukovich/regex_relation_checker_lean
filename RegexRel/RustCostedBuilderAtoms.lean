module

public import RegexRel.RustCostedCompiledMatching
public import RegexRel.RustNfaBuilderAtoms

@[expose] public section

namespace RegexRel.RustCostedBuilderAtoms

open RustAstAdapter (CheckedSet Expr)
open RustNfaArena (Resources Arena Nfa)
open RustNfaBuilderPrimitives (allocate appendEpsilon appendTransition)
open RustNfaBuilderAtoms (Kind kindOf build buildAtom)
open RustCostedExecution (Metered)

/-- Allocation reserves both capacity checks and one vector append. -/
def allocateCost (resources : Resources) (arena : Arena) : Metered (Option (Nat × Arena)) :=
  ⟨allocate resources arena,3⟩

/-- Charge an indexed read, a target check, one row replacement, and
the full arena walk used to count edges. List storage represents
logical vectors with constant-time indexed reads and row lengths. -/
def epsilonCost (resources : Resources) (arena : Arena) (source target : Nat) : Metered (Option Arena) :=
  ⟨appendEpsilon resources arena source target,3+arena.length⟩

/-- The reservation additionally covers the full interval admission scan
and the empty-label test. It is conservative on early refusal. -/
def transitionCost (resources : Resources) (arena : Arena) (source target : Nat)
    (label : CheckedSet) : Metered (Option Arena) :=
  ⟨appendTransition resources arena source target label,4+arena.length+label.val.length⟩

def labelWidth : Kind → Nat
  | .label label => label.val.length
  | _ => 0

def edgeCost (resources : Resources) (arena : Arena) (source target : Nat) :
    Kind → Metered (Option Arena)
  | .epsilon => epsilonCost resources arena source target
  | .label label => transitionCost resources arena source target label
  | .disconnected => ⟨some arena,0⟩

def atomCost (resources : Resources) (arena : Arena) (kind : Kind) : Metered (Option Nfa) :=
  let first := allocateCost resources arena
  match first.result with
  | none => ⟨none,first.work⟩
  | some (entry,afterEntry) =>
    let second := allocateCost resources afterEntry
    match second.result with
    | none => ⟨none,first.work+second.work⟩
    | some (exit,afterExit) =>
      let linked := edgeCost resources afterExit entry exit kind
      ⟨linked.result.map (fun states => ⟨states,entry,exit⟩),first.work+second.work+linked.work⟩

private theorem allocated_one {resources : Resources} {arena after : Arena} {slot : Nat}
    (ran : allocate resources arena = some (slot,after)) :
    after.length = arena.length+1 := by
  unfold allocate at ran
  split at ran
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj ran)
    simp
  · contradiction

/-- Metered atom construction reproduces allocation, all edge cases,
and early rejection with a bound from the original arena and label. -/
theorem atom_cost_contract (resources : Resources) (arena : Arena) (kind : Kind) :
    (atomCost resources arena kind).result = build resources arena kind ∧
    (atomCost resources arena kind).work ≤ 12+arena.length+labelWidth kind := by
  cases first : allocate resources arena with
  | none =>
    simp [atomCost,allocateCost,build,first]
    omega
  | some entryPair =>
    obtain ⟨entry,afterEntry⟩ := entryPair
    cases second : allocate resources afterEntry with
    | none =>
      simp [atomCost,allocateCost,build,first,second]
      omega
    | some exitPair =>
      obtain ⟨exit,afterExit⟩ := exitPair
      have grows := (allocated_one second).trans (congrArg (· + 1) (allocated_one first))
      cases kind <;> simp [atomCost,build,allocateCost,edgeCost,epsilonCost,transitionCost,
        first,second,labelWidth,grows,Option.map_eq_bind] <;> omega

def sourceAtomCost (resources : Resources) (arena : Arena) (source : Expr) : Metered (Option Nfa) :=
  match kindOf source with
  | none => ⟨none,1⟩
  | some kind =>
    let built := atomCost resources arena kind
    ⟨built.result,1+built.work⟩

theorem source_atom_cost_contract (resources : Resources) (arena : Arena) (source : Expr) :
    (sourceAtomCost resources arena source).result = buildAtom resources arena source ∧
    (sourceAtomCost resources arena source).work ≤
      13+arena.length+((kindOf source).map labelWidth).getD 0 := by
  unfold sourceAtomCost buildAtom
  cases kindOf source with
  | none => simp; omega
  | some kind =>
    obtain ⟨exact,work⟩ := atom_cost_contract resources arena kind
    constructor
    · simp [exact]
    · simp only [Option.map_some,Option.getD_some]
      omega

end RegexRel.RustCostedBuilderAtoms
