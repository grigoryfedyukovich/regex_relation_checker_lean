module

public import RegexRel.RustNfaCompile

@[expose] public section

namespace RegexRel.MatchRelC2Compile

open RustNfaArena (Arena Nfa Resources)
open RustNfaBuilderLists (Builder)
open RustAstAdapter (Expr)

inductive FragmentField where
  | entry | exit
  deriving DecidableEq, Repr

def FragmentField.read (field : FragmentField) (fragment : Nfa) : Nat :=
  match field with
  | .entry => fragment.start
  | .exit => fragment.accept

/-- Vec::new, the mutable Builder call and the final aggregate construction
form three blocks. Only the last two primitive reads choose endpoints. -/
structure RootProgram where
  newTarget : Nat
  buildTarget : Nat
  entry : FragmentField
  accept : FragmentField
  deriving DecidableEq, Repr

def RootProgram.closed (p : RootProgram) : Bool :=
  p.newTarget == 1 && p.buildTarget == 2

def RootProgram.pack (p : RootProgram) (built : Nfa) : Nfa :=
  ⟨built.states, p.entry.read built, p.accept.read built⟩

def RootProgram.execute (p : RootProgram) (build : Builder) (resources : Resources) (expr : Expr) :
    Option Nfa :=
  if p.closed then (build resources ([] : Arena) expr).map p.pack else none

theorem root_pack_fields (p : RootProgram) (built : Nfa) :
    (p.pack built).states = built.states ∧
    (p.pack built).start = p.entry.read built ∧ (p.pack built).accept = p.accept.read built :=
  ⟨rfl, rfl, rfl⟩

theorem root_exact_call {p : RootProgram} (closed : p.closed = true)
    (build : Builder) (resources : Resources) (expr : Expr) :
    p.execute build resources expr = (build resources [] expr).map p.pack := by
  simp [RootProgram.execute, closed]

end RegexRel.MatchRelC2Compile
