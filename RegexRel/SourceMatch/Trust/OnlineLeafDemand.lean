module

public import RegexRel.SourceMatch.Trust.OnlineCuts
public import RegexRel.SourceMatch.Trust.ClassEntrySpans

/-! A leaf reservation depends on the atom selector and the shorthand
arm, both available from the cursor before the selected constructor. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineLeafDemand

open SourceMatch.Resource.FrontendLifetime.Grammar (leafBytes)
open RustParserRecursive (Parsed nextChar)
open RustParserStream (Entry peek)
open ParserSites (Result abortAt)
open RegexSourceLanguage (Policy)

open SourceMatch.Resource.FrontendLifetime.Grammar renaming label → retainedLabel

def escapeBytes (prog : Atom.Escape.Program) (code : Option Char) : Nat :=
  if (code.bind (Atom.Escape.select prog)).isSome then retainedLabel else 0

def demand (read : Nat → Option Char) (prog : Atom.Escape.Program) (i : Nat) : Nat :=
  let first := read i
  if first = some '.' then retainedLabel
  else if first = some '\\' then escapeBytes prog (read (i+1))
  else 0

theorem selected_set (c : Char) :
    (Atom.Escape.select Atom.Escape.canonical c).isSome =
      (MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape false c)).isSome := by
  rw [Atom.Escape.select_exact]
  have read := MatchRelB2MirShorthandRefine.dispatch_exact false c
  rw [MatchRelB2MirEscapeCaptured.captured_escape_operands,MatchRelB2MirEscape.standard_dispatch] at read
  rw [← read]
  unfold MatchRelB2MirShorthand.Plan.model
  cases MatchRelB2MirShorthandCaptured.captured.select c <;> rfl

def leafSet : Except RustParserLeaves.Failure RustParserLeaves.ReadLeaf → Bool
  | .ok ⟨.charSet _,_,_⟩ => true
  | _ => false

theorem escape_bytes (p : Policy) (s : String) (i : Nat) :
    leafBytes (ParserSites.escapeAt p s i) =
      if leafSet (RustParserLeaves.parseEscape p false s (i+1)) then retainedLabel else 0 := by
  unfold ParserSites.escapeAt RustParserRecursive.escapeNode
  split <;> simp_all only [leafBytes,ParserSites.annotate,leafSet,ite_true,Bool.false_eq_true,ite_false]

private theorem classify (p : Policy) (span : RustAstAdapter.Span) (i : Nat)
    (meaning : Except RegexSourceLanguage.Diagnostic RegexSourceLanguage.Escape) :
    (MatchRelB2MirShorthandRefine.setOf meaning).isSome =
      leafSet (match meaning with
        | .error reason => .error ⟨reason,span⟩
        | .ok (.literal v) => RustParserLeaves.literal p v span i
        | .ok (.charSet ranges) => .ok ⟨.charSet ranges,span,i⟩) := by
  rcases meaning with _|(_|_)
  · rfl
  · rename_i v
    change false = leafSet (RustParserLeaves.literal p v span i)
    unfold RustParserLeaves.literal
    split <;> rfl
  · rfl

theorem escape_exact (p : Policy) (s : String) (i : Nat) :
    escapeBytes Atom.Escape.canonical (nextChar s (i+1)) = leafBytes (ParserSites.escapeAt p s i) := by
  rw [escape_bytes]
  unfold nextChar RustParserLeaves.parseEscape
  cases read : peek s (i+1) with
  | none => rfl
  | some e =>
    simp only [escapeBytes, Option.map_some, Option.bind_some, selected_set]
    exact congrArg (fun x : Bool => if x then retainedLabel else 0)
      (classify p (RustParserStream.sourceSpan s (i+1-1) (i+1+1)) (i+1+1)
        (RegexSourceLanguage.escape false e.character))

private theorem ordinary_zero (p : Policy) (s : String) (i : Nat) (c : Char)
    (noBracket : c ≠ '[') (noEscape : c ≠ '\\') (noDot : c ≠ '.') :
    leafBytes (ParserSites.leafAt p s i c) = 0 := by
  rw [ParserSites.leafAt,ite_eq_right noBracket,ite_eq_right noEscape]
  by_cases beginning : c = '^'
  · subst c; rfl
  by_cases ending : c = '$'
  · subst c; rfl
  by_cases star : c = '*'
  · subst c; rfl
  by_cases plus : c = '+'
  · subst c; rfl
  by_cases question : c = '?'
  · subst c; rfl
  by_cases brace : c = '{'
  · subst c; rfl
  by_cases close : c = ')'
  · subst c; rfl
  rw [RustParserRecursive.leafNode.eq_11 _ _ _ _ noBracket noDot noEscape beginning ending
    star plus question brace close]
  by_cases allowed : RegexSourceLanguage.acceptsChar p c = true
  · rw [ite_eq_left allowed]; rfl
  · rw [ite_eq_right allowed]; rfl

theorem atom_leaf (p : Policy) (s : String) (i : Nat) (c : Char)
    (read : nextChar s i = some c) (noGroup : c ≠ '(') :
    ParserSites.atomStep p s (fun j => .error (abortAt s j)) i = ParserSites.leafAt p s i c := by
  rw [ParserSites.atomStep,read]
  generalize ParserSites.leafAt p s i = leaf
  generalize ParserSites.groupAt s (fun j => .error (abortAt s j)) i = grouped
  split <;> simp_all only [Option.some.injEq,reduceCtorEq]

theorem group_zero (s : String) (i : Nat) :
    leafBytes (ParserSites.groupAt s (fun j => .error (abortAt s j)) i) = 0 := by
  unfold ParserSites.groupAt
  split <;> rfl

theorem atom_group (p : Policy) (s : String) (i : Nat)
    (read : nextChar s i = some '(') :
    ParserSites.atomStep p s (fun j => .error (abortAt s j)) i =
      ParserSites.groupAt s (fun j => .error (abortAt s j)) i := by
  rw [ParserSites.atomStep,read]
  rfl

private theorem dot_bytes (p : Policy) (s : String) (i : Nat) :
    leafBytes (ParserSites.leafAt p s i '.') = retainedLabel := by
  rw [ParserSites.leafAt,ite_eq_right (by decide : '.' ≠ '['),
    ite_eq_right (by decide : '.' ≠ '\\'),RustParserRecursive.leafNode.eq_2]
  rfl

theorem demand_dot (read : Nat → Option Char) (prog : Atom.Escape.Program) (i : Nat)
    (chosen : read i = some '.') : demand read prog i = retainedLabel := by
  simp only [demand,chosen,ite_true]

theorem demand_escape (read : Nat → Option Char) (prog : Atom.Escape.Program) (i : Nat)
    (chosen : read i = some '\\') : demand read prog i = escapeBytes prog (read (i+1)) := by
  rw [demand,chosen,ite_eq_right (by decide : some '\\' ≠ some '.')]
  rfl

theorem demand_zero (read : Nat → Option Char) (prog : Atom.Escape.Program) (i : Nat)
    (noDot : read i ≠ some '.') (noEscape : read i ≠ some '\\') :
    demand read prog i = 0 := by
  simp only [demand,ite_eq_right noDot,ite_eq_right noEscape]

private theorem local_zero (p : Policy) (s : String) (i : Nat) (noneAt : nextChar s i = none) :
    leafBytes (ParserSites.atomStep p s (fun j => .error (abortAt s j)) i) = 0 := by
  rw [ParserSites.atomStep,noneAt]
  rfl

theorem exact_demand (p : Policy) (s : String) (i : Nat) (outside : nextChar s i ≠ some '[') :
    demand (nextChar s) Atom.Escape.canonical i =
      leafBytes (ParserSites.atomStep p s (fun j => .error (abortAt s j)) i) := by
  let read := nextChar s
  cases chosen : read i with
  | none =>
    exact (demand_zero read _ i (by simp [chosen]) (by simp [chosen])).trans (local_zero p s i chosen).symm
  | some c =>
    by_cases group : c = '('
    · subst c
      have before := demand_zero read Atom.Escape.canonical i
        (fun h => (by decide : some '(' ≠ some '.') (chosen.symm.trans h))
        (fun h => (by decide : some '(' ≠ some '\\') (chosen.symm.trans h))
      have after := (congrArg leafBytes (atom_group p s i chosen)).trans (group_zero s i)
      exact before.trans after.symm
    have tail := congrArg leafBytes (atom_leaf p s i c chosen group).symm
    by_cases dot : c = '.'
    · subst c
      exact (demand_dot read _ i chosen).trans ((dot_bytes p s i).symm.trans tail)
    by_cases escaped : c = '\\'
    · subst c
      exact (demand_escape read _ i chosen).trans ((escape_exact p s i).trans tail)
    have noBracket : c ≠ '[' := fun h => outside (chosen.trans (congrArg some h))
    have noDot : read i ≠ some '.' := fun h => dot (Option.some.inj (chosen.symm.trans h))
    have noEscape : read i ≠ some '\\' := fun h => escaped (Option.some.inj (chosen.symm.trans h))
    exact (demand_zero read _ i noDot noEscape).trans
      ((ordinary_zero p s i c noBracket escaped dot).symm.trans tail)

end RegexRel.SourceMatch.Trust.OnlineLeafDemand
