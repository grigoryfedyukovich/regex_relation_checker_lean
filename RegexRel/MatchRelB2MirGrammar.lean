module

public import RegexRel.MatchRelB2MirParseRefine

@[expose] public section
namespace RegexRel.MatchRelB2MirGrammar

open ParserSites
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed Sequence concatNode altNode nextChar)
open RustAstAdapter (Expr Span)
open RustParserStream (currentOffset sourceSpan)
open RustParserRepeat (Bounds)

structure Grammar where
  delimiter : Char
  stopFirst : Char
  stopSecond : Char
  starLower : Nat
  plusLower : Nat
  questionLower : Nat
  questionUpper : Nat

def standard : Grammar := ⟨'|', ')', '|', 0, 1, 0, 1⟩

def Grammar.stops (q : Grammar) (input : String) (i : Nat) : Bool :=
  match nextChar input i with
  | none => true
  | some c => decide (c = q.stopFirst ∨ c = q.stopSecond)

/-- The braced numeric parser remains a separate lower call. -/
def Grammar.quant (q : Grammar) (p : Policy) (input : String) (i : Nat) : Result (Option Bounds) :=
  match nextChar input i with
  | some '*' => .ok (some ⟨q.starLower, none, i + 1, false⟩)
  | some '+' => .ok (some ⟨q.plusLower, none, i + 1, false⟩)
  | some '?' => .ok (some ⟨q.questionLower, some q.questionUpper, i + 1, false⟩)
  | some '{' => (braces p input i).map some
  | _ => .ok none

/-- The emitted operator code tests lazy/possessive before the second
    quantifier branch. Both report the offending UTF-8 span. -/
def rejectSuffix (input : String) (i : Nat) : Option Fault :=
  match nextChar input i with
  | none => none
  | some c =>
    let span := sourceSpan input i (i + 1)
    if c = '?' ∨ c = '+' then
      some (decline .lazyOrPossessive span
        ("lazy or possessive quantifier suffix " ++ MatchCLI.showChar c ++ " is not supported") .suffix)
    else if c = '*' ∨ c = '{' then
      some (bad .repeatedQuantifier span ("multiple quantifiers are not allowed; found " ++ MatchCLI.showChar c))
    else none

def Grammar.repeat (q : Grammar) (p : Policy) (input : String) (atom : Parsed) : Result Parsed := do
  match ← q.quant p input atom.next with
  | none => pure atom
  | some b =>
    match rejectSuffix input b.next with
    | some f => throw f
    | none => pure ⟨RustParserRepeat.repeated input atom.expr b, b.next⟩

def Grammar.concat (q : Grammar) (p : Policy) (input : String) (atom : Nat → Result Parsed)
    (tail : Nat → Result Sequence) (i : Nat) : Result Sequence :=
  if q.stops input i then .ok ⟨[], i⟩
  else do
    let body ← atom i
    let quantified ← q.repeat p input body
    let rest ← tail quantified.next
    pure ⟨quantified.expr :: rest.expressions, rest.next⟩

def Grammar.branches (q : Grammar) (input : String) (concat tail : Nat → Result Sequence)
    (i : Nat) : Result Sequence :=
  if nextChar input i = some q.delimiter then do
    let branch ← concat (i + 1)
    let rest ← tail branch.next
    pure ⟨concatNode input (i + 1) branch.next branch.expressions :: rest.expressions, rest.next⟩
  else .ok ⟨[], i⟩

def alternate (input : String) (concat nextBranch : Nat → Result Sequence) (i : Nat) : Result Parsed := do
  let first ← concat i
  let rest ← nextBranch first.next
  pure ⟨altNode input i rest.next (concatNode input i first.next first.expressions) rest.expressions, rest.next⟩

/-- Fuel is a totality device for the recursive interpreter. The recursive
    atom clause is the existing executable grouping/leaf callback. -/
def Grammar.layer (q : Grammar) (p : Policy) (input : String) : Nat → Layer
  | 0 => ⟨fun i => .error (abortAt input i), fun i => .error (abortAt input i),
      fun i => .error (abortAt input i), fun i => .error (abortAt input i)⟩
  | n + 1 =>
    let prev := q.layer p input n
    ⟨atomStep p input prev.alt, q.concat p input prev.leaf prev.cat,
      q.branches input prev.cat prev.branches, alternate input prev.cat prev.branches⟩

/-- The actual MIR maps the last child through its end-span closure. The
    offset model agrees when the called child returns this post-cursor span. -/
def sourceConcat (start : Nat) (parts : List Expr) : Expr :=
  match parts with
  | [] => .empty ⟨start, start⟩
  | [single] => single
  | _ => .concat parts ⟨start, (parts.getLast?.map (fun e => e.span.stop)).getD start⟩

def sourceAlt (start : Nat) (first : Expr) (rest : List Expr) : Expr :=
  match rest with
  | [] => first
  | _ => .alt (first :: rest) ⟨start, ((first :: rest).getLast?.map (fun e => e.span.stop)).getD start⟩

theorem concat_constructor (input : String) (start stop : Nat) (parts : List Expr)
    (atEnd : (parts.getLast?.map fun e => e.span.stop).getD (currentOffset input start) = currentOffset input stop) :
    sourceConcat (currentOffset input start) parts = concatNode input start stop parts := by
  cases parts with
  | nil => rfl
  | cons first rest =>
    cases rest with
    | nil => rfl
    | cons second later =>
      unfold sourceConcat concatNode sourceSpan
      rw [atEnd]

theorem alt_constructor (input : String) (start stop : Nat) (first : Expr) (rest : List Expr)
    (atEnd : ((first :: rest).getLast?.map fun e => e.span.stop).getD (currentOffset input start) =
      currentOffset input stop) :
    sourceAlt (currentOffset input start) first rest = altNode input start stop first rest := by
  cases rest with
  | nil => rfl
  | cons second later =>
    unfold sourceAlt altNode sourceSpan
    rw [atEnd]


end RegexRel.MatchRelB2MirGrammar
