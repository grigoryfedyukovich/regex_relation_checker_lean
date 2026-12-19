module

public import RegexRel.MatchRelB2MirCountCaptured

@[expose] public section
namespace RegexRel.MatchRelB2MirCountRefine

open MatchRelB2MirCount MatchRelB2MirCountCaptured
open ParserSites
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)
open MatchRelB2MirGrammar (Grammar rejectSuffix alternate)
open MatchRelB2MirAtom (AtomPlan)

theorem scan_exact (maximum i a : Nat) (chars : List Char) :
    standard.scan maximum i a chars = readDigits maximum i a chars := by
  induction chars generalizing i a with
  | nil => rfl
  | cons c rest ih =>
    rw [CountPlan.scan, readDigits]
    cases RustParserNumber.digit c with
    | none => rfl
    | some digit =>
      dsimp only
      rw [checked_exact, ← step_eq]
      cases stepped : step maximum a digit with
      | none => rfl
      | some value => exact ih _ _

theorem number_exact (p : Policy) (input : String) (i : Nat) :
    captured.number p input i = ParserSites.number p input i := by
  rw [captured_count, CountPlan.number, ParserSites.number, show standard.initialValue = 0 from rfl, scan_exact]
  rfl

theorem close_exact (p : Policy) (input : String) (i j lo : Nat) (hi : Option Nat) :
    closeBrace p input i j lo hi = close p input i j lo hi := rfl

theorem braces_exact (p : Policy) (input : String) (i : Nat) :
    captured.braces p input i = ParserSites.braces p input i := by
  rw [CountPlan.braces, ParserSites.braces, number_exact]
  cases outcome : ParserSites.number p input (i + 1) with
  | error _ => rfl
  | ok pair =>
    rcases pair with ⟨minimum, j⟩
    cases minimum with
    | none => rfl
    | some lo =>
      simp only [Bind.bind, Except.bind, show captured.comma = ',' from rfl]
      cases next : nextChar input j with
      | none => rfl
      | some c =>
        by_cases closed : c = '}'
        · subst c; exact close_exact p input i j lo (some lo)
        by_cases comma : c = ','
        · subst c
          simp only [Option.some.injEq, ↓reduceIte, number_exact]
          cases read : ParserSites.number p input (j + 1) with
          | error _ => rfl
          | ok pair => rcases pair with ⟨hi, stop⟩; exact close_exact p input i stop lo hi
        · simp only [Option.some.injEq, closed, comma, ↓reduceIte]
          split <;> simp_all

def quantWith (c : CountPlan) (g : Grammar) (policy : Policy) (input : String) (i : Nat) : Result (Option Bounds) :=
  if nextChar input i = some '{' then (c.braces policy input i).map some
  else g.quant policy input i

def repeatWith (c : CountPlan) (g : Grammar) (policy : Policy) (input : String) (atom : Parsed) : Result Parsed := do
  match ← quantWith c g policy input atom.next with
  | none => pure atom
  | some b =>
    match rejectSuffix input b.next with
    | some f => throw f
    | none => pure ⟨RustParserRepeat.repeated input atom.expr b, b.next⟩

def concatWith (c : CountPlan) (g : Grammar) (policy : Policy) (input : String)
    (atom : Nat → Result Parsed) (rest : Nat → Result Sequence) (i : Nat) : Result Sequence :=
  if g.stops input i then .ok ⟨[], i⟩
  else do
    let a ← atom i
    let body ← repeatWith c g policy input a
    let tail ← rest body.next
    pure ⟨body.expr :: tail.expressions, tail.next⟩

theorem quant_exact (g : Grammar) (p : Policy) (input : String) (i : Nat) :
    quantWith captured g p input i = g.quant p input i := by
  unfold quantWith Grammar.quant
  split
  · rename_i h
    rw [h, braces_exact]
    rfl
  · rfl

theorem repeat_exact (g : Grammar) (p : Policy) (input : String) (a : Parsed) :
    repeatWith captured g p input a = g.repeat p input a := by
  rw [repeatWith, Grammar.repeat, quant_exact]
  rfl

theorem concat_exact (g : Grammar) (p : Policy) (input : String) (atom : Nat → Result Parsed)
    (rest : Nat → Result Sequence) :
    concatWith captured g p input atom rest = g.concat p input atom rest := by
  funext i
  unfold concatWith Grammar.concat
  simp only [repeat_exact]

def combinedLayer (c : CountPlan) (g : Grammar) (a : AtomPlan) (policy : Policy) (input : String) : Nat → Layer
  | 0 => ⟨fun i => .error (abortAt input i), fun i => .error (abortAt input i),
      fun i => .error (abortAt input i), fun i => .error (abortAt input i)⟩
  | fuel + 1 =>
    let prev := combinedLayer c g a policy input fuel
    ⟨a.run policy input prev.alt, concatWith c g policy input prev.leaf prev.cat,
      g.branches input prev.cat prev.branches, alternate input prev.cat prev.branches⟩

theorem combined_layer_exact (g : Grammar) (a : AtomPlan) (p : Policy) (input : String) (fuel : Nat) :
    combinedLayer captured g a p input fuel = MatchRelB2MirAtomRefine.layer a g p input fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [combinedLayer, MatchRelB2MirAtomRefine.layer, ih]
    simp only [concat_exact]

def combinedAlt : MatchRelB2MirParse.Alt := fun p =>
  (combinedLayer captured MatchRelB2MirGrammarCaptured.captured MatchRelB2MirAtomCaptured.captured
    p.policy p.input (6 * (p.input.toList.length + 1))).alt p.pos

theorem combined_alt_exact : combinedAlt = MatchRelB2MirParse.parserSitesAlt := by
  rw [← MatchRelB2MirAtomRefine.atom_grammar_alt_exact]
  funext p
  unfold combinedAlt MatchRelB2MirAtomRefine.atomGrammarAlt
  rw [combined_layer_exact]

def publicParse (policy : Policy) (input : String) : Except MatchRelB2MirParse.Error RustAstAdapter.Expr :=
  match MatchRelB2MirCaptured.captured.inner combinedAlt policy input with
  | .ok x => .ok x.expr
  | .error f => .error (MatchRelB2MirCaptured.captured.withDefaultHint (MatchRelB2MirWire.nativeError f))

theorem combined_wire_exact (p : Policy) (input : String) : publicParse p input = MatchRelB2MirWire.parse p input := by
  have same : combinedAlt = MatchRelB2MirAtomRefine.atomGrammarAlt :=
    combined_alt_exact.trans MatchRelB2MirAtomRefine.atom_grammar_alt_exact.symm
  rw [publicParse, MatchRelB2MirWire.parse, same]
  rfl

def bracePair (result : Result Bounds) : Option (Nat × Option Nat) :=
  result.toOption.map fun b => (b.lo, b.hi)

def braceError (result : Result Bounds) : Option RegexSourceLanguage.ErrorCategory :=
  match result with
  | .ok _ => none
  | .error f => some (MatchCLI.severity f.report)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem counted_controls :
    captured.number MatchRelB2MirParseRefine.ascii "12a" 0 = .ok (some 12, 2) ∧
    numberRadixChanged.number MatchRelB2MirParseRefine.ascii "12a" 0 = .ok (some 11, 2) ∧
    seedChanged.number MatchRelB2MirParseRefine.ascii "2a" 0 = .ok (some 12, 1) ∧
    bracePair (captured.braces MatchRelB2MirParseRefine.ascii "{2,3}" 0) = some (2, some 3) ∧
    bracePair (commaChanged.braces MatchRelB2MirParseRefine.ascii "{2;3}" 0) = some (2, some 3) ∧
    braceError (commaChanged.braces MatchRelB2MirParseRefine.ascii "{2,3}" 0) = some .syntax ∧
    braceError (captured.braces MatchRelB2MirParseRefine.ascii "{3,2}" 0) = some .syntax ∧
    braceError (captured.braces MatchRelB2MirParseRefine.ascii "{17}" 0) = some .unsupported ∧
    braceError (captured.braces MatchRelB2MirParseRefine.ascii "{17,}" 0) = some .unsupported := by
  cbv


end RegexRel.MatchRelB2MirCountRefine
