module
public import RegexRel.SourceMatch.Parse
public import RegexRel.RelationModel.Endpoint
public import RegexRel.MatchConfig
public import RegexRel.SourceRelation.Checked.ClockSites

/-! The temporary R4 premise, including a separate outcome when parsing
does not produce a tree. This is the logical boundary before the compiled
tests and their refusal order are proved in G1–G5. -/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax)
open RustParserRecursive (Parsed)

namespace Nesting

inductive ClassPosition
  | outside | opened | negated | inside

/-- Track a leading caret and a literal leading close bracket in a class.
An escaped scalar consumes no delimiter. -/
def deepest (text : String) : Nat := Id.run do
  let mut position : ClassPosition := .outside
  let mut escaped := false
  let mut depth := 0
  let mut top := 0
  for ch in text.toList do
    if escaped then
      escaped := false
      continue
    escaped := ch == '\\'
    match position, ch with
    | .outside, '[' => position := .opened
    | .outside, '(' =>
      depth := depth + 1
      top := max top depth
    | .outside, ')' => depth := depth - 1
    | .outside, _ => pure ()
    | .opened, '^' => position := .negated
    | .inside, ']' => position := .outside
    | _, _ => position := .inside
  return top

end Nesting

structure Guarded (cfg : NativeConfig) (text : String) (tree : Parsed) (buildMs : Nat) : Prop where
  depth : Nesting.deepest text ≤ 128
  size : RustNfaCompile.stateCost wordMax tree.expr ≤ cfg.cap.toNat
  time : buildMs < cfg.deadline.toNat

namespace Guarded

def texts : RelationModel.Request → List String
  | .empty t => [t]
  | .pair _ l r => [l,r]

/-- Arithmetic for one poll. The public report keeps the configured
deadline. Only the comparison in the worker spends the build charge. -/
def Budget (limit used : Nat) : Prop :=
  0 < limit - used ∧
  ∀ elapsed : Nat, (elapsed < limit - used ↔ elapsed + used < limit) ∧
    (limit - used ≤ elapsed ↔ limit ≤ elapsed + used)

theorem budget {limit used : Nat} (ok : used < limit) : Budget limit used := by
  refine ⟨by omega, fun e => ?_⟩
  omega

/-- A failed parse has no graph and spends no build time. -/
def Inputs (cfg : NativeConfig) (xs : List String) (ms : Nat) : Prop :=
  ∀ t ∈ xs, Nesting.deepest t ≤ 128 ∧ ∀ tree, Parse.run cfg t = .ok tree → Guarded cfg t tree ms

def Cleared (cfg : NativeConfig) (xs : List String) (ms : Nat) : Prop :=
  ∀ t ∈ xs, decide (Nesting.deepest t ≤ 128) = true ∧
    ∀ tree, Parse.run cfg t = .ok tree →
      decide (RustNfaCompile.stateCost wordMax tree.expr ≤ cfg.cap.toNat) = true ∧
      Budget cfg.deadline.toNat ms

theorem cleared {cfg xs ms} (h : Inputs cfg xs ms) : Cleared cfg xs ms := by
  intro t mem
  obtain ⟨depth,success⟩ := h t mem
  refine ⟨decide_eq_true depth,fun tree parsed => ?_⟩
  have g := success tree parsed
  exact ⟨decide_eq_true g.size,budget g.time⟩

/-- Logical counterpart for the two model theorems, whose natural-number
parameters need not fit in a native configuration. -/
def Model (p : RegexSourceLanguage.Policy) (xs : List String) (cap deadline ms : Nat) : Prop :=
  ∀ t ∈ xs, Nesting.deepest t ≤ 128 ∧ ∀ tree, ParserSites.parse p t = .ok tree →
    RustNfaCompile.stateCost p.wordMax tree.expr ≤ cap ∧ ms < deadline

theorem model {p xs cap deadline ms} (h : Model p xs cap deadline ms) :
    ∀ t ∈ xs, decide (Nesting.deepest t ≤ 128) = true ∧
      ∀ tree, ParserSites.parse p t = .ok tree →
        decide (RustNfaCompile.stateCost p.wordMax tree.expr ≤ cap) = true ∧ Budget deadline ms := by
  intro t mem
  obtain ⟨depth,success⟩ := h t mem
  refine ⟨decide_eq_true depth,fun tree parsed => ?_⟩
  have g := success tree parsed
  exact ⟨decide_eq_true g.1,budget g.2⟩

def buildTime (raw : List SourceRelation.Checked.ClockSites.Reading) : Nat :=
  match SourceRelation.Checked.Clock.readPrefix (raw.map SourceRelation.Checked.ClockSites.Reading.event) with
  | some (head, _) => head.building.millis
  | none => 0

end Guarded
end RegexRel.SourceMatch
