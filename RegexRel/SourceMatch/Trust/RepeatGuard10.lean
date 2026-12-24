module

public import RegexRel.SourceMatch.Trust.GuardMir
public import RegexRel.MatchRelB2MirCount

/-! The normal-return repeat-limit subgraph of `parse_braced_quantifier`.
At bb49 the closing brace has been consumed, the lower bound is in _6 and
the optional upper bound is in _20. The decoder follows those operands
and the load of `Parser.config.max_repeat` into the comparisons and reads
each switch's case labels and targets. The diagnostic and success tails
use the usual formatting, span, and checked cursor increment contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RepeatGuard10

open PublicPin (Block Body)
open RegexSourceLanguage (Policy)
open RustAstAdapter (Span)
open RustParserRepeat (Bounds)
open ParserSites (Result bad decline)

inductive Origin where
  | lower | upper | limit
  deriving DecidableEq, Repr

inductive Comparison where
  | gt | ge | lt | le | eq | ne
  deriving DecidableEq, Repr

def Comparison.eval (op : Comparison) (left right : Nat) : Bool :=
  match op with
  | .gt => decide (right < left)
  | .ge => decide (right ≤ left)
  | .lt => decide (left < right)
  | .le => decide (left ≤ right)
  | .eq => left == right
  | .ne => left != right

def comparison : String → Option Comparison
  | "Gt" => some .gt
  | "Ge" => some .ge
  | "Lt" => some .lt
  | "Le" => some .le
  | "Eq" => some .eq
  | "Ne" => some .ne
  | _ => none

structure Switch where
  cases : List (Nat × Nat)
  default : Nat
  deriving DecidableEq, Repr

def Switch.target (s : Switch) (tag : Nat) : Nat :=
  (s.cases.lookup tag).getD s.default

structure Test where
  op : Comparison
  left : Origin
  right : Origin
  branch : Switch
  deriving DecidableEq, Repr

structure Graph where
  finite : Switch
  lower : Test
  reversed : Test
  upper : Test
  deriving DecidableEq, Repr

def canonical : Graph :=
  ⟨⟨[(1,51), (0,50)],5⟩, ⟨.gt,.lower,.limit,⟨[(0,75)],66⟩⟩,
    ⟨.lt,.upper,.lower,⟨[(0,56)],52⟩⟩, ⟨.gt,.upper,.limit,⟨[(0,75)],57⟩⟩⟩

def enclosed (line lead stop : String) : Option String := do
  let ["", tail] := line.splitOn lead | none
  let [middle, ""] := tail.splitOn stop | none
  return middle

def localNumber (name : String) : Option Nat := do
  let ["", digits] := name.splitOn "_" | none
  digits.toNat?

def assignment (line : String) : Option (Nat × String) := do
  let [lhs, rhs] := line.splitOn " = " | none
  return (← localNumber lhs, rhs)

def temporary (reg : Nat) : Bool :=
  ![0, 1, 2, 6, 20, 49, 75].contains reg

def operand (sources : List (Nat × Origin)) (text : String) : Option Origin := do
  let [mode, name] := text.splitOn " " | none
  let source ← sources.lookup (← localNumber name)
  guard (mode == "copy" || (mode == "move" && decide (source = .limit)))
  return source

def readSwitch (term : String) (source : Nat) : Option Switch := do
  let labels ← enclosed term ("switchInt(move _" ++ toString source ++ ") -> [") "];"
  let [arms, fallback] := labels.splitOn ", otherwise: bb" | none
  let cases ← (arms.splitOn ", ").mapM fun arm => do
    let [tag, target] := arm.splitOn ": bb" | none
    return (← tag.toNat?, ← target.toNat?)
  return ⟨cases, ← fallback.toNat?⟩

def readFinite (block : Block) : Option Switch := do
  let [line] := block.statements | none
  let (dest, value) ← assignment line
  guard (temporary dest && value == "discriminant(_20);")
  readSwitch block.terminator dest

/-- Track both register definitions in the configuration load. The two
field-3 projections refer to different records, Parser and Config. -/
def limitRegister (reference load : String) : Option Nat := do
  let (pointer, ref) ← assignment reference
  guard (temporary pointer && ref == "no_retag copy ((*_1).3: &config::Config);")
  let (dest, expr) ← assignment load
  guard (temporary dest && expr == "copy ((*_" ++ toString pointer ++ ").3: usize);")
  return dest

def upperRegister (line : String) : Option Nat := do
  let (dest, expr) ← assignment line
  guard (expr == "copy ((_20 as Some).0: usize);")
  return dest

def readTest (line term : String) (sources : List (Nat × Origin)) : Option Test := do
  let (dest, expression) ← assignment line
  guard (temporary dest)
  let [name, args] := expression.splitOn "(" | none
  let [arguments, ""] := args.splitOn ");" | none
  let [left, right] := arguments.splitOn ", " | none
  let lhs ← operand sources left
  let rhs ← operand sources right
  return ⟨← comparison name, lhs, rhs, ← readSwitch term dest⟩

def outcomes (body : Body) : Bool :=
  let audited := fun (label : Nat) (expected : List (List String × String)) =>
    (((body.blocks.drop label).take expected.length).map
      (fun b => (b.statements,b.terminator))) == expected
  -- Each tail reaches the common return with its checked Result assignment.
  audited 52 [
    ([r###"_80 = AddWithOverflow(copy _49, const 1_usize);"###], r###"assert(!move (_80.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb53, unwind unreachable];"###),
    ([r###"_79 = move (_80.0: usize);"###], r###"_78 = Span::new(copy _2, move _79) -> [return: bb54, unwind unreachable];"###),
    ([], r###"_77 = FrontendError::syntax::<&str>(const "repetition upper bound is smaller than lower bound", move _78) -> [return: bb55, unwind unreachable];"###),
    ([r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _77);"###], r###"goto -> bb77;"###)]
  &&
  audited 57 [
    ([r###"_125 = no_retag copy ((*_1).3: &config::Config);"###, r###"_88 = &((*_125).3: usize);"###, r###"_89 = &_75;"###, r###"_87 = (move _88, move _89);"###, r###"_126 = no_retag copy (_87.1: &usize);"###], r###"_91 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _126) -> [return: bb58, unwind unreachable];"###),
    ([r###"_127 = no_retag copy (_87.0: &usize);"###], r###"_92 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _127) -> [return: bb59, unwind unreachable];"###),
    ([r###"_90 = [move _91, move _92];"###, r###"_93 = const b"\x17repetition upper bound \xc0\x1f exceeds configured max_repeat \xc0\x00";"###, r###"_94 = &_90;"###], r###"_86 = Arguments::<'_>::new::<59, 2>(move _93, copy _94) -> [return: bb60, unwind unreachable];"###),
    ([], r###"_85 = format(move _86) -> [return: bb61, unwind unreachable];"###),
    ([], r###"_84 = must_use::<std::string::String>(move _85) -> [return: bb62, unwind unreachable];"###),
    ([r###"_97 = AddWithOverflow(copy _49, const 1_usize);"###], r###"assert(!move (_97.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb63, unwind unreachable];"###),
    ([r###"_96 = move (_97.0: usize);"###], r###"_95 = Span::new(copy _2, move _96) -> [return: bb64, unwind unreachable];"###),
    ([], r###"_83 = FrontendError::unsupported::<std::string::String>(move _84, move _95) -> [return: bb65, unwind unreachable];"###),
    ([r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _83);"###], r###"goto -> bb77;"###),
    ([r###"_128 = no_retag copy ((*_1).3: &config::Config);"###, r###"_105 = &((*_128).3: usize);"###, r###"_106 = &_6;"###, r###"_104 = (move _105, move _106);"###, r###"_129 = no_retag copy (_104.1: &usize);"###], r###"_108 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _129) -> [return: bb67, unwind unreachable];"###),
    ([r###"_130 = no_retag copy (_104.0: &usize);"###], r###"_109 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _130) -> [return: bb68, unwind unreachable];"###),
    ([r###"_107 = [move _108, move _109];"###, r###"_110 = const b"\x17repetition lower bound \xc0\x1f exceeds configured max_repeat \xc0\x00";"###, r###"_111 = &_107;"###], r###"_103 = Arguments::<'_>::new::<59, 2>(move _110, copy _111) -> [return: bb69, unwind unreachable];"###),
    ([], r###"_102 = format(move _103) -> [return: bb70, unwind unreachable];"###),
    ([], r###"_101 = must_use::<std::string::String>(move _102) -> [return: bb71, unwind unreachable];"###),
    ([r###"_114 = AddWithOverflow(copy _49, const 1_usize);"###], r###"assert(!move (_114.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb72, unwind unreachable];"###),
    ([r###"_113 = move (_114.0: usize);"###], r###"_112 = Span::new(copy _2, move _113) -> [return: bb73, unwind unreachable];"###),
    ([], r###"_100 = FrontendError::unsupported::<std::string::String>(move _101, move _112) -> [return: bb74, unwind unreachable];"###),
    ([r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Err(move _100);"###], r###"goto -> bb77;"###),
    ([r###"_116 = copy _20;"###, r###"_118 = AddWithOverflow(copy _49, const 1_usize);"###], r###"assert(!move (_118.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _49, const 1_usize) -> [success: bb76, unwind unreachable];"###),
    ([r###"_117 = move (_118.0: usize);"###, r###"_115 = (copy _6, move _116, move _117);"###, r###"_0 = Result::<(usize, std::option::Option<usize>, usize), FrontendError>::Ok(move _115);"###], r###"goto -> bb77;"###),
    ([], r###"return;"###)]

/-- Decode the branches independently of the artifact identity, so a
regenerated body can be checked before it is admitted as a release pin. -/
def readGraph (body : Body) : Option Graph := do
  let signature :=
    "fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_braced_quantifier(_1: &mut Parser<'_>) -> Result<(usize, std::option::Option<usize>, usize), FrontendError> {"
  guard (body.signature == signature && body.occurrences == 1)
  let dispatch ← body.blocks[49]?
  let lower ← body.blocks[50]?
  let reversed ← body.blocks[51]?
  let upper ← body.blocks[56]?
  let [lowerPtr, lowerLoad, lowerTest] := lower.statements | none
  let [upperRead, reversedTest] := reversed.statements | none
  let [upperPtr, upperLoad, upperTest] := upper.statements | none
  let lowerCap ← limitRegister lowerPtr lowerLoad
  let upperCap ← limitRegister upperPtr upperLoad
  let high ← upperRegister upperRead
  guard (high == 75 && outcomes body)
  return ⟨← readFinite dispatch,
    ← readTest lowerTest lower.terminator [(lowerCap,.limit), (6,.lower)],
    ← readTest reversedTest reversed.terminator [(high,.upper), (6,.lower)],
    ← readTest upperTest upper.terminator [(upperCap,.limit), (high,.upper)]⟩

def start : Nat := 55151

def decodeBodies (bodies : List Body) : Option Graph := do
  let body ← bodies.find? (·.first == start)
  let graph ← readGraph body
  if graph = canonical then some graph else none

theorem decodeBodies_iff {bodies : List Body} {g : Graph} :
    decodeBodies bodies = some g ↔
      ∃ b, bodies.find? (·.first == start) = some b ∧ readGraph b = some g ∧ g = canonical := by
  simp only [decodeBodies, Bind.bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨b, found, q, read, accepted⟩
    split at accepted
    · rename_i eq
      cases accepted
      exact ⟨b, found, read, eq⟩
    · contradiction
  · rintro ⟨b, found, read, eq⟩
    exact ⟨b, found, g, read, by simp [eq]⟩

structure Program (rows : List String) where
  graph : Graph
  image : GuardMir.check rows [start] = true
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some graph

def decode (rows : List String) : Option (Program rows) :=
  if image : GuardMir.check rows [start] = true then
    match read : decodeBodies Fix04.PublicPin.pinBodies with
    | some g => some ⟨g, image, read⟩
    | none => none
  else none

theorem Program.selected {rows : List String} (p : Program rows) :
    ∃ b, Fix04.PublicPin.pinBodies.find? (·.first == start) = some b ∧
      PublicPin.Bound b rows ∧ readGraph b = some p.graph := by
  obtain ⟨b, found, bound⟩ := GuardMir.selected (first := start) p.image (by simp)
  obtain ⟨candidate, selected, graph, _⟩ := decodeBodies_iff.mp p.decoded
  have same : b = candidate := Option.some.inj (found.symm.trans selected)
  exact ⟨b, found, bound, same.symm ▸ graph⟩

theorem Program.code {rows : List String} (p : Program rows) :
    ∃ b, b.codeAt rows = b.program ∧ readGraph b = some p.graph := by
  obtain ⟨b, _, bound, graph⟩ := p.selected
  exact ⟨b, bound.code, graph⟩

def Origin.read (origin : Origin) (limit lo : Nat) (hi : Option Nat) : Option Nat :=
  match origin with
  | .lower => some lo
  | .upper => hi
  | .limit => some limit

def Test.target (test : Test) (limit lo : Nat) (hi : Option Nat) : Option Nat := do
  let left ← test.left.read limit lo hi
  let right ← test.right.read limit lo hi
  return test.branch.target (if test.op.eval left right then 1 else 0)

inductive Outcome where
  | success | reversed | upperLimit | lowerLimit
  deriving DecidableEq, Repr

def Graph.walk (g : Graph) (limit lo : Nat) (hi : Option Nat) :
    Nat → Nat → Option Outcome
  | 0, _ => none
  | fuel + 1, label =>
    let step := g.walk limit lo hi fuel
    let branch := fun test => (test.target limit lo hi).bind step
    match label with
    | 49 => step (g.finite.target (if hi.isSome then 1 else 0))
    | 50 => branch g.lower
    | 51 => branch g.reversed
    | 52 => some .reversed
    | 56 => branch g.upper
    | 57 => some .upperLimit
    | 66 => some .lowerLimit
    | 75 => some .success
    | _ => none

def Graph.enforce (g : Graph) (p : Policy) (span : Span) (j lo : Nat) (hi : Option Nat) :
    Option (Result Bounds) :=
  (g.walk p.maxRepeat lo hi 4 49).map fun
    | .success => .ok ⟨lo,hi,j+1,true⟩
    | .reversed => .error (bad .reversedCount span "repetition upper bound is smaller than lower bound")
    | .upperLimit => .error (decline .repeatLimit span (MatchCLI.limitText p.maxRepeat lo hi))
    | .lowerLimit => .error (decline .repeatLimit span (MatchCLI.limitText p.maxRepeat lo none))

theorem enforce_canonical (p : Policy) (span : Span) (j lo : Nat) (hi : Option Nat) :
    canonical.enforce p span j lo hi = some (MatchRelB2MirCount.enforced p span j lo hi) := by
  cases hi with
  | none =>
    by_cases limit : p.maxRepeat < lo
    · have within := Nat.not_le_of_lt limit
      simp [Graph.enforce, Graph.walk, canonical, Switch.target, List.lookup,
        Test.target, Comparison.eval, Origin.read, within, limit, MatchRelB2MirCount.enforced]
    · have within := Nat.le_of_not_lt limit
      simp [Graph.enforce, Graph.walk, canonical, Switch.target, List.lookup,
        Test.target, Comparison.eval, Origin.read, within, limit, MatchRelB2MirCount.enforced]
  | some hi =>
    by_cases reversed : hi < lo
    · have ordered := Nat.not_le_of_lt reversed
      simp [Graph.enforce, Graph.walk, canonical, Switch.target,
        Test.target, Comparison.eval, Origin.read, ordered, reversed, MatchRelB2MirCount.enforced]
    · have ordered := Nat.le_of_not_lt reversed
      by_cases limit : p.maxRepeat < hi
      · have within := Nat.not_le_of_lt limit
        simp [Graph.enforce, Graph.walk, canonical, Switch.target, Test.target, Comparison.eval,
          Origin.read, ordered, reversed, within, limit, MatchRelB2MirCount.enforced]
      · have within := Nat.le_of_not_lt limit
        simp [Graph.enforce, Graph.walk, canonical, Switch.target, Test.target, Comparison.eval,
          Origin.read, ordered, reversed, within, limit, MatchRelB2MirCount.enforced]

def Program.enforce {rows : List String} (cert : Program rows)
    (p : Policy) (span : Span) (j lo : Nat) (hi : Option Nat) : Option (Result Bounds) :=
  cert.graph.enforce p span j lo hi

theorem Program.enforce_eq {rows : List String} (cert : Program rows)
    (p : Policy) (span : Span) (j lo : Nat) (hi : Option Nat) :
    cert.enforce p span j lo hi = some (MatchRelB2MirCount.enforced p span j lo hi) := by
  obtain ⟨_, _, _, canonicalGraph⟩ := decodeBodies_iff.mp cert.decoded
  rw [Program.enforce, canonicalGraph]
  exact enforce_canonical p span j lo hi

/-- The graph interpreted by the limit theorem comes from the body whose
serialized instructions are present in the supplied artifact. -/
theorem Program.correspondence {rows : List String} (cert : Program rows) :
    ∃ b, PublicPin.Bound b rows ∧ readGraph b = some cert.graph ∧
      ∀ (p : Policy) (span : Span) (j lo : Nat) (hi : Option Nat),
        cert.graph.enforce p span j lo hi = some (MatchRelB2MirCount.enforced p span j lo hi) := by
  obtain ⟨b, _, bound, graph⟩ := cert.selected
  exact ⟨b, bound, graph, cert.enforce_eq⟩

end RegexRel.SourceMatch.Trust.RepeatGuard10
