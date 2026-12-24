module

public import RegexRel.SourceMatch.Trust.NestMir10
public import RegexRel.MatchRelA4Unsupported

/-! The outer parser branches on the result of the nesting scan before calling
`parse_inner`. The inner-parser result and its default-hint mapping use the
existing parser boundary. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestEntry10

open RegexRel.SourceMatch.PublicPin (Block)
open MatchRelA4Unsupported (FrontendError withDefault pinnedFrontend)
open NestMir10

inductive Op where
  | scan (next : Nat)
  | mapScan (next : Nat)
  | branch (next : Nat)
  | switchResult (arms : Arms)
  | unreachable
  | parseInner (next : Nat)
  | residual (next : Nat)
  | mapInner (next : Nat)
  | ret
  deriving DecidableEq, Repr

def decode (b : Block) : Option Op :=
  let t := b.terminator
  match b.statements with
  | [] =>
    (.scan <$> invoke t "_5 = check_group_depth(copy _1)") <|>
    (.mapScan <$> invoke t "_4 = Result::<(), FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>(move _5, FrontendError::with_default_hint)") <|>
    (.branch <$> invoke t "_3 = <Result<(), FrontendError> as Try>::branch(move _4)") <|>
    (if t == "unreachable;" then some .unreachable else none) <|>
    (.parseInner <$> invoke t "_8 = parse_inner(copy _1, copy _2)") <|>
    (.mapInner <$> invoke t "_0 = Result::<Expr, FrontendError>::map_err::<FrontendError, fn(FrontendError) -> FrontendError {FrontendError::with_default_hint}>(move _8, FrontendError::with_default_hint)") <|>
    (if t == "return;" then some .ret else none)
  | ["_6 = discriminant(_3);"] => .switchResult <$> switch t "_6"
  | ["_7 = move ((_3 as Break).0: std::result::Result<!, parser::FrontendError>);"] =>
    .residual <$> invoke t "_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _7)"
  | _ => none

def proved : List Op := [
  .scan 1,
  .mapScan 2,
  .branch 3,
  .switchResult ⟨[(0, 5), (1, 6)], 4⟩,
  .unreachable,
  .parseInner 7,
  .residual 8,
  .mapInner 8,
  .ret]

structure Regs (α ε : Type) where
  scanned : Option (Except FrontendError Unit) := none
  mapped : Option (Except FrontendError Unit) := none
  control : Option (Except FrontendError Unit) := none
  inner : Option (Except ε α) := none
  result : Option (Except FrontendError α) := none

def variant : Except FrontendError Unit → Nat
  | .ok () => 0
  | .error _ => 1

def trace (code : List Op) (scan : Unit → Option (Except FrontendError Unit))
    (inner : Unit → Except ε α) (diagnostic : ε → FrontendError) :
    Nat → Nat → Regs α ε → Option (Except FrontendError α)
  | 0, _, _ => none
  | fuel + 1, label, r => do
    match ← code[label]? with
    | .scan next =>
      trace code scan inner diagnostic fuel next {r with scanned := scan ()}
    | .mapScan next => do
      let scanned ← r.scanned
      trace code scan inner diagnostic fuel next {r with mapped := some (scanned.mapError
        (withDefault pinnedFrontend))}
    | .branch next =>
      trace code scan inner diagnostic fuel next {r with control := r.mapped}
    | .switchResult arms => do
      let control ← r.control
      trace code scan inner diagnostic fuel (arms.dest (variant control)) r
    | .unreachable => none
    | .parseInner next =>
      trace code scan inner diagnostic fuel next {r with inner := some (inner ())}
    | .residual next => do
      let some (.error error) := r.control | none
      trace code scan inner diagnostic fuel next {r with result := some (.error error)}
    | .mapInner next => do
      let parsed ← r.inner
      trace code scan inner diagnostic fuel next {r with result := some (parsed.mapError diagnostic)}
    | .ret => r.result

def run (code : List Op) (scan : Unit → Option (Except FrontendError Unit))
    (inner : Unit → Except ε α) (diagnostic : ε → FrontendError) : Option (Except FrontendError α) :=
  trace code scan inner diagnostic code.length 0 {}

theorem run_eq (scanned : Except FrontendError Unit) (inner : Unit → Except ε α) (diagnostic : ε → FrontendError) :
    run proved (fun () => some scanned) inner diagnostic = some
      (match scanned with
      | .error e => .error (withDefault pinnedFrontend e)
      | .ok () => (inner ()).mapError diagnostic) := by
  cases scanned with
  | ok u => cases u; rfl
  | error _ => rfl

end RegexRel.SourceMatch.Trust.NestEntry10
