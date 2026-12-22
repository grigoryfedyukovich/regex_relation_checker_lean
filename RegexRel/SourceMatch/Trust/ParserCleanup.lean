module

public import RegexRel.SourceMatch.Trust.DecodedMatch

/-! The normal-return ownership projection of parse_inner. Recursive grammar
and anchor checks are the decoded services already used by the Match parser.
This projection executes the three distinct exit paths and checks which values
are still owned when each destructor is called. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserCleanup

open Artifact (rows)
open PublicPin (pin53732)
open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open RustNfaArena (Resources)
open MatchRelG3Lift (Wire)
open RustParserAnchors (eraseAnchors)

structure Drop where
  localId : Nat
  next : Nat
  deriving DecidableEq, Repr

structure Program where
  success : Drop
  expression : Drop
  cursor : Drop
  deriving DecidableEq, Repr

def canonical : Program := ⟨⟨3,24⟩,⟨4,23⟩,⟨3,24⟩⟩

def readDrop (bs : List PublicPin.Block) (pc : Nat) : Option Drop := do
  let b ← bs[pc]?
  let .drop reg next ← decodeDrop b.terminator | none
  return ⟨reg,next⟩

def candidate (mir : String) : Option Program := do
  let code ← stripSuffix "\n}\n" (pin53732.codeAt (rows mir))
  let bs ← ((code.splitOn "\n\n").zipIdx).mapM fun (raw, pc) => MatchExecution.readBlock raw pc
  let success ← readDrop bs 20
  let expression ← readDrop bs 22
  let cursor ← readDrop bs 23
  guard ((← bs[20]?).statements ==
    ["_35 = move _4;", "_0 = Result::<Expr, FrontendError>::Ok(move _35);"])
  return ⟨success,expression,cursor⟩

def decode (mir : String) : Option Program := do
  let p ← candidate mir
  if pin53732.check (rows mir) && decide (p = canonical) then some p else none

theorem decode_exact {mir : String} {p : Program} (ok : decode mir = some p) :
    PublicPin.Bound pin53732 (rows mir) ∧ candidate mir = some p ∧ p = canonical := by
  obtain ⟨q, read, checked⟩ := Option.bind_eq_some_iff.mp ok
  split at checked
  · rename_i accepted
    cases checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact ⟨PublicPin.Body.check_iff.mp accepted.1, read, accepted.2⟩
  · contradiction

structure Frame (Cursor Tree : Type) where
  cursor : Option Cursor
  expression : Option Tree
  drops : List (Nat × Nat) := []

/-- Moves and drops both remove access to the original local. A move into the
return place is distinguished from a destructor event. -/
def Frame.moveExpression (s : Frame C T) : Option (T × Frame C T) :=
  s.expression.map fun t => (t, {s with expression := none})

def Frame.dropAt (s : Frame C T) (pc : Nat) (drop : Drop) : Option (Frame C T) :=
  match drop.localId with
  | 3 => s.cursor.map fun _ => {s with cursor := none, drops := s.drops ++ [(pc,3)]}
  | 4 => s.expression.map fun _ => {s with expression := none, drops := s.drops ++ [(pc,4)]}
  | _ => none

structure Result (Tree : Type) where
  output : Except FrontendError Tree
  drops : List (Nat × Nat)

def Frame.finish (s : Frame C T) (pc : Nat) (out : Except FrontendError T) : Option (Result T) :=
  if pc == 24 && s.cursor.isNone && s.expression.isNone then some ⟨out,s.drops⟩ else none

def close (p : Program) (s : Frame C T) (pc : Nat) (out : Except FrontendError T) :
    Option (Result T) := do
  match pc with
  | 20 =>
    let (tree, after) ← s.moveExpression
    let after ← after.dropAt 20 p.success
    after.finish p.success.next (.ok tree)
  | 22 =>
    let after ← s.dropAt 22 p.expression
    guard (p.expression.next == 23)
    let after ← after.dropAt 23 p.cursor
    after.finish p.cursor.next out
  | 23 =>
    let after ← s.dropAt 23 p.cursor
    after.finish p.cursor.next out
  | _ => none

theorem success (cursor : C) (tree : T) (ignored : Except FrontendError T) :
    close canonical ⟨some cursor,some tree,[]⟩ 20 ignored = some ⟨.ok tree,[(20,3)]⟩ := rfl

theorem grammar_failure (cursor : C) (error : FrontendError) :
    close canonical (T := T) ⟨some cursor,none,[]⟩ 23 (.error error) =
      some ⟨.error error,[(23,3)]⟩ := rfl

theorem parsed_failure (cursor : C) (tree : T) (error : FrontendError) :
    close canonical ⟨some cursor,some tree,[]⟩ 22 (.error error) =
      some ⟨.error error,[(22,4),(23,3)]⟩ := rfl

theorem move_disables_drop (cursor : C) (tree : T) :
    (do let (_,after) ← (⟨some cursor, some tree, []⟩ : Frame C T).moveExpression
        after.dropAt 20 ⟨4,24⟩) = none := rfl

theorem cursor_cannot_drop_twice (cursor : C) (tree : T) :
    (do let after ← (⟨some cursor, some tree, []⟩ : Frame C T).dropAt 22 ⟨3,23⟩
        after.dropAt 23 ⟨3,24⟩) = none := rfl

def inner (p : Program) (im : ShorthandRoute.Image mir) (a : MatchRelB2MirEndpoint.Address)
    (policy : RegexSourceLanguage.Policy) (s : ClassRoute.Ready) : Option (Result Parsed) := do
  let parser := im.esc.cls.cursor.lexical.parser.base
  match ShorthandRoute.recurse im a policy s with
  | .error e =>
    guard (Parser.branchTarget parser.parser.grammar "1" == some 6)
    close p ⟨some s,none,[]⟩ 23 (.error e)
  | .ok (tree,pos) =>
    guard (Parser.branchTarget parser.parser.grammar "0" == some 5)
    let trailing ← CursorRoute.peek im.esc.cls.cursor.program {s.state with pos}
    let frame : Frame ClassRoute.Ready Parsed := ⟨some s,some tree,[]⟩
    match Parser.branchTarget parser.parser.trailing (if trailing.isSome then "1" else "0") with
    | some 8 =>
      let entry ← trailing
      let error ← Parser.trailingError entry
      close p frame 22 (.error error)
    | some 17 =>
      match RecursiveParser.Anchors.run parser.boundary tree with
      | .ok () =>
        guard (Parser.branchTarget parser.parser.anchors "0" == some 20)
        close p frame 20 (.ok tree)
      | .error e =>
        guard (Parser.branchTarget parser.parser.anchors "1" == some 21)
        close p frame 22 (.error e)
    | _ => none

theorem inner_exact (im : ShorthandRoute.Image mir) (a : MatchRelB2MirEndpoint.Address)
    (policy : RegexSourceLanguage.Policy) (s : ClassRoute.Ready) :
    (inner canonical im a policy s).map Result.output = ShorthandRoute.inner im a policy s := by
  unfold inner ShorthandRoute.inner
  cases grammar : ShorthandRoute.recurse im a policy s with
  | error e =>
    by_cases test : Parser.branchTarget im.esc.cls.cursor.lexical.parser.base.parser.grammar "1" = some 6 <;>
      simp [test, guard, grammar_failure, Option.bind]
  | ok pair =>
    rcases pair with ⟨tree,pos⟩
    by_cases test : Parser.branchTarget im.esc.cls.cursor.lexical.parser.base.parser.grammar "0" = some 5
    · simp only [test, beq_self_eq_true, guard, ↓reduceIte]
      cases read : CursorRoute.peek im.esc.cls.cursor.program {s.state with pos := pos} with
      | none => rfl
      | some trailing =>
        simp only [Bind.bind, Option.bind_some, Pure.pure]
        generalize Parser.branchTarget im.esc.cls.cursor.lexical.parser.base.parser.trailing
          (if trailing.isSome then "1" else "0") = target
        cases target with
        | none => rfl
        | some target =>
          by_cases h8 : target = 8
          · subst target
            cases trailing with
            | none => rfl
            | some entry =>
              cases bad : Parser.trailingError entry <;> simp [bad, Option.bind, parsed_failure]
          · by_cases h17 : target = 17
            · subst target
              simp only
              unfold Parser.finishAnchors
              cases checked : RecursiveParser.Anchors.run im.esc.cls.cursor.lexical.parser.base.boundary tree with
              | ok u =>
                cases u
                by_cases found : Parser.branchTarget im.esc.cls.cursor.lexical.parser.base.parser.anchors "0" = some 20 <;>
                  simp [found, Option.bind, success]
              | error e =>
                by_cases found : Parser.branchTarget im.esc.cls.cursor.lexical.parser.base.parser.anchors "1" = some 21 <;>
                  simp [found, Option.bind, parsed_failure]
            · split <;> split <;> simp_all
    · simp [test,guard,Option.bind]

def parse (p : Program) (im : ShorthandRoute.Image mir) (cfg : NativeConfig) (input : String) :
    Option (Result Parsed) := do
  if width : input.utf8ByteSize < 2^64 then
    let got ← inner p im MatchRelB2MirEndpoint.defaultAddress cfg.policy (ClassRoute.boot im.esc.cls input width)
    match got.output with
    | .ok _ => return got
    | .error e =>
      let e' ← Parser.defaulted im.esc.cls.cursor.lexical.parser.base.parser e
      return {got with output := .error e'}
  else none

theorem parse_exact {p : Program} (ok : decode mir = some p)
    (im : ShorthandRoute.Image mir) (cfg : NativeConfig) (input : String) :
    (parse p im cfg input).map Result.output = ShorthandRoute.parse im cfg input := by
  rw [(decode_exact ok).2.2]
  unfold parse ShorthandRoute.parse
  by_cases room : input.utf8ByteSize < 2^64
  · rw [dite_eq_left room,dite_eq_left room,← inner_exact]
    generalize inner canonical im MatchRelB2MirEndpoint.defaultAddress cfg.policy (ClassRoute.boot im.esc.cls input room) = actual
    cases actual with
    | none => rfl
    | some got =>
      cases got with
      | mk out ds =>
        cases out with
        | ok => rfl
        | error e =>
          cases hint : Parser.defaulted im.esc.cls.cursor.lexical.parser.base.parser e <;>
            simp [hint, Option.bind, Bind.bind]
  · rw [dite_eq_right room,dite_eq_right room]
    rfl

structure Certificate (files : PublicPin.Files) where
  base : DecodedMatch.Certificate files
  cleanup : Program
  checked : decode base.base.prior.base.shared.outer.core.exec.base.report.text = some cleanup

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← DecodedMatch.certify files
  match checked : decode base.base.prior.base.shared.outer.core.exec.base.report.text with
  | none => none
  | some cleanup => return ⟨base,cleanup,checked⟩

/-- Use the surviving expression from the return place as the compiler input. -/
def prepare {files : PublicPin.Files} (c : Certificate files) (rs : Resources)
    (cfg : NativeConfig) (pattern : String) : Option MatchPipeline.Prepared := do
  let root ← parse c.cleanup (DecodedMatch.parser c.base) cfg pattern
  match root.output with
  | .error e => return .error e
  | .ok tree =>
    let g ← ConstructorRoute.fromExpr c.base.base.nodes c.base.base.prior.base.shared.compiler
      c.base.base.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (eraseAnchors tree.expr)
    return .ok (tree,g)

theorem prepare_exact {files : PublicPin.Files} (c : Certificate files) (rs : Resources)
    (cfg : NativeConfig) (pattern : String) :
    prepare c rs cfg pattern = DecodedMatch.prepare c.base rs cfg pattern := by
  unfold prepare DecodedMatch.prepare
  rw [← parse_exact c.checked]
  cases parse c.cleanup (DecodedMatch.parser c.base) cfg pattern <;> rfl

def execute {files : PublicPin.Files} (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (SharedRoute.consume (prepare c rs cfg pattern) fun g =>
    DecodedMatch.analyzePrepared c.base rs time cfg g input).bind (MatchRoute.finish time cfg pattern input)

theorem execute_exact {files : PublicPin.Files} (c : Certificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String) :
    execute c rs time cfg pattern input = DecodedMatch.execute c.base rs time cfg pattern input := by
  simp only [execute, DecodedMatch.execute, prepare_exact]

theorem public_eq {files : PublicPin.Files} (c : Certificate files)
    (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input :=
  (execute_exact c rs time cfg pattern input).trans (DecodedMatch.public_eq c.base domain)

end RegexRel.SourceMatch.Trust.ParserCleanup
