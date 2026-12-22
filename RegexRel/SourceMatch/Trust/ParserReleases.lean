module

public import RegexRel.SourceMatch.Trust.ClassCleanup

/-! Execute the terminal normal-return and class replacement blocks of
the pinned parser. The frame supplies the initialized locals at the
selected entry block. The child parser, allocator, Rust destructor and
the conversion inside FromResidual retain their ordinary-return contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserReleases

open PublicPin (Body pin53732 pin54102 pin54411 pin54657 pin56131 pin57282)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)

inductive Routine where
  | inner | alternate | concat | repeat | atom | characterClass
  deriving DecidableEq, Repr

def routines : List Routine := [.inner,.alternate,.concat,.repeat,.atom,.characterClass]

def source : Routine → Body
  | .inner => pin53732
  | .alternate => pin54102
  | .concat => pin54411
  | .repeat => pin54657
  | .atom => pin56131
  | .characterClass => pin57282

def labels : Routine → List Nat
  | .inner => [6,16,20,21,22,23,24]
  | .alternate => [7,8,21,22,31,34,35,36,37,38,39]
  | .concat => [14,15,26,28,30,31,32,33,34,35]
  | .repeat => [5,8,9,23,35,52,57,58,59,60,61]
  | .atom => [6,29,34,37,49,53,56,58,60,66,68,70,71]
  | .characterClass => [14,26,32,50,55,64,66,67,68,70,71,72,73,74,75,76]

inductive Instr where
  | move (dest src : Nat)
  | breakPayload (dest src : Nat)
  | wrap (good : Bool) (src : Nat)
  | setFlag (dest : Nat) (value : Bool)
  deriving DecidableEq, Repr

inductive End where
  | go (target : Nat)
  | drop (reg target : Nat)
  | branch (flag clear live : Nat)
  | residual (src target : Nat)
  | ret
  deriving DecidableEq, Repr

structure Block where
  steps : List Instr
  tail : End
  deriving DecidableEq, Repr

abbrev Table := List (Nat × Block)
abbrev Program := List (Routine × Table)

def register (s : String) : Option Nat := do
  let id ← stripPrefix "_" s
  id.toNat?

def readInstr (s : String) : Option Instr := do
  let [lhs,rhs] := s.splitOn " = " | none
  let dest ← register lhs
  if dest = 0 then
    let (good,raw) ←
      (stripPrefix "Result::<Expr, FrontendError>::Ok(move " rhs).map (true,·) <|>
      (stripPrefix "Result::<Expr, FrontendError>::Err(move " rhs).map (false,·)
    return .wrap good (← register (← stripSuffix ");" raw))
  else if rhs == "const false;" then return .setFlag dest false
  else if rhs == "const true;" then return .setFlag dest true
  else if rhs.startsWith "move ((" then
    let [r,tail] := rhs.splitOn " as Break).0: " | none
    guard (tail == "std::result::Result<!, parser::FrontendError>);")
    return .breakPayload dest (← register (← stripPrefix "move ((" r))
  else return .move dest (← register (← stripSuffix ";" (← stripPrefix "move " rhs)))

def target (s : String) : Option Nat := do
  let n ← stripPrefix "bb" s
  n.toNat?

def readEnd (s : String) : Option End := do
  if s == "return;" then return .ret
  else if s.startsWith "goto -> " then
    return .go (← target (← stripSuffix ";" (← stripPrefix "goto -> " s)))
  else if s.startsWith "drop(" then
    let .drop r pc ← decodeDrop s | none
    return .drop r pc
  else if s.startsWith "switchInt(copy " then
    let [r,cases] := (← stripPrefix "switchInt(copy " s).splitOn ") -> [0: " | none
    let [clear,live] := (← stripSuffix "];" cases).splitOn ", otherwise: " | none
    return .branch (← register r) (← target clear) (← target live)
  else
    let raw ← stripPrefix
      "_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy " s
    let [r,pc] := raw.splitOn ") -> [return: " | none
    return .residual (← register r) (← target (← stripSuffix ", unwind unreachable];" pc))

def row (blocks : List PublicPin.Block) (n : Nat) : Option (Nat × Block) := do
  let raw ← blocks[n]?
  return (n,⟨← raw.statements.mapM readInstr,← readEnd raw.terminator⟩)

def candidate (image : List String) : Option Program :=
  routines.mapM fun routine => do
    let bs ← RecursiveCleanup.readBody image (source routine)
    return (routine,← (labels routine).mapM (row bs))

/-- Expected selected normal-return instructions, quoted as typed instructions. -/
def canonical : Program := [
  (.inner, [
    (6,⟨[.breakPayload 9 5],.residual 9 23⟩),
    (16,⟨[.wrap false 16],.go 22⟩),
    (20,⟨[.move 35 4, .wrap true 35],.drop 3 24⟩),
    (21,⟨[.breakPayload 34 30],.residual 34 22⟩),
    (22,⟨[],.drop 4 23⟩),
    (23,⟨[],.drop 3 24⟩),
    (24,⟨[],.ret⟩)]),
  (.alternate, [
    (7,⟨[.breakPayload 10 7],.residual 10 8⟩),
    (8,⟨[],.drop 6 37⟩),
    (21,⟨[.breakPayload 22 19],.residual 22 22⟩),
    (22,⟨[],.drop 4 37⟩),
    (31,⟨[.wrap true 32],.go 35⟩),
    (34,⟨[.wrap true 36],.go 35⟩),
    (35,⟨[],.branch 40 36 39⟩),
    (36,⟨[.setFlag 40 false],.go 38⟩),
    (37,⟨[.setFlag 40 false],.go 38⟩),
    (38,⟨[],.ret⟩),
    (39,⟨[],.drop 4 36⟩)]),
  (.concat, [
    (14,⟨[.breakPayload 15 12],.residual 15 15⟩),
    (15,⟨[],.drop 4 33⟩),
    (26,⟨[.wrap true 24],.go 31⟩),
    (28,⟨[.wrap true 27],.go 31⟩),
    (30,⟨[.wrap true 31],.go 31⟩),
    (31,⟨[],.branch 35 32 35⟩),
    (32,⟨[.setFlag 35 false],.go 34⟩),
    (33,⟨[.setFlag 35 false],.go 34⟩),
    (34,⟨[],.ret⟩),
    (35,⟨[],.drop 4 32⟩)]),
  (.repeat, [
    (5,⟨[.breakPayload 6 3],.residual 6 58⟩),
    (8,⟨[.setFlag 88 false, .move 8 2, .wrap true 8],.go 61⟩),
    (9,⟨[.setFlag 88 false, .move 35 2, .wrap true 35],.go 61⟩),
    (23,⟨[.breakPayload 33 30],.residual 33 61⟩),
    (35,⟨[.wrap false 41],.go 61⟩),
    (52,⟨[.wrap false 65],.go 61⟩),
    (57,⟨[.wrap true 82, .setFlag 88 false],.go 59⟩),
    (58,⟨[.setFlag 88 false],.go 59⟩),
    (59,⟨[],.ret⟩),
    (60,⟨[],.drop 2 58⟩),
    (61,⟨[],.branch 88 58 60⟩)]),
  (.atom, [
    (6,⟨[.breakPayload 9 4],.residual 9 71⟩),
    (29,⟨[.wrap false 23],.go 71⟩),
    (34,⟨[.breakPayload 32 29],.residual 32 71⟩),
    (37,⟨[.wrap false 34],.go 70⟩),
    (49,⟨[.wrap false 42],.go 70⟩),
    (53,⟨[.wrap true 56],.go 71⟩),
    (56,⟨[.wrap true 61],.go 71⟩),
    (58,⟨[.wrap true 67],.go 71⟩),
    (60,⟨[.wrap true 70],.go 71⟩),
    (66,⟨[.wrap false 73],.go 71⟩),
    (68,⟨[.wrap false 84],.go 71⟩),
    (70,⟨[],.drop 28 71⟩),
    (71,⟨[],.ret⟩)]),
  (.characterClass, [
    (14,⟨[.wrap false 11],.go 75⟩),
    (26,⟨[.wrap true 28],.go 75⟩),
    (32,⟨[.breakPayload 39 35],.residual 39 75⟩),
    (50,⟨[.breakPayload 57 54],.residual 57 74⟩),
    (55,⟨[.wrap false 69],.go 73⟩),
    (64,⟨[.wrap false 73],.go 73⟩),
    (66,⟨[],.drop 9 67⟩),
    (67,⟨[.move 9 88],.drop 91 68⟩),
    (68,⟨[],.drop 53 72⟩),
    (70,⟨[],.drop 9 71⟩),
    (71,⟨[.move 9 92],.go 72⟩),
    (72,⟨[],.drop 34 11⟩),
    (73,⟨[],.drop 53 74⟩),
    (74,⟨[],.drop 34 75⟩),
    (75,⟨[],.drop 9 76⟩),
    (76,⟨[],.ret⟩)])]

def decode (mir : String) : Option Program := do
  let image := Artifact.rows mir
  guard (routines.all (fun r => (source r).check image))
  let raw ← candidate image
  if raw = canonical then some raw else none

theorem decode_exact {mir : String} {program : Program} (h : decode mir = some program) :
    program = canonical ∧ candidate (Artifact.rows mir) = some program ∧
      ∀ r ∈ routines, PublicPin.Bound (source r) (Artifact.rows mir) := by
  obtain ⟨_,pinned,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨raw,read,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i selected
    cases h
    exact ⟨selected,read,fun r m => PublicPin.Body.check_iff.mp
      (List.all_eq_true.mp (by simpa [guard] using pinned) r m)⟩
  · contradiction

open RustAstAdapter (Expr Span)

inductive Kind where
  | cursor | tree | vector | allocation | classSet | classAtom | error | broken
  deriving DecidableEq

/-- Types of the non-flag locals read or written by the selected blocks. -/
def localKind : Routine → Nat → Option Kind
  | .inner, 3 => some .cursor
  | .inner, 4 | .inner, 35 => some .tree
  | .inner, 5 | .inner, 30 => some .broken
  | .inner, 16 => some .error
  | .alternate, 4 | .concat, 4 => some .vector
  | .alternate, 6 => some .allocation
  | .alternate, 7 | .alternate, 19 | .concat, 12 => some .broken
  | .alternate, 32 | .alternate, 36 | .concat, 24 | .concat, 27 | .concat, 31 => some .tree
  | .repeat, 2 | .repeat, 8 | .repeat, 35 | .repeat, 82 => some .tree
  | .repeat, 3 | .repeat, 30 => some .broken
  | .repeat, 41 | .repeat, 65 => some .error
  | .atom, 4 | .atom, 29 => some .broken
  | .atom, 28 | .atom, 56 | .atom, 61 | .atom, 67 | .atom, 70 => some .tree
  | .atom, 23 | .atom, 34 | .atom, 42 | .atom, 73 | .atom, 84 => some .error
  | .characterClass, 9 | .characterClass, 88 | .characterClass, 91 | .characterClass, 92 =>
    some .classSet
  | .characterClass, 34 | .characterClass, 53 => some .classAtom
  | .characterClass, 35 | .characterClass, 54 => some .broken
  | .characterClass, 11 | .characterClass, 69 | .characterClass, 73 => some .error
  | .characterClass, 28 => some .tree
  | _, _ => none

def residualSlot : Routine → Nat → Bool
  | .inner, 9 | .inner, 34 | .alternate, 10 | .alternate, 22 | .concat, 15
  | .repeat, 6 | .repeat, 33 | .atom, 9 | .atom, 32 | .characterClass, 39
  | .characterClass, 57 => true
  | _, _ => false

def flagOwner : Routine → Nat → Option Nat
  | .alternate, 40 | .concat, 35 => some 4
  | .repeat, 88 => some 2
  | _, _ => none

structure ClassAtom where
  set : CharClass
  literal : Option Char
  span : Span

inductive Value where
  | cursor (value : ClassRoute.Ready)
  | tree (value : Parsed)
  | vector (value : List Expr)
  | allocation
  | classSet (value : CharClass)
  | classAtom (value : ClassAtom)
  | error (value : FrontendError)
  | broken (value : FrontendError)

def Value.kind : Value → Kind
  | .cursor _ => .cursor
  | .tree _ => .tree
  | .vector _ => .vector
  | .allocation => .allocation
  | .classSet _ => .classSet
  | .classAtom _ => .classAtom
  | .error _ => .error
  | .broken _ => .broken

def Value.droppable : Value → Bool
  | .cursor _ | .tree _ | .vector _ | .allocation | .classSet _ | .classAtom _ => true
  | _ => false

structure Frame where
  live : List (Nat × Value) := []
  flags : List (Nat × Bool) := []
  residuals : List (Nat × FrontendError) := []
  output : Option (Except FrontendError Parsed) := none
  drops : List (Nat × Nat) := []

def slot (xs : List (Nat × α)) (reg : Nat) : Option α :=
  (xs.find? fun entry => entry.1 == reg).map Prod.snd

def erase (xs : List (Nat × α)) (reg : Nat) : List (Nat × α) :=
  xs.filter fun entry => entry.1 != reg

def Frame.enter (routine : Routine) (live : List (Nat × Value)) (flags : List (Nat × Bool)) :
    Option Frame := do
  guard (live.all fun (r,v) => decide (localKind routine r = some v.kind))
  guard (flags.all fun (r,_) => (flagOwner routine r).isSome)
  guard (decide ((live.map Prod.fst).Nodup ∧ (flags.map Prod.fst).Nodup))
  return {live, flags}

def Frame.consume (f : Frame) (reg : Nat) : Option (Value × Frame) := do
  let v ← slot f.live reg
  return (v, {f with live := erase f.live reg})

def Frame.write (f : Frame) (routine : Routine) (reg : Nat) (v : Value) : Option Frame := do
  guard (decide (localKind routine reg = some v.kind) && (slot f.live reg).isNone)
  return {f with live := (reg,v) :: f.live}

def Frame.publish (f : Frame) (out : Except FrontendError Parsed) : Option Frame := do
  guard f.output.isNone
  return {f with output := some out}

def Instr.run (routine : Routine) (f : Frame) : Instr → Option Frame
  | .move dest src => do
    guard (dest != src)
    let (value,after) ← f.consume src
    after.write routine dest value
  | .breakPayload dest src => do
    let (.broken err,after) ← f.consume src | none
    guard (residualSlot routine dest && (slot f.residuals dest).isNone)
    return {after with residuals := (dest,err) :: after.residuals}
  | .wrap good src => do
    let (value,after) ← f.consume src
    match good, value with
    | true, .tree expr => after.publish (.ok expr)
    | false, .error err => after.publish (.error err)
    | _, _ => none
  | .setFlag dest value => do
    let owner ← flagOwner routine dest
    guard ((slot f.flags dest).isSome && (!value || (slot f.live owner).isSome))
    return {f with flags := (dest,value) :: erase f.flags dest}

structure Returned where
  output : Except FrontendError Parsed
  drops : List (Nat × Nat)

inductive Outcome where
  | returned (value : Returned)
  | resumeClass (accumulator : CharClass) (drops : List (Nat × Nat))

inductive Step where
  | next (pc : Nat) (frame : Frame)
  | returned (value : Returned)

/-- The FromResidual ordinary-return service supplies the converted error.
The copy source remains readable and carries no tracked destructor obligation. -/
abbrev Residual := FrontendError → Option FrontendError

def identityResidual : Residual := some

def End.run (routine : Routine) (fromResidual : Residual) (pc : Nat) (f : Frame) :
    End → Option Step
  | .go next => some (.next next f)
  | .drop reg next => do
    let (value,after) ← f.consume reg
    guard value.droppable
    return .next next {after with drops := f.drops ++ [(pc,reg)]}
  | .branch flag clear live => do
    let owner ← flagOwner routine flag
    let value ← slot f.flags flag
    guard (value == (slot f.live owner).isSome)
    return .next (if value then live else clear) f
  | .residual src next => do
    let failure ← slot f.residuals src
    let converted ← fromResidual failure
    return .next next (← f.publish (.error converted))
  | .ret => do
    guard (f.live.isEmpty && f.flags.all fun (_, value) => !value)
    return .returned ⟨← f.output, f.drops⟩

def runBlocks (routine : Routine) (table : Table) (fromResidual : Residual) :
    Nat → Nat → Frame → Option Outcome
  | 0, _, _ => none
  | fuel + 1, pc, f => do
    if routine == .characterClass && pc == 11 then
      let [(9, .classSet accumulator)] := f.live | none
      guard (f.output.isNone && f.flags.isEmpty && f.residuals.isEmpty)
      return .resumeClass accumulator f.drops
    let block ← slot table pc
    let after ← block.steps.foldlM (Instr.run routine) f
    match ← block.tail.run routine fromResidual pc after with
    | .returned returned => return .returned returned
    | .next next remaining => runBlocks routine table fromResidual fuel next remaining

def execute (program : Program) (fromResidual : Residual) (routine : Routine) (pc : Nat)
    (locals : List (Nat × Value)) (flags : List (Nat × Bool) := []) : Option Outcome := do
  let (_,table) ← program.find? fun (r,_) => r == routine
  let frame ← Frame.enter routine locals flags
  runBlocks routine table fromResidual (table.length + 1) pc frame

def close (program : Program) (fromResidual : Residual) (routine : Routine) (pc : Nat)
    (locals : List (Nat × Value)) (flags : List (Nat × Bool) := []) : Option Returned := do
  let .returned out ← execute program fromResidual routine pc locals flags | none
  return out

theorem inner_grammar_failure (cursor : ClassRoute.Ready) (error : FrontendError) :
    close canonical identityResidual .inner 6 [(3,.cursor cursor),(5,.broken error)] =
      some ⟨.error error,[(23,3)]⟩ := rfl

theorem inner_trailing_failure (cursor : ClassRoute.Ready) (tree : Parsed) (error : FrontendError) :
    close canonical identityResidual .inner 16 [(3,.cursor cursor),(4,.tree tree),(16,.error error)] =
      some ⟨.error error,[(22,4),(23,3)]⟩ := rfl

theorem inner_anchor_failure (cursor : ClassRoute.Ready) (tree : Parsed) (error : FrontendError) :
    close canonical identityResidual .inner 21 [(3,.cursor cursor),(4,.tree tree),(30,.broken error)] =
      some ⟨.error error,[(22,4),(23,3)]⟩ := rfl

theorem inner_success (cursor : ClassRoute.Ready) (tree : Parsed) :
    close canonical identityResidual .inner 20 [(3,.cursor cursor),(4,.tree tree)] =
      some ⟨.ok tree,[(20,3)]⟩ := rfl

open MatchRelB2MirEndpoint (Address defaultAddress)
open MatchRelG3RawNfa (NativeConfig)
open RegexSourceLanguage (Policy)

/-- Supply the reached frame from the decoded parser services and run its
normal-return instructions, including both FromResidual call sites. -/
def inner (p : Program) (im : ShorthandRoute.Image mir) (a : Address)
    (policy : Policy) (s : ClassRoute.Ready) : Option Returned := do
  let parser := im.esc.cls.cursor.lexical.parser.base
  match ShorthandRoute.recurse im a policy s with
  | .error e =>
    guard (Parser.branchTarget parser.parser.grammar "1" == some 6)
    close p identityResidual .inner 6 [(3,.cursor s),(5,.broken e)]
  | .ok (tree,pos) =>
    guard (Parser.branchTarget parser.parser.grammar "0" == some 5)
    let trailing ← CursorRoute.peek im.esc.cls.cursor.program {s.state with pos}
    match Parser.branchTarget parser.parser.trailing (if trailing.isSome then "1" else "0") with
    | some 8 =>
      let entry ← trailing
      let error ← Parser.trailingError entry
      close p identityResidual .inner 16 [(3,.cursor s),(4,.tree tree),(16,.error error)]
    | some 17 =>
      match RecursiveParser.Anchors.run parser.boundary tree with
      | .ok () =>
        guard (Parser.branchTarget parser.parser.anchors "0" == some 20)
        close p identityResidual .inner 20 [(3,.cursor s),(4,.tree tree)]
      | .error e =>
        guard (Parser.branchTarget parser.parser.anchors "1" == some 21)
        close p identityResidual .inner 21 [(3,.cursor s),(4,.tree tree),(30,.broken e)]
    | _ => none

theorem inner_exact (im : ShorthandRoute.Image mir) (a : Address)
    (policy : Policy) (s : ClassRoute.Ready) :
    (inner canonical im a policy s).map Returned.output = ShorthandRoute.inner im a policy s := by
  unfold inner ShorthandRoute.inner
  cases grammar : ShorthandRoute.recurse im a policy s with
  | error e =>
    by_cases test : Parser.branchTarget im.esc.cls.cursor.lexical.parser.base.parser.grammar "1" = some 6 <;>
      simp [test, guard, inner_grammar_failure, Option.bind]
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
              cases bad : Parser.trailingError entry <;> simp [bad, Option.bind, inner_trailing_failure]
          · by_cases h17 : target = 17
            · subst target
              simp only
              unfold Parser.finishAnchors
              cases checked : RecursiveParser.Anchors.run im.esc.cls.cursor.lexical.parser.base.boundary tree with
              | ok u =>
                cases u
                by_cases found : Parser.branchTarget im.esc.cls.cursor.lexical.parser.base.parser.anchors "0" = some 20 <;>
                  simp [found, Option.bind, inner_success]
              | error e =>
                by_cases found : Parser.branchTarget im.esc.cls.cursor.lexical.parser.base.parser.anchors "1" = some 21 <;>
                  simp [found, Option.bind, inner_anchor_failure]
            · split <;> split <;> simp_all
    · simp [test,guard,Option.bind]

def parse (p : Program) (im : ShorthandRoute.Image mir) (cfg : NativeConfig) (input : String) :
    Option Returned := do
  if width : input.utf8ByteSize < 2^64 then
    let got ← inner p im defaultAddress cfg.policy (ClassRoute.boot im.esc.cls input width)
    match got.output with
    | .ok _ => return got
    | .error e =>
      let e' ← Parser.defaulted im.esc.cls.cursor.lexical.parser.base.parser e
      return {got with output := .error e'}
  else none

theorem parse_exact {p : Program} (ok : decode mir = some p)
    (im : ShorthandRoute.Image mir) (cfg : NativeConfig) (input : String) :
    (parse p im cfg input).map Returned.output = ShorthandRoute.parse im cfg input := by
  rw [(decode_exact ok).1]
  unfold parse ShorthandRoute.parse
  by_cases room : input.utf8ByteSize < 2^64
  · rw [dite_eq_left room,dite_eq_left room,← inner_exact]
    generalize inner canonical im defaultAddress cfg.policy (ClassRoute.boot im.esc.cls input room) = actual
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

theorem alternate_failures (error : FrontendError) (alternatives : List Expr) :
    close canonical identityResidual .alternate 7
        [(6,.allocation),(7,.broken error)] [(40,false)] =
      some ⟨.error error,[(8,6)]⟩ ∧
    close canonical identityResidual .alternate 21
        [(4,.vector alternatives),(19,.broken error)] [(40,true)] =
      some ⟨.error error,[(22,4)]⟩ := ⟨rfl,rfl⟩

theorem alternate_returns (tree : Parsed) :
    close canonical identityResidual .alternate 31 [(4,.vector []),(32,.tree tree)] [(40,true)] =
      some ⟨.ok tree,[(39,4)]⟩ ∧
    close canonical identityResidual .alternate 34 [(36,.tree tree)] [(40,false)] =
      some ⟨.ok tree,[]⟩ := ⟨rfl,rfl⟩

theorem concat_failure (error : FrontendError) (previous : List Expr) :
    close canonical identityResidual .concat 14 [(4,.vector previous),(12,.broken error)] [(35,true)] =
      some ⟨.error error,[(15,4)]⟩ := rfl

theorem concat_returns (tree : Parsed) :
    close canonical identityResidual .concat 26 [(4,.vector []),(24,.tree tree)] [(35,true)] =
      some ⟨.ok tree,[(35,4)]⟩ ∧
    close canonical identityResidual .concat 28 [(4,.vector []),(27,.tree tree)] [(35,true)] =
      some ⟨.ok tree,[(35,4)]⟩ ∧
    close canonical identityResidual .concat 30 [(31,.tree tree)] [(35,false)] =
      some ⟨.ok tree,[]⟩ := ⟨rfl,rfl,rfl⟩

theorem repeat_failures (error : FrontendError) (base : Parsed) :
    close canonical identityResidual .repeat 5 [(3,.broken error)] [(88,false)] =
      some ⟨.error error,[]⟩ ∧
    close canonical identityResidual .repeat 23 [(2,.tree base),(30,.broken error)] [(88,true)] =
      some ⟨.error error,[(60,2)]⟩ ∧
    close canonical identityResidual .repeat 35 [(2,.tree base),(41,.error error)] [(88,true)] =
      some ⟨.error error,[(60,2)]⟩ ∧
    close canonical identityResidual .repeat 52 [(2,.tree base),(65,.error error)] [(88,true)] =
      some ⟨.error error,[(60,2)]⟩ := ⟨rfl,rfl,rfl,rfl⟩

theorem repeat_returns (tree : Parsed) :
    close canonical identityResidual .repeat 8 [(2,.tree tree)] [(88,true)] = some ⟨.ok tree,[]⟩ ∧
    close canonical identityResidual .repeat 9 [(2,.tree tree)] [(88,true)] = some ⟨.ok tree,[]⟩ ∧
    close canonical identityResidual .repeat 57 [(82,.tree tree)] [(88,false)] = some ⟨.ok tree,[]⟩ :=
  ⟨rfl,rfl,rfl⟩

theorem atom_child_failures (error : FrontendError) :
    close canonical identityResidual .atom 6 [(4,.broken error)] = some ⟨.error error,[]⟩ ∧
    close canonical identityResidual .atom 34 [(29,.broken error)] = some ⟨.error error,[]⟩ :=
  ⟨rfl,rfl⟩

theorem atom_local_failures (error : FrontendError) (group : Parsed) :
    close canonical identityResidual .atom 29 [(23,.error error)] = some ⟨.error error,[]⟩ ∧
    close canonical identityResidual .atom 37 [(28,.tree group),(34,.error error)] =
      some ⟨.error error,[(70,28)]⟩ ∧
    close canonical identityResidual .atom 49 [(28,.tree group),(42,.error error)] =
      some ⟨.error error,[(70,28)]⟩ ∧
    close canonical identityResidual .atom 66 [(73,.error error)] = some ⟨.error error,[]⟩ ∧
    close canonical identityResidual .atom 68 [(84,.error error)] = some ⟨.error error,[]⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem atom_returns (tree : Parsed) :
    close canonical identityResidual .atom 53 [(56,.tree tree)] = some ⟨.ok tree,[]⟩ ∧
    close canonical identityResidual .atom 56 [(61,.tree tree)] = some ⟨.ok tree,[]⟩ ∧
    close canonical identityResidual .atom 58 [(67,.tree tree)] = some ⟨.ok tree,[]⟩ ∧
    close canonical identityResidual .atom 60 [(70,.tree tree)] = some ⟨.ok tree,[]⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem class_child_failures (error : FrontendError) (current : CharClass) (left : ClassAtom) :
    close canonical identityResidual .characterClass 32 [(9,.classSet current),(35,.broken error)] =
      some ⟨.error error,[(75,9)]⟩ ∧
    close canonical identityResidual .characterClass 50
        [(9,.classSet current),(34,.classAtom left),(54,.broken error)] =
      some ⟨.error error,[(74,34),(75,9)]⟩ := ⟨rfl,rfl⟩

theorem class_local_failures (error : FrontendError) (current : CharClass) (left right : ClassAtom) :
    close canonical identityResidual .characterClass 14 [(9,.classSet current),(11,.error error)] =
      some ⟨.error error,[(75,9)]⟩ ∧
    close canonical identityResidual .characterClass 55
        [(9,.classSet current),(34,.classAtom left),(53,.classAtom right),(69,.error error)] =
      some ⟨.error error,[(73,53),(74,34),(75,9)]⟩ ∧
    close canonical identityResidual .characterClass 64
        [(9,.classSet current),(34,.classAtom left),(53,.classAtom right),(73,.error error)] =
      some ⟨.error error,[(73,53),(74,34),(75,9)]⟩ := ⟨rfl,rfl,rfl⟩

theorem class_return (tree : Parsed) (current : CharClass) :
    close canonical identityResidual .characterClass 26 [(9,.classSet current),(28,.tree tree)] =
      some ⟨.ok tree,[(75,9)]⟩ := rfl

theorem class_unit_replace (current replacement : CharClass) (left : ClassAtom) :
    execute canonical identityResidual .characterClass 70
        [(9,.classSet current),(34,.classAtom left),(92,.classSet replacement)] =
      some (.resumeClass replacement [(70,9),(72,34)]) := rfl

theorem class_range_replace (current replacement range : CharClass) (left right : ClassAtom) :
    execute canonical identityResidual .characterClass 66
        [(9,.classSet current),(34,.classAtom left),(53,.classAtom right),
         (88,.classSet replacement),(91,.classSet range)] =
      some (.resumeClass replacement [(66,9),(67,91),(68,53),(72,34)]) := rfl

theorem reject_stale_flag (tree : Parsed) :
    close canonical identityResidual .concat 26 [(24,.tree tree)] [(35,true)] = none := rfl

theorem reject_overwritten_owner (tree other : Parsed) :
    close canonical identityResidual .inner 20 [(4,.tree tree),(35,.tree other)] = none := rfl

theorem reject_live_at_return (tree : Parsed) :
    close canonical identityResidual .atom 53 [(56,.tree tree),(28,.tree tree)] = none := rfl

theorem reject_missing_drop (tree : Parsed) :
    close canonical identityResidual .inner 20 [(4,.tree tree)] = none := rfl

theorem reject_failed_residual (error : FrontendError) :
    close canonical (fun _ => none) .atom 6 [(4,.broken error)] = none := rfl

theorem use_converted_residual (error converted : FrontendError) :
    close canonical (fun _ => some converted) .atom 6 [(4,.broken error)] =
      some ⟨.error converted,[]⟩ := rfl

end RegexRel.SourceMatch.Trust.ParserReleases
