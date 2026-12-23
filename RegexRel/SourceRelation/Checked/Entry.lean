module

public import RegexRel.SourceRelation.Checked.QualifiedProcess
public import RegexRel.SourceRelation.Checked.CliFix04
public import RegexRel.SourceMatch.Fix04.Route

/-! The ordinary entry projection executes the no-draw loop, the last
argument file guard, the chosen configuration load, six optional stores,
validation and dispatch. Clap still has to agree on the collected Unicode
vector. Configuration reads, TOML tokenization, allocation and ordinary
library returns use the existing service contracts. File expansion, draw
rewrites and printing a configuration are distinct exits from this domain.
The executable comparison of settings reads no timings or worker results. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Entry

open SourceMatch
open RelationModel (Request)
open SourceMatch.Artifact (rows)
open SourceMatch.PublicPin (Body Bound cli16388 cli16620 cli18639 cli18704)
open SourceMatch.Trust.Parser (branchPairs branchTarget literalBetween uniqueLine)
open MatchRelG3CliEndpoint (Options defaultSelection defaultRule)
open MatchRelG3ConfigFile (Services)
open MatchRelG3RawNfa (NativeConfig)

set_option maxRecDepth 4096

/-- One-based spans for the additional helper paths reached before Clap.
They include all basic blocks of the permitted draw-loop iteration and
the file probe through the no-expansion return. -/
def fixed : List (Nat × List String) := [
  (15152, [
    r###"const RESERVED_SUBCOMMAND_NAMES: [&str; 7] = {"###,
    r###"    let mut _0: [&str; 7];"###,
    r###""###,
    r###"    bb0: {"###,
    r###"        _0 = [const "empty", const "match", const "overlap", const "includes", const "equivalent", const "syntax", const "draw"];"###,
    r###"        return;"###,
    r###"    }"###,
    r###"}"###]),
  (15191, [
    r###"fn expand_benchmark_file(_1: &[std::string::String]) -> Result<Option<Vec<std::string::String>>, std::string::String> {"###]),
  (15305, [
    r###"    bb0: {"###,
    r###"        _3 = PtrMetadata(copy _1);"###,
    r###"        _2 = Lt(move _3, const 2_usize);"###,
    r###"        switchInt(move _2) -> [0: bb2, otherwise: bb1];"###,
    r###"    }"###,
    r###""###,
    r###"    bb1: {"###,
    r###"        _4 = Option::<Vec<std::string::String>>::None;"###,
    r###"        _0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Ok(move _4);"###,
    r###"        goto -> bb45;"###,
    r###"    }"###,
    r###""###,
    r###"    bb2: {"###,
    r###"        _6 = core::slice::<impl [std::string::String]>::last(copy _1) -> [return: bb3, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb3: {"###,
    r###"        _5 = Option::<&std::string::String>::unwrap(move _6) -> [return: bb4, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb4: {"###,
    r###"        _9 = const expand_benchmark_file::promoted[0];"###,
    r###"        _8 = move _9 as &[&str] (PointerCoercion(Unsize, Implicit));"###,
    r###"        _11 = std::string::String::as_str(copy _5) -> [return: bb5, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb5: {"###,
    r###"        _10 = &_11;"###,
    r###"        _7 = core::slice::<impl [&str]>::contains(move _8, copy _10) -> [return: bb6, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb6: {"###,
    r###"        switchInt(move _7) -> [0: bb8, otherwise: bb7];"###,
    r###"    }"###,
    r###""###,
    r###"    bb7: {"###,
    r###"        _12 = Option::<Vec<std::string::String>>::None;"###,
    r###"        _0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Ok(move _12);"###,
    r###"        goto -> bb45;"###,
    r###"    }"###,
    r###""###,
    r###"    bb8: {"###,
    r###"        _14 = Path::new::<std::string::String>(copy _5) -> [return: bb9, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb9: {"###,
    r###"        _13 = Path::is_file(copy _14) -> [return: bb10, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb10: {"###,
    r###"        switchInt(move _13) -> [0: bb12, otherwise: bb11];"###,
    r###"    }"###,
    r###""###,
    r###"    bb11: {"###,
    r###"        _19 = std::fs::read_to_string::<&std::string::String>(copy _5) -> [return: bb13, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb12: {"###,
    r###"        _15 = Option::<Vec<std::string::String>>::None;"###,
    r###"        _0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Ok(move _15);"###,
    r###"        goto -> bb45;"###,
    r###"    }"###]),
  (15534, [
    r###"    bb45: {"###,
    r###"        return;"###,
    r###"    }"###]),
  (15547, [
    r###"const expand_benchmark_file::promoted[0]: &[&str; 7] = {"###,
    r###"    let mut _0: &[&str; 7];"###,
    r###"    let mut _1: [&str; 7];"###,
    r###""###,
    r###"    bb0: {"###,
    r###"        _1 = const RESERVED_SUBCOMMAND_NAMES;"###,
    r###"        _0 = &_1;"###,
    r###"        return;"###,
    r###"    }"###,
    r###"}"###]),
  (15689, [
    r###"fn rewrite_draw_option(_1: &[std::string::String]) -> Vec<std::string::String> {"###]),
  (15769, [
    r###"    bb0: {"###,
    r###"        _4 = PtrMetadata(copy _1);"###,
    r###"        _5 = AddWithOverflow(copy _4, const 1_usize);"###,
    r###"        assert(!move (_5.1: bool), "attempt to compute `{} + {}`, which would overflow", move _4, const 1_usize) -> [success: bb1, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb1: {"###,
    r###"        _3 = move (_5.0: usize);"###,
    r###"        _2 = Vec::<std::string::String>::with_capacity(move _3) -> [return: bb2, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb2: {"###,
    r###"        _6 = const 0_usize;"###,
    r###"        _7 = const false;"###,
    r###"        goto -> bb3;"###,
    r###"    }"###,
    r###""###,
    r###"    bb3: {"###,
    r###"        _9 = copy _6;"###,
    r###"        _10 = PtrMetadata(copy _1);"###,
    r###"        _8 = Lt(move _9, move _10);"###,
    r###"        switchInt(move _8) -> [0: bb38, otherwise: bb4];"###,
    r###"    }"###,
    r###""###,
    r###"    bb4: {"###,
    r###"        _12 = copy _6;"###,
    r###"        _13 = PtrMetadata(copy _1);"###,
    r###"        _14 = Lt(copy _12, copy _13);"###,
    r###"        assert(move _14, "index out of bounds: the length is {} but the index is {}", move _13, copy _12) -> [success: bb5, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb5: {"###,
    r###"        _11 = &(*_1)[_12];"###,
    r###"        _15 = copy _7;"###,
    r###"        switchInt(move _15) -> [0: bb6, otherwise: bb34];"###,
    r###"    }"###,
    r###""###,
    r###"    bb6: {"###,
    r###"        _17 = <std::string::String as Deref>::deref(copy _11) -> [return: bb7, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb7: {"###,
    r###"        _16 = core::str::<impl str>::strip_prefix::<&str>(copy _17, const "--draw=") -> [return: bb8, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb8: {"###,
    r###"        _18 = discriminant(_16);"###,
    r###"        switchInt(move _18) -> [1: bb9, 0: bb17, otherwise: bb39];"###,
    r###"    }"###]),
  (15858, [
    r###"    bb17: {"###,
    r###"        _30 = &_11;"###,
    r###"        _31 = const rewrite_draw_option::promoted[0];"###,
    r###"        _29 = <&std::string::String as PartialEq<&str>>::eq(move _30, move _31) -> [return: bb18, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb18: {"###,
    r###"        switchInt(move _29) -> [0: bb34, otherwise: bb19];"###,
    r###"    }"###]),
  (15951, [
    r###"    bb34: {"###,
    r###"        _60 = &mut _2;"###,
    r###"        _61 = <std::string::String as Clone>::clone(copy _11) -> [return: bb35, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb35: {"###,
    r###"        _59 = Vec::<std::string::String>::push(move _60, move _61) -> [return: bb36, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb36: {"###,
    r###"        _62 = AddWithOverflow(copy _6, const 1_usize);"###,
    r###"        assert(!move (_62.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _6, const 1_usize) -> [success: bb37, unwind unreachable];"###,
    r###"    }"###,
    r###""###,
    r###"    bb37: {"###,
    r###"        _6 = move (_62.0: usize);"###,
    r###"        goto -> bb3;"###,
    r###"    }"###,
    r###""###,
    r###"    bb38: {"###,
    r###"        _0 = move _2;"###,
    r###"        return;"###,
    r###"    }"###]),
  (15988, [
    r###"const rewrite_draw_option::promoted[0]: &&str = {"###,
    r###"    let mut _0: &&str;"###,
    r###"    let mut _1: &str;"###,
    r###""###,
    r###"    bb0: {"###,
    r###"        _1 = const "--draw";"###,
    r###"        _0 = &_1;"###,
    r###"        return;"###,
    r###"    }"###,
    r###"}"###])]

def bodies := [cli16388,cli16620,cli18639,cli18704]

def fixedAt (image : List String) (part : Nat × List String) : Bool :=
  ((image.drop (part.1 - 1)).take part.2.length) == part.2

def bound04 (image : List String) : Bool :=
  [24831,25455,25815,26049].all (fun first => (CliFix04.checkedCode image first).isSome) &&
    cli18639.check image && cli18704.check image

def bound (image : List String) : Bool :=
  (bodies.all (·.check image) && fixed.all (fixedAt image)) || bound04 image

theorem bound_iff (image : List String) :
    bound image = true ↔ ((∀ body ∈ bodies, Bound body image) ∧
      (∀ part ∈ fixed, (image.drop (part.1 - 1)).take part.2.length = part.2)) ∨
      bound04 image = true := by
  simp only [bound,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,Body.check_iff,fixedAt,beq_iff_eq]

structure Choice where
  absent : Nat
  present : Nat
  deriving DecidableEq

def choice (image : List String) (reg : Nat) (one := "1") : Option Choice := do
  let edges ← branchPairs image reg
  return ⟨← branchTarget edges "0", ← branchTarget edges one⟩

def edge (image : List String) (reg : Nat) (tag : String) : Option Nat := do
  branchTarget (← branchPairs image reg) tag

def literal (image : List String) (lhs rhs : String) : Option String := do
  literalBetween (← uniqueLine image lhs) lhs rhs

structure Guards where
  drawEq : String
  draw : String
  joined : Nat
  separate : Nat
  minArgs : Nat
  reserved : Nat
  missing : Nat
  parsed : Nat
  plain : Nat
  deriving DecidableEq

structure Stores where
  explicit : Choice
  localFile : String
  existsFile : Choice
  alphabet : Choice
  states : Choice
  timeout : Choice
  repetition : Choice
  dot : Choice
  exit : Choice
  deriving DecidableEq

structure DispatchSites where
  loaded : Nat
  valid : Nat
  print : Choice
  someCommand : Nat
  syntaxOther : Nat
  continueAt : Nat
  drawOther : Nat
  empty : Nat
  overlap : Nat
  includes : Nat
  equivalent : Nat
  deriving DecidableEq

structure Program where
  args : Guards
  stores : Stores
  sites : DispatchSites
  deriving DecidableEq

def expected : Program :=
  ⟨⟨"--draw=","--draw",17,34,2,8,12,8,10⟩,
   ⟨⟨2,1⟩,"regexrel.toml",⟨6,5⟩,⟨3,1⟩,⟨5,4⟩,⟨7,6⟩,⟨9,8⟩,⟨11,10⟩,⟨13,12⟩⟩,
   ⟨6,12,⟨23,14⟩,32,33,40,41,73,71,70,69⟩⟩

def readGuards (ls : List String) : Option Guards := (do
  let draw := (ls.drop 15768).take 105
  let bare := (ls.drop 15987).take 10
  let probe := (ls.drop 15304).take 62
  let main := rows (cli16388.codeAt ls)
  let eq ← literal draw
    "        _16 = core::str::<impl str>::strip_prefix::<&str>(copy _17, const \""
    "\") -> [return: bb8, unwind unreachable];"
  let arg ← literal bare "        _1 = const \"" "\";"
  let n ← literal probe "        _2 = Lt(move _3, const " "_usize);"
  return ⟨eq,arg,← edge draw 18 "0",← edge draw 29 "0",← n.toNat?,← edge probe 7 "0",
    ← edge probe 13 "0",← edge main 11 "0",← edge main 10 "0"⟩)
  <|> (do
    let draw := rows (← CliFix04.checkedCode ls 25455)
    let probe := rows (← CliFix04.checkedCode ls 24831)
    let main := rows (← CliFix04.checkedCode ls 25815)
    let eq ← literal draw
      "        _26 = core::str::<impl str>::strip_prefix::<&str>(copy _27, const \""
      "\") -> [return: bb13, unwind unreachable];"
    let bare := (ls.drop 15987).take 10
    let arg ← literal bare "        _1 = const \"" "\";"
    let n ← literal probe "        _2 = Lt(move _3, const " "_usize);"
    let joined ← edge draw 28 "0"
    let separate ← edge draw 39 "0"
    let unreserved ← edge probe 9 "0"
    let noFile ← edge probe 31 "0"
    let noExpansion ← edge main 7 "0"
    let expanded ← edge main 7 "1"
    -- The model labels these paths by role. Verify the emitted labels
    -- before transporting the witnesses into the model's numbering.
    guard (joined == 22 && separate == 39 && unreserved == 10 && noFile == 31 &&
      noExpansion == 8 && expanded == 9)
    return ⟨eq,arg,joined - 5,separate - 5,← n.toNat?,unreserved - 2,noFile - 19,
      noExpansion,expanded + 1⟩)

def readStores (ls : List String) : Option Stores := do
  let file := rows (cli18639.codeAt ls)
  let edits := rows (cli18704.codeAt ls)
  let path ← literal file "        _5 = const \"" "\";"
  return ⟨← choice file 2,path,← choice file 6 "otherwise",← choice edits 3,
    ← choice edits 6,← choice edits 8,← choice edits 10,← choice edits 12,← choice edits 14⟩

def readDispatch (ls : List String) : Option DispatchSites := do
  let code ← (CliFix04.checkedCode ls Fix04.runner.first) <|> some (cli16620.codeAt ls)
  let run := rows code
  return ⟨← edge run 8 "0",← edge run 18 "0",← choice run 21 "otherwise",
    ← edge run 48 "1",← edge run 51 "otherwise",← edge run 49 "0",← edge run 60 "otherwise",
    ← edge run 103 "0",← edge run 103 "2",← edge run 103 "3",← edge run 103 "4"⟩

/-- Mutation experiments may inspect this projection. Admission also
requires the fixed instructions, operands and all other continuations. -/
def candidate (ls : List String) : Option Program := do
  return ⟨← readGuards ls,← readStores ls,← readDispatch ls⟩

def decode (cli : String) : Option Program := do
  let ls := rows cli
  let p ← candidate ls
  if bound ls && decide (p = expected) then some p else none

variable {cli : String} {p : Program}

theorem decode_iff :
    decode cli = some p ↔ candidate (rows cli) = some p ∧ bound (rows cli) = true ∧ p = expected := by
  unfold decode
  constructor
  · intro h
    obtain ⟨q,a,b⟩ := Option.bind_eq_some_iff.mp h
    split at b
    · rename_i hp
      cases b
      exact ⟨a,by simpa using hp⟩
    · contradiction
  · rintro ⟨a,b,rfl⟩
    simp [a,b]

theorem covered (loaded : decode cli = some p) :
    (Bound cli16388 (rows cli) ∧ Bound cli16620 (rows cli) ∧ Bound cli18639 (rows cli) ∧
      Bound cli18704 (rows cli) ∧
      (∀ part ∈ fixed, ((rows cli).drop (part.1 - 1)).take part.2.length = part.2)) ∨
    bound04 (rows cli) = true := by
  rcases (bound_iff _).mp (decode_iff.mp loaded).2.1 with ⟨bods,parts⟩ | fix04
  · exact .inl ⟨bods _ (by simp [bodies]),bods _ (by simp [bodies]),bods _ (by simp [bodies]),
      bods _ (by simp [bodies]),parts⟩
  · exact .inr fix04

def native (argv : List String) : Bool :=
  !argv.isEmpty && decide ((argv.length + 1) * 24 < 2^63) &&
    argv.all fun s => decide (s.utf8ByteSize < 2^63) && !s.toList.contains '\x00'

theorem native_iff (argv : List String) : native argv = true ↔ Argv.Native argv := by
  simp only [native,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true]
  have a : argv.isEmpty = false ↔ argv ≠ [] := by cases argv <;> simp
  rw [a]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.program,h.vector⟩,h.strings⟩⟩

/-- Execute draw bb3..8, bb17..18, bb34..38 while every argument is
copied verbatim. Leaving this slice refuses the certificate. -/
def copyArgs (g : Guards) : List String → Option (List String)
  | [] => some []
  | a :: rest => do
    if g.drawEq.toList.isPrefixOf a.toList || g.joined != 17 then none
    else if a == g.draw || g.separate != 34 then none
    else return a :: (← copyArgs g rest)

theorem copy_exact (loaded : decode cli = some p) (argv : List String) (ys : List String) :
    copyArgs p.args argv = some ys ↔ Argv.Plain argv ∧ ys = argv := by
  obtain rfl := (decode_iff.mp loaded).2.2
  induction argv generalizing ys with
  | nil => simp [copyArgs,Argv.Plain]
  | cons a rest ih =>
    have pair : Argv.Plain (a :: rest) ↔
        ("--draw=".toList.isPrefixOf a.toList = false ∧ a ≠ "--draw") ∧ Argv.Plain rest := by
      simp [Argv.Plain]
    rw [pair,copyArgs]
    change (if "--draw=".toList.isPrefixOf a.toList || false then none
      else if (a == "--draw") || false then none
      else (copyArgs expected.args rest).bind (fun tail => some (a :: tail))) = some ys ↔ _
    cases joined : "--draw=".toList.isPrefixOf a.toList
    · by_cases bare : a = "--draw"
      · simp [bare]
      · simp [bare,Option.bind_eq_some_iff,ih]
        exact fun h => eq_comm
    · simp

def original (g : Guards) (svc : Startup.Services) (argv : List String) : Bool :=
  let target := if argv.length < g.minArgs then none else argv.getLast?.filter fun x =>
    !Argv.reserved.contains x
  (match target with
    | none => true
    | some x => g.reserved == 8 && !svc.isFile x && g.missing == 12) &&
  g.parsed == 8 && g.plain == 10

theorem original_exact (loaded : decode cli = some p) (svc : Startup.Services) (argv : List String) :
    original p.args svc argv = true ↔
      ∀ x, Argv.pathToProbe argv = some x → svc.isFile x = false := by
  obtain rfl := (decode_iff.mp loaded).2.2
  change ((match Argv.pathToProbe argv with
    | none => true
    | some x => true && !svc.isFile x && true) && true && true) = true ↔ _
  cases Argv.pathToProbe argv <;> simp

/-- Execute the no-expansion branch before reading any Clap fields. -/
def read (g : Guards) (svc : Startup.Services) (argv : List String) : Option Startup.Parsed := do
  if !native argv then none else
    let copied ← copyArgs g argv
    if original g svc copied then Flags.recognize copied else none

theorem read_iff (loaded : decode cli = some p) (svc : Startup.Services) (argv : List String)
    (fields : Startup.Parsed) :
    read p.args svc argv = some fields ↔
      Argv.Native argv ∧ Argv.Plain argv ∧
      (∀ path, Argv.pathToProbe argv = some path → svc.isFile path = false) ∧
      Flags.recognize argv = some fields := by
  by_cases h : native argv = true
  · simp only [read,h,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      Bind.bind,Option.bind_eq_some_iff,copy_exact loaded,(native_iff argv).mp h,true_and]
    constructor
    · rintro ⟨_,⟨plain,rfl⟩,rest⟩
      split at rest
      · exact ⟨plain,(original_exact loaded svc _).mp (by assumption),rest⟩
      · contradiction
    · rintro ⟨plain,probe,fields⟩
      exact ⟨argv,⟨plain,rfl⟩,by rw [ite_eq_left ((original_exact loaded svc argv).mpr probe)]; exact fields⟩
  · simp [read,← native_iff,Bool.eq_false_iff.mpr h]

/-- The suffix is recovered from arbitrary argv. In particular both
positional operands and the literal separator are retained, even if
an operand itself is a command or an option token. -/
theorem split_recovers {xs ys : List String} {x : Request}
    (ok : Startup.split xs = some (ys,x)) :
    xs.reverse = ys ++ Startup.suffix x := by
  unfold Startup.split at ok
  split at ok <;> first | contradiction | (cases ok; simp [Startup.suffix])

theorem recover {argv : List String} {fields : Startup.Parsed}
    (ok : Flags.recognize argv = some fields) :
    ∃ exe xs, argv = (exe :: xs) ++ Startup.suffix fields.request := by
  obtain ⟨⟨ys,x⟩,tail,checked⟩ := Option.bind_eq_some_iff.mp ok
  cases ys with
  | nil => contradiction
  | cons exe xs =>
    obtain ⟨_,_,check⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp check
    cases h
    exact ⟨exe,xs,by simpa using split_recovers tail⟩

/-- Execute the success branch for either the explicit path or a probed
local config. An error from a selected path cannot fall through to defaults. -/
def load (s : Stores) (fs : Services I S) (path : Option String) : Option (Config.Load I S) :=
  match path with
  | some file => if s.explicit.present = 1 then some (Config.loadPath fs file) else none
  | none =>
    if s.explicit.absent ≠ 2 then none
    else if fs.isFile s.localFile then
      if s.existsFile.present = 5 then
        let l := Config.loadPath fs s.localFile
        some ⟨.probe s.localFile :: l.calls,l.result⟩
      else none
    else if s.existsFile.absent = 6 then
      some ⟨[.probe s.localFile,.defaults],.ok RegexConfig.defaults⟩
    else none

theorem load_exact (loaded : decode cli = some p) (fs : Services I S) (path : Option String) :
    load p.stores fs path = some (Config.load fs path) := by
  obtain rfl := (decode_iff.mp loaded).2.2
  cases path with
  | some => rfl
  | none => cases localFile : fs.isFile "regexrel.toml" <;> simp [load,Config.load,expected,localFile]

theorem load_explicit (loaded : decode cli = some p) (fs : Services I S) (file : String) :
    (load p.stores fs (some file)).bind (fun l => l.calls.head?) = some (.read file) := by
  rw [load_exact loaded]
  exact Config.explicit_skips_probe fs file

theorem load_absent (loaded : decode cli = some p) (fs : Services I S)
    (h : fs.isFile "regexrel.toml" = false) :
    load p.stores fs none = some ⟨[.probe "regexrel.toml",.defaults],.ok RegexConfig.defaults⟩ := by
  rw [load_exact loaded,Config.absent_local fs h]

/-- Each option discriminant controls the store and its bypass edge.
A present field may skip the store if the edited branch jumps to the
following test. An absent field can never supply a Some payload. -/
def choose (edge : Choice) (store next : Nat) (input : Option α) (old : α) : Option α :=
  match input with
  | none => if edge.absent = next then some old else none
  | some v => if edge.present = store then some v
    else if edge.present = next then some old else none

theorem choose_eq (store next : Nat) (input : Option α) (old : α) :
    choose ⟨next,store⟩ store next input old = some (input.getD old) := by
  cases input <;> simp [choose]

theorem skip_store {a b : α} (changed : a ≠ b) (store next : Nat) (jump : store ≠ next) :
    choose ⟨next,next⟩ store next (some a) b ≠ choose ⟨next,store⟩ store next (some a) b := by
  simp [choose,Ne.symm jump,Ne.symm changed]

def applyFields (s : Stores) (f : MatchRelG3CliEndpoint.Flags) (raw : RegexConfig.Config) :
    Option RegexConfig.Config := do
  let alphabet ← choose s.alphabet 1 3 f.alphabet raw.alphabet
  let states ← choose s.states 4 5 (f.states.map UInt64.toNat) raw.maxProductStates
  let timeout ← choose s.timeout 6 7 (f.timeout.map UInt64.toNat) raw.timeoutMs
  let repeatLimit ← choose s.repetition 8 9 (f.repetition.map UInt64.toNat) raw.maxRepeat
  let dot ← choose s.dot 10 11 f.dot raw.dotMatchesNewline
  let code ← choose s.exit 12 13 (f.exit.map Int32.toInt) raw.ciExitCode
  return ⟨alphabet,states,timeout,repeatLimit,dot,code⟩

theorem writes_exact (loaded : decode cli = some p) (f : MatchRelG3CliEndpoint.Flags)
    (raw : RegexConfig.Config) : applyFields p.stores f raw = some (Config.writes f raw) := by
  obtain rfl := (decode_iff.mp loaded).2.2
  simp only [applyFields,expected,choose_eq,Bind.bind,Option.bind_some]
  rfl

/-- Read run's load/validation continuations, preserving the order of
overrides even when they repair a value from the TOML service. -/
def resolve (p : Program) (fs : Services I S) (o : Options) : Option NativeConfig := do
  let record ← load p.stores fs o.explicit
  let .ok raw := record.result | none
  if p.sites.loaded ≠ 6 then none else
    let written ← applyFields p.stores o.flags raw
    let .ok value := MatchRelG3Config.capturedValidation.run written | none
    if p.sites.valid = 12 then some (Config.native value) else none

theorem resolve_exact (loaded : decode cli = some p) (fs : Services I S) (o : Options) :
    resolve p fs o = ((Config.resolved (Startup.configInput o) fs).toOption.map Config.native) := by
  have loadEdge : p.sites.loaded = 6 := by rw [(decode_iff.mp loaded).2.2]; rfl
  have validEdge : p.sites.valid = 12 := by rw [(decode_iff.mp loaded).2.2]; rfl
  simp only [resolve,load_exact loaded,Config.resolved,Startup.configInput,loadEdge,validEdge,
    ne_eq,not_true_eq_false,↓reduceIte,Bind.bind,Option.bind_some]
  cases (Config.load fs o.explicit).result with
  | error => rfl
  | ok raw =>
    simp only [writes_exact loaded,Option.bind_some,Except.bind]
    cases MatchRelG3Config.capturedValidation.run (Config.writes o.flags raw) <;> rfl

def Effective (cfg : NativeConfig) (fs : Services I S) (o : Options) : Prop :=
  ∃ raw, (Config.load fs o.explicit).result = .ok raw ∧ cfg.values = Config.writes o.flags raw ∧
    RegexConfig.ValidConfig cfg.values

theorem resolves (loaded : decode cli = some p) (fs : Services I S) (o : Options)
    (cfg : NativeConfig) : resolve p fs o = some cfg ↔ Effective cfg fs o := by
  rw [resolve_exact loaded]
  let input := Startup.configInput o
  change ((Config.resolved input fs).toOption.map Config.native = some cfg) ↔
    (∃ raw, (Config.load fs input.options.explicit).result = .ok raw ∧
      cfg.values = Config.writes input.options.flags raw ∧ RegexConfig.ValidConfig cfg.values)
  rw [← Config.resolved_iff]
  cases value : Config.resolved input fs with
  | error => simp [Except.toOption]
  | ok v =>
    have same := Config.values_native v (Config.effective_sized input fs
      ((Config.resolved_eq input fs).symm.trans value)).2
    constructor
    · intro result
      have got : Config.native v = cfg := Option.some.inj result
      rw [← got,same]
    · intro eq
      rw [Except.ok.inj eq]
      simp [Except.toOption,Config.native_values]

theorem resolve_failed (loaded : decode cli = some p) {o : Options} {fs : Services I S} {e}
    (bad : Config.resolved (Startup.configInput o) fs = .error e) : resolve p fs o = none := by
  rw [resolve_exact loaded,bad]; rfl

/-- The discriminants exclude Syntax and Draw before the factory selection.
The final target depends on the actual command. -/
def dispatch (s : DispatchSites) (x : Request) : Bool :=
  s.someCommand == 32 && s.syntaxOther == 33 && s.continueAt == 40 && s.drawOther == 41 &&
    (match x with
     | .empty .. => s.empty == 73
     | .pair .overlap .. => s.overlap == 71
     | .pair .inclusion .. => s.includes == 70
     | .pair .equivalence .. => s.equivalent == 69) &&
    Dispatch.certify Fix04.runner x

theorem dispatch_exact (loaded : decode cli = some p) (x : Request) : dispatch p.sites x = true := by
  rw [(decode_iff.mp loaded).2.2,dispatch.eq_def,Dispatch.checked]
  cases x with
  | empty => rfl
  | pair kind => cases kind <;> rfl

def quiet (s : DispatchSites) (o : Options) : Bool :=
  (if o.printConfig then s.print.present else s.print.absent) == 23

theorem quiet_iff (loaded : decode cli = some p) (o : Options) :
    quiet p.sites o = true ↔ o.printConfig = false := by
  rw [(decode_iff.mp loaded).2.2]
  cases h : o.printConfig <;> simp [quiet,expected,h]

def select (p : Program) (cfg : NativeConfig) (fields : Startup.Parsed) : Option MatchCLI.CI :=
  let o := fields.options
  if quiet p.sites o && dispatch p.sites fields.request && decide (o.selection = defaultSelection) &&
     decide (cfg.alphabet = .ascii) then MatchCLI.configure (o.rule.getD defaultRule) cfg.ciExit.toInt
  else none

theorem select_iff (loaded : decode cli = some p) (cfg : NativeConfig)
    (fields : Startup.Parsed) (ci : MatchCLI.CI) :
    select p cfg fields = some ci ↔
      fields.options.printConfig = false ∧ fields.options.selection = defaultSelection ∧
      cfg.alphabet = .ascii ∧ MatchCLI.configure (fields.options.rule.getD defaultRule)
        cfg.ciExit.toInt = some ci := by
  simp only [select,dispatch_exact loaded,Bool.and_eq_true,quiet_iff loaded,decide_eq_true_eq,and_true]
  split
  · rename_i accepted
    simp [accepted.1.1,accepted.1.2,accepted.2]
  · rename_i refused
    exact ⟨fun h => (nomatch h),fun h => (refused ⟨⟨h.1,h.2.1⟩,h.2.2.1⟩).elim⟩

structure Launch where
  fields : Startup.Parsed
  cfg : NativeConfig
  ci : MatchCLI.CI

def derive (p : Program) (svc : Startup.Services) (argv : List String) (fs : Services I S) :
    Option Launch := do
  let fields ← read p.args svc argv
  let cfg ← resolve p fs fields.options
  let ci ← select p cfg fields
  return ⟨fields,cfg,ci⟩

variable {svc : Startup.Services} {argv : List String} {fs : Services I S}
  {launch : Launch} {ctx : Canonical.Context} {x : Request}

theorem derive_iff (loaded : decode cli = some p) :
    derive p svc argv fs = some launch ↔
      read p.args svc argv = some launch.fields ∧ Effective launch.cfg fs launch.fields.options ∧
      launch.fields.options.printConfig = false ∧ launch.fields.options.selection = defaultSelection ∧
      launch.cfg.alphabet = .ascii ∧ MatchCLI.configure (launch.fields.options.rule.getD defaultRule)
        launch.cfg.ciExit.toInt = some launch.ci := by
  unfold derive
  constructor
  · intro ok
    obtain ⟨fields,r,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨cfg,v,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ci,d,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact ⟨r,(resolves loaded ..).mp v,(select_iff loaded ..).mp d⟩
  · rintro ⟨parsed,writes,selected⟩
    rw [parsed]
    simp only [Bind.bind,Option.bind_some,(resolves loaded ..).mpr writes,(select_iff loaded ..).mpr selected]
    rfl

theorem derive_clap (loaded : decode cli = some p)
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (ok : derive p svc argv fs = some launch) :
    Flags.Admitted svc argv ∧ Flags.recognize argv = some launch.fields := by
  obtain ⟨sizes,plain,files,reading⟩ :=
    (read_iff loaded _ _ _).mp ((derive_iff loaded).mp ok).1
  exact ⟨⟨sizes,plain,files,clap⟩,reading⟩

theorem starts (loaded : decode cli = some p)
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (ok : derive p svc argv fs = some launch) (fmt : MatchRelG3CliEndpoint.Format I S) :
    Startup.start svc argv fs fmt = some (.ok (launch.fields,launch.cfg,ByteArray.empty)) := by
  obtain ⟨ordinary,typed⟩ := derive_clap loaded clap ok
  obtain ⟨_,writes,silent,_⟩ := (derive_iff loaded).mp ok
  exact (Startup.start_exact (Flags.decoded ordinary typed) silent).mpr writes

/-- Equality of the effective values suffices because converting the six
machine fields to natural and signed values is injective. -/
theorem identical {a b : NativeConfig} (eq : a.values = b.values) : a = b := by
  rw [← Config.native_values a,← Config.native_values b,eq]

theorem ci_identical {a b : MatchCLI.CI} (r : a.rule = b.rule) (v : a.value = b.value) : a = b := by
  cases a; cases b; cases r; cases v; rfl

def agrees (ctx : Canonical.Context) (x : Request) (l : Launch) : Bool :=
  decide (l.fields.request = x ∧ l.cfg.values = ctx.cfg.values ∧
    ctx.options.json = l.fields.options.json ∧ ctx.options.stats = l.fields.options.stats ∧
    l.ci.rule = ctx.options.ci.rule ∧ l.ci.value = ctx.options.ci.value)

theorem agrees_iff : agrees ctx x launch = true ↔
    launch.fields.request = x ∧ launch.cfg = ctx.cfg ∧
    ctx.options.json = launch.fields.options.json ∧ ctx.options.stats = launch.fields.options.stats ∧
    launch.ci = ctx.options.ci := by
  rw [agrees,decide_eq_true_eq]
  constructor
  · rintro ⟨request,values,json,stats,rule,code⟩
    exact ⟨request,identical values,json,stats,ci_identical rule code⟩
  · rintro ⟨request,cfg,json,stats,ci⟩
    exact ⟨request,congrArg _ cfg,json,stats,congrArg _ ci,congrArg _ ci⟩

def check (p : Program) (ctx : Canonical.Context) (svc : Startup.Services)
    (argv : List String) (fs : Services I S) (x : Request) : Bool :=
  (derive p svc argv fs).any (agrees ctx x)

theorem check_iff :
    check p ctx svc argv fs x = true ↔
    ∃ o, derive p svc argv fs = some ⟨⟨o,x⟩,ctx.cfg,ctx.options.ci⟩ ∧
      ctx.options.json = o.json ∧ ctx.options.stats = o.stats := by
  unfold check
  cases found : derive p svc argv fs with
  | none => simp
  | some l =>
    change agrees ctx x l = true ↔ _
    rw [agrees_iff]
    obtain ⟨⟨o,y⟩,cfg,ci⟩ := l
    constructor
    · rintro ⟨req,c,val,stats,k⟩
      exact ⟨o,by simp only [Option.some.injEq,Launch.mk.injEq,Startup.Parsed.mk.injEq,
        true_and]; exact ⟨req,c,k⟩,val,stats⟩
    · rintro ⟨a,h,json,stats⟩
      cases h
      exact ⟨rfl,rfl,json,stats,rfl⟩

theorem sound (loaded : decode cli = some p)
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (ok : check p ctx svc argv fs x = true) :
    ∃ exe xs o, argv = (exe :: xs) ++ Startup.suffix x ∧
      Flags.Admitted svc argv ∧ Flags.recognize argv = some ⟨o,x⟩ ∧ o.printConfig = false ∧
      (∃ raw, (Config.load fs o.explicit).result = .ok raw ∧
        ctx.cfg.values = Config.writes o.flags raw ∧ RegexConfig.ValidConfig ctx.cfg.values) ∧
      Startup.Settings ctx.options o ctx.cfg := by
  obtain ⟨o,found,json,stats⟩ := check_iff.mp ok
  obtain ⟨src,parsed⟩ := derive_clap loaded clap found
  obtain ⟨_,writes,silent,backend,asc,ci⟩ := (derive_iff loaded).mp found
  obtain ⟨exe,xs,shape⟩ := recover parsed
  exact ⟨exe,xs,o,shape,src,parsed,silent,writes,backend,asc,json,stats,ci⟩

theorem complete (loaded : decode cli = some p) {o : Options}
    (src : Flags.Admitted svc argv) (parsed : Flags.recognize argv = some ⟨o,x⟩)
    (silent : o.printConfig = false) (writes : Effective ctx.cfg fs o)
    (settings : Startup.Settings ctx.options o ctx.cfg) : check p ctx svc argv fs x = true := by
  obtain ⟨backend,asc,json,stats,ci⟩ := settings
  exact check_iff.mpr ⟨o,(derive_iff loaded).mpr ⟨(read_iff loaded ..).mpr
    ⟨src.native,src.plain,src.probe,parsed⟩,writes,silent,backend,asc,ci⟩,json,stats⟩

theorem unique {other : Canonical.Context} {y : Request}
    (a : check p ctx svc argv fs x = true) (b : check p other svc argv fs y = true) :
    x = y ∧ ctx.cfg = other.cfg ∧ ctx.options.json = other.options.json ∧
      ctx.options.stats = other.options.stats ∧ ctx.options.ci = other.options.ci := by
  obtain ⟨o,r,j,s⟩ := check_iff.mp a
  obtain ⟨o',r',j',s'⟩ := check_iff.mp b
  have same := Option.some.inj (r.symm.trans r')
  obtain ⟨fields,cfg,ci⟩ := Launch.mk.inj same
  obtain ⟨rfl,req⟩ := Startup.Parsed.mk.inj fields
  exact ⟨req,cfg,j.trans j'.symm,s.trans s'.symm,ci⟩

theorem route (loaded : decode cli = some p) (ok : derive p svc argv fs = some launch) :
    canonical.admitted launch.cfg := by
  obtain ⟨_,⟨_,_,_,valid⟩,_,_,asc,_⟩ := (derive_iff loaded).mp ok
  exact ⟨rfl,asc,valid.2.1⟩

def context (pin : Canonical.Capture) (io : Emit.Service) (l : Launch)
    (right : canonical.admitted l.cfg) : Canonical.Context :=
  ⟨pin,canonical,l.cfg,right,⟨0,0,0⟩,⟨0,0,0⟩,fun _ => 0,
   ⟨l.fields.options.json,l.fields.options.stats,l.ci,⟨0,0,0,0,0⟩,0⟩,io⟩

theorem context_check (pin : Canonical.Capture) (io : Emit.Service)
    (right : canonical.admitted launch.cfg) (ok : derive p svc argv fs = some launch) :
    check p (context pin io launch right) svc argv fs launch.fields.request = true :=
  check_iff.mpr ⟨launch.fields.options,ok,rfl,rfl⟩

/-- The entry test is independent of the observed clock, resource planning
and service chosen for the eventual write. -/
theorem retime (ctx : Canonical.Context) (q : RegexScalarCodec.QueryInput)
    (trace : Clock.Trace) (io : Emit.Service) :
    check p { Observed.configure (QualifiedProcess.allocate ctx q) trace with io }
        svc argv fs x = check p ctx svc argv fs x := rfl

/-- Provide a startup context with no graph reserve or clock supplied by
the caller. It is ready for the planning and event-reading operations. -/
def start (p : Program) (pin : Canonical.Capture) (io : Emit.Service) (svc : Startup.Services)
    (argv : List String) (fs : Services I S) : Option (Canonical.Context × Request) := do
  let l ← derive p svc argv fs
  if h : l.cfg.alphabet = .ascii ∧ 0 < l.cfg.cap.toNat then
    some (context pin io l ⟨rfl,h⟩,l.fields.request)
  else none

variable {pin : Canonical.Capture} {io : Emit.Service}

theorem start_iff (loaded : decode cli = some p) :
    start p pin io svc argv fs = some (ctx,x) ↔
      ∃ l, ∃ h : derive p svc argv fs = some l,
        ctx = context pin io l (route loaded h) ∧ x = l.fields.request := by
  unfold start
  constructor
  · intro h
    obtain ⟨l,found,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      exact ⟨l,found,rfl,rfl⟩
    · contradiction
  · rintro ⟨l,found,rfl,rfl⟩
    have right := (route loaded found).2
    rw [found]
    simp only [Bind.bind,Option.bind_some, dite_eq_left right]

theorem start_source (loaded : decode cli = some p)
    (ok : start p pin io svc argv fs = some (ctx,x)) :
    ctx.pin = pin ∧ ctx.io = io ∧ ctx.second = ctx.first ∧
    check p ctx svc argv fs x = true := by
  obtain ⟨l,h,rfl,rfl⟩ := (start_iff loaded).mp ok
  exact ⟨rfl,rfl,rfl,context_check pin io _ h⟩

theorem original_startup (loaded : decode cli = some p)
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (ok : start p pin io svc argv fs = some (ctx,x))
    (fmt : MatchRelG3CliEndpoint.Format I S) :
    ∃ o, Startup.start svc argv fs fmt = some (.ok (⟨o,x⟩,ctx.cfg,ByteArray.empty)) ∧
      Startup.Settings ctx.options o ctx.cfg ∧ RegexConfig.ValidConfig ctx.cfg.values := by
  obtain ⟨l,h,rfl,rfl⟩ := (start_iff loaded).mp ok
  obtain ⟨_,⟨_,_,_,valid⟩,_,sel,asc,ci⟩ := (derive_iff loaded).mp h
  exact ⟨l.fields.options,starts loaded clap h fmt,⟨sel,asc,rfl,rfl,ci⟩,valid⟩

theorem opposite_order {k : RustSearchMachine.ProductQuery} {a b : String}
    (distinct : a ≠ b) (h : check p ctx svc argv fs (.pair k a b) = true)
    (other : Canonical.Context) : check p other svc argv fs (.pair k b a) = false := by
  apply Bool.eq_false_iff.mpr
  intro reversed
  exact distinct (Request.pair.inj (unique h reversed).1).2.1

theorem changed_effective (h : check p ctx svc argv fs x = true)
    (other : Canonical.Context) (edited : other.cfg.values ≠ ctx.cfg.values) :
    check p other svc argv fs x = false := by
  apply Bool.eq_false_iff.mpr
  intro otherAccepted
  exact edited (congrArg _ (unique otherAccepted h).2.1)

theorem print_excluded (loaded : decode cli = some p) {o : Options}
    (typed : Flags.recognize argv = some ⟨o,x⟩) (header : o.printConfig = true) :
    derive p svc argv fs = none := by
  cases observed : derive p svc argv fs with
  | none => rfl
  | some l =>
    obtain ⟨r,_,silent,_⟩ := (derive_iff loaded).mp observed
    have same := Option.some.inj (typed.symm.trans ((read_iff loaded ..).mp r).2.2.2)
    rw [← same] at silent
    exact (Bool.noConfusion (header.symm.trans silent))

theorem probe_excluded (loaded : decode cli = some p) {path : String}
    (last : Argv.pathToProbe argv = some path) (file : svc.isFile path = true) :
    derive p svc argv fs = none := by
  cases deriveResult : derive p svc argv fs with
  | none => rfl
  | some l =>
    have r := ((derive_iff loaded).mp deriveResult).1
    have denied := ((read_iff loaded ..).mp r).2.2.1 path last
    exact Bool.noConfusion (file.symm.trans denied)

theorem draw_excluded (loaded : decode cli = some p) (rewrite : ¬ Argv.Plain argv) :
    derive p svc argv fs = none := by
  cases h : derive p svc argv fs with
  | none => rfl
  | some l => exact (rewrite ((read_iff loaded ..).mp ((derive_iff loaded).mp h).1).2.1).elim

/-- Moving whole option blocks never changes the argument supplied to
the file service, even for an empty or reserved final operand. -/
theorem suffix_probe (exe : String) (xs ys : List String) (x : Request) :
    Argv.pathToProbe ((exe :: xs) ++ Startup.suffix x) =
    Argv.pathToProbe ((exe :: ys) ++ Startup.suffix x) := by
  have finish (front : List String) (last : String) :
      Argv.pathToProbe ((exe :: xs) ++ (front ++ [last])) =
      Argv.pathToProbe ((exe :: ys) ++ (front ++ [last])) := by
    rw [List.cons_append,List.cons_append,← List.append_assoc,← List.append_assoc,
        Argv.path_final,Argv.path_final]
  cases x with
  | empty text => exact finish ["empty","--"] text
  | pair kind left right =>
    cases kind with
    | inclusion => exact finish ["includes","--",left] right
    | overlap => exact finish ["overlap","--",left] right
    | equivalence => exact finish ["equivalent","--",left] right

theorem native_perm {xs ys : List String} (h : xs.Perm ys) (src : Argv.Native xs) :
    Argv.Native ys := by
  obtain ⟨program,vector,strings⟩ := src
  refine ⟨?_,h.length_eq ▸ vector,fun a m => strings a (h.mem_iff.mpr m)⟩
  intro empty
  exact program (List.length_eq_zero_iff.mp (h.length_eq.trans (by rw [empty]; rfl)))

/-- No preconditions on the probe, native widths, accepted values or
uniqueness of flags. Failure on a scanned sequence is preserved too. -/
theorem read_reordered (loaded : decode cli = some p) (svc : Startup.Services)
    (exe : String) (x : Request) {xs : List String} {as bs : List Flags.Block}
    (scanned : Flags.scan xs = some as) (perm : as.Perm bs) :
    read p.args svc ((exe :: bs.flatMap Flags.tokens) ++ Startup.suffix x) =
    read p.args svc ((exe :: xs) ++ Startup.suffix x) := by
  have tokens : (bs.flatMap Flags.tokens).Perm xs := by
    conv => rhs; rw [← (Flags.scan_sound scanned).1]
    exact perm.symm.flatMap_right _
  have same := (tokens.cons exe).append_right (Startup.suffix x)
  apply Option.ext
  intro fields
  rw [read_iff loaded,read_iff loaded,suffix_probe exe _ xs,
    Flags.recognize_reordered exe x scanned perm]
  have sizes := Iff.intro (native_perm same) (native_perm same.symm)
  rw [sizes]
  simp only [Argv.Plain,same.mem_iff]

theorem derive_reordered (loaded : decode cli = some p) (svc : Startup.Services)
    (fs : Services I S) (exe : String) (x : Request) {xs : List String} {as bs : List Flags.Block}
    (scanned : Flags.scan xs = some as) (perm : as.Perm bs) :
    derive p svc ((exe :: bs.flatMap Flags.tokens) ++ Startup.suffix x) fs =
    derive p svc ((exe :: xs) ++ Startup.suffix x) fs := by
  unfold derive
  rw [read_reordered loaded svc exe x scanned perm]

/-- The executable comparison, including its failure cases, is determined
before invoking the external parser contract. -/
theorem check_exact (loaded : decode cli = some p) :
    check p ctx svc argv fs x = true ↔
    ∃ o, read p.args svc argv = some ⟨o,x⟩ ∧ o.printConfig = false ∧
      Effective ctx.cfg fs o ∧ Startup.Settings ctx.options o ctx.cfg := by
  rw [check_iff]
  constructor
  · rintro ⟨o,derived,json,stats⟩
    obtain ⟨input,eff,silent,sel,asc,ci⟩ := (derive_iff loaded).mp derived
    exact ⟨o,input,silent,eff,sel,asc,json,stats,ci⟩
  · rintro ⟨o,input,silent,eff,sel,asc,json,stats,ci⟩
    exact ⟨o,(derive_iff loaded).mpr ⟨input,eff,silent,sel,asc,ci⟩,json,stats⟩

theorem incompatible (loaded : decode cli = some p) {o : Options}
    (typed : Flags.recognize argv = some ⟨o,x⟩)
    (bad : ¬ (Effective ctx.cfg fs o ∧ Startup.Settings ctx.options o ctx.cfg)) :
    check p ctx svc argv fs x = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨other,input,_,same⟩ := (check_exact loaded).mp ok
  have h := ((read_iff loaded ..).mp input).2.2.2
  obtain ⟨rfl,_⟩ := Startup.Parsed.mk.inj (Option.some.inj (typed.symm.trans h))
  exact bad same

theorem changed_policy (h : check p ctx svc argv fs x = true) (other : Canonical.Context)
    (mismatch : other.options.ci.rule ≠ ctx.options.ci.rule ∨
      other.options.ci.value ≠ ctx.options.ci.value) :
    check p other svc argv fs x = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have same := (unique ok h).2.2.2.2
  exact mismatch.elim (fun rule => rule (congrArg _ same)) (fun code => code (congrArg _ same))

/-- A selected file, deserialization or validation error cannot fall
through to dispatch. On the same recognized vector the service endpoint
has the corresponding configuration diagnostic. -/
theorem startup_error (loaded : decode cli = some p)
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    {o : Options} (parsed : read p.args svc argv = some ⟨o,x⟩)
    {e} (bad : Config.resolved (Startup.configInput o) fs = .error e)
    (fmt : MatchRelG3CliEndpoint.Format I S) :
    derive p svc argv fs = none ∧
      Startup.start svc argv fs fmt = some (.error (Config.rejected fmt e)) := by
  obtain ⟨sizes,plain,probe,typed⟩ := (read_iff loaded ..).mp parsed
  constructor
  · unfold derive
    rw [parsed]
    simp only [Bind.bind,Option.bind_some,resolve_failed loaded bad,Option.bind_none]
  · exact Startup.start_error (Flags.decoded ⟨sizes,plain,probe,clap⟩ typed) bad

end RegexRel.SourceRelation.Checked.Entry
