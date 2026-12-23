module

public import RegexRel.SourceRelation.Checked.ReportContinuation

/-! JSON serialization failure drops the live report without a draft.
Either timing edit failure first drops the initialized draft. Both paths
pass the residual to main. Successful edits hand the finalized bytes to
publication and leave the report available to the CI policy. The
serializer supplies its ordinary result and its Display message. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.RenderContinuation

open SourceMatch
open MatchJSON (lit)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Code where
  source : Nat
  serialOK : Nat
  serialError : Nat
  draft : Nat
  draftBorrow : Nat
  firstOK : Nat
  firstError : Nat
  lastOK : Nat
  lastError : Nat
  serialCleanup : Nat
  firstCleanup : Nat
  lastCleanup : Nat
  cleanup : List Nat
  deriving DecidableEq, Repr

def canonical : Code :=
  ⟨99,93,94,138,138,100,101,104,105,135,134,134,[138,135,99,136]⟩

def canonical04 : Code :=
  ⟨99,93,94,138,138,100,101,104,105,133,132,132,[138,133,99,134]⟩

def read (cli : String) : Option Code := (do
  let rows := (Artifact.rows cli).toArray
  let [source,serialOK,serialError,draft,draftBorrow,firstOK,firstError,lastOK,lastError,
      serialCleanup,firstCleanup,lastCleanup,draftDrop,next,reportDrop,tail] ←
    CallRoute.lines rows [
      (17494, "        _142 = &_§;"),
      (17495, "        _141 = serde_json::to_string_pretty::<regexrel::Report>(copy _142) -> [return: bb90, unwind unreachable];"),
      (17499, "        _140 = Result::<std::string::String, serde_json::Error>::map_err::<(u8, std::string::String), {closure@src/main.rs:554:70: 554:77}>(move _141, const ZeroSized: {closure@src/main.rs:554:70: 554:77}) -> [return: bb91, unwind unreachable];"),
      (17503, "        _139 = <Result<std::string::String, (u8, std::string::String)> as Try>::branch(move _140) -> [return: bb92, unwind unreachable];"),
      (17507, "        _143 = discriminant(_139);"),
      (17508, "        switchInt(move _143) -> [0: bb§, 1: bb§, otherwise: bb5];"),
      (17511, "    bb93: {"),
      (17512, "        _145 = move ((_139 as Continue).0: std::string::String);"),
      (17513, "        _§ = move _145;"),
      (17535, "        _154 = &mut _§;"),
      (17536, "        _155 = const \"rendering_ms\";"),
      (17538, "        _153 = patch_json_number(copy _154, move _155, copy _135, move _156) -> [return: bb98, unwind unreachable];"),
      (17542, "        _152 = <Result<(), (u8, std::string::String)> as Try>::branch(move _153) -> [return: bb99, unwind unreachable];"),
      (17546, "        _157 = discriminant(_152);"),
      (17547, "        switchInt(move _157) -> [0: bb§, 1: bb§, otherwise: bb5];"),
      (17551, "        _161 = &mut _138;"),
      (17552, "        _162 = const \"total_ms\";"),
      (17554, "        _160 = patch_json_number(copy _161, move _162, copy _136, move _163) -> [return: bb102, unwind unreachable];"),
      (17563, "        _159 = <Result<(), (u8, std::string::String)> as Try>::branch(move _160) -> [return: bb103, unwind unreachable];"),
      (17567, "        _164 = discriminant(_159);"),
      (17568, "        switchInt(move _164) -> [0: bb§, 1: bb§, otherwise: bb5];"),
      (17518, "    bb94: {"),
      (17519, "        _144 = move ((_139 as Break).0: std::result::Result<!, (u8, std::string::String)>);"),
      (17520, "        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _144) -> [return: bb§, unwind unreachable];"),
      (17557, "    bb101: {"),
      (17558, "        _158 = move ((_152 as Break).0: std::result::Result<!, (u8, std::string::String)>);"),
      (17559, "        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _158) -> [return: bb§, unwind unreachable];"),
      (17578, "    bb105: {"),
      (17579, "        _165 = move ((_159 as Break).0: std::result::Result<!, (u8, std::string::String)>);"),
      (17580, "        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _165) -> [return: bb§, unwind unreachable];"),
      (17726, "    bb134: {"),
      (17727, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (17730, "    bb135: {"),
      (17731, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (18055, "fn run::{closure#3}(_1: {closure@src/main.rs:554:70: 554:77}, _2: serde_json::Error) -> (u8, std::string::String) {"),
      (18076, "        _7 = &_2;"),
      (18077, "        _6 = (move _7,);"),
      (18078, "        _12 = no_retag copy (_6.0: &serde_json::Error);"),
      (18079, "        _9 = core::fmt::rt::Argument::<'_>::new_display::<serde_json::Error>(copy _12) -> [return: bb1, unwind unreachable];"),
      (18083, "        _8 = [move _9];"),
      (18084, r#"        _10 = const b"%internal error while rendering JSON: \xc0\x00";"#),
      (18085, "        _11 = &_8;"),
      (18086, "        _5 = Arguments::<'_>::new::<40, 1>(move _10, copy _11) -> [return: bb2, unwind unreachable];"),
      (18090, "        _4 = format(move _5) -> [return: bb3, unwind unreachable];"),
      (18094, "        _3 = must_use::<std::string::String>(move _4) -> [return: bb4, unwind unreachable];"),
      (18098, "        _0 = (const INTERNAL_ERROR_EXIT, move _3);"),
      (18099, "        drop(_2) -> [return: bb5, unwind unreachable];"),
      (18103, "        return;")] | none
  return ⟨source,serialOK,serialError,draft,draftBorrow,firstOK,firstError,lastOK,lastError,
    serialCleanup,firstCleanup,lastCleanup,[draftDrop,next,reportDrop,tail]⟩)
  <|> (do
    let rows := (Artifact.rows cli).toArray
    guard ((CliFix04.checkedCode rows.toList 26049).isSome)
    let [source,serialOK,serialError,draft,draftBorrow,firstOK,firstError,lastOK,lastError,
        serialCleanup,firstCleanup,lastCleanup,draftDrop,next,reportDrop,tail] ← CallRoute.lines rows [
      (26912, r#"        _142 = &_§;"#),
      (26913, r#"        _141 = serde_json::to_string_pretty::<regexrel::Report>(copy _142) -> [return: bb90, unwind unreachable];"#),
      (26917, r#"        _140 = Result::<std::string::String, serde_json::Error>::map_err::<(u8, std::string::String), {closure@src/main.rs:554:70: 554:77}>(move _141, const ZeroSized: {closure@src/main.rs:554:70: 554:77}) -> [return: bb91, unwind unreachable];"#),
      (26921, r#"        _139 = <Result<std::string::String, (u8, std::string::String)> as Try>::branch(move _140) -> [return: bb92, unwind unreachable];"#),
      (26925, r#"        _143 = discriminant(_139);"#),
      (26926, r#"        switchInt(move _143) -> [0: bb§, 1: bb§, otherwise: bb5];"#),
      (26929, r#"    bb93: {"#),
      (26930, r#"        _145 = move ((_139 as Continue).0: std::string::String);"#),
      (26931, r#"        _§ = move _145;"#),
      (26953, r#"        _154 = &mut _§;"#),
      (26954, r#"        _155 = const "rendering_ms";"#),
      (26956, r#"        _153 = patch_json_number(copy _154, move _155, copy _135, move _156) -> [return: bb98, unwind unreachable];"#),
      (26960, r#"        _152 = <Result<(), (u8, std::string::String)> as Try>::branch(move _153) -> [return: bb99, unwind unreachable];"#),
      (26964, r#"        _157 = discriminant(_152);"#),
      (26965, r#"        switchInt(move _157) -> [0: bb§, 1: bb§, otherwise: bb5];"#),
      (26969, r#"        _161 = &mut _138;"#),
      (26970, r#"        _162 = const "total_ms";"#),
      (26972, r#"        _160 = patch_json_number(copy _161, move _162, copy _136, move _163) -> [return: bb102, unwind unreachable];"#),
      (26981, r#"        _159 = <Result<(), (u8, std::string::String)> as Try>::branch(move _160) -> [return: bb103, unwind unreachable];"#),
      (26985, r#"        _164 = discriminant(_159);"#),
      (26986, r#"        switchInt(move _164) -> [0: bb§, 1: bb§, otherwise: bb5];"#),
      (26936, r#"    bb94: {"#),
      (26937, r#"        _144 = move ((_139 as Break).0: std::result::Result<!, (u8, std::string::String)>);"#),
      (26938, r#"        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _144) -> [return: bb§, unwind unreachable];"#),
      (26975, r#"    bb101: {"#),
      (26976, r#"        _158 = move ((_152 as Break).0: std::result::Result<!, (u8, std::string::String)>);"#),
      (26977, r#"        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _158) -> [return: bb§, unwind unreachable];"#),
      (26996, r#"    bb105: {"#),
      (26997, r#"        _165 = move ((_159 as Break).0: std::result::Result<!, (u8, std::string::String)>);"#),
      (26998, r#"        _0 = <Result<u8, (u8, std::string::String)> as FromResidual<Result<!, (u8, std::string::String)>>>::from_residual(copy _165) -> [return: bb§, unwind unreachable];"#),
      (27132, r#"    bb132: {"#),
      (27133, r#"        drop(_§) -> [return: bb§, unwind unreachable];"#),
      (27136, r#"    bb133: {"#),
      (27137, r#"        drop(_§) -> [return: bb§, unwind unreachable];"#),
      (18055, "fn run::{closure#3}(_1: {closure@src/main.rs:554:70: 554:77}, _2: serde_json::Error) -> (u8, std::string::String) {"),
      (18076, "        _7 = &_2;"),
      (18077, "        _6 = (move _7,);"),
      (18078, "        _12 = no_retag copy (_6.0: &serde_json::Error);"),
      (18079, "        _9 = core::fmt::rt::Argument::<'_>::new_display::<serde_json::Error>(copy _12) -> [return: bb1, unwind unreachable];"),
      (18083, "        _8 = [move _9];"),
      (18084, r#"        _10 = const b"%internal error while rendering JSON: \xc0\x00";"#),
      (18085, "        _11 = &_8;"),
      (18086, "        _5 = Arguments::<'_>::new::<40, 1>(move _10, copy _11) -> [return: bb2, unwind unreachable];"),
      (18090, "        _4 = format(move _5) -> [return: bb3, unwind unreachable];"),
      (18094, "        _3 = must_use::<std::string::String>(move _4) -> [return: bb4, unwind unreachable];"),
      (18098, "        _0 = (const INTERNAL_ERROR_EXIT, move _3);"),
      (18099, "        drop(_2) -> [return: bb5, unwind unreachable];"),
      (18103, "        return;")] | none
    return ⟨source,serialOK,serialError,draft,draftBorrow,firstOK,firstError,lastOK,lastError,
        serialCleanup,firstCleanup,lastCleanup,[draftDrop,next,reportDrop,tail]⟩)

structure Image (mir cli : String) where
  returnCode : ReportContinuation.Image mir cli
  code : Code
  source : read cli = some code
  exactCode : code = canonical ∨ code = canonical04

def decode (mir cli : String) : Option (Image mir cli) :=
  match h : read cli with
  | none => none
  | some code =>
    if same : code = canonical ∨ code = canonical04 then do
      let returnCode ← ReportContinuation.decode mir cli
      return ⟨returnCode,code,h,same⟩
    else none

inductive Effect where
  | ready (bytes : ByteArray) (owner : Nat)
  | terminated (seen : Delivery.Seen) (released : List Nat)

structure Times where
  old : Nat
  new : Nat
  oldTotal : Nat
  newTotal : Nat

/-- A patch error has a live draft to release. Serialization failure
enters at the next block, where only report and outer owners remain. -/
def cleanup (code : Code) (outer : ReportContinuation.Code)
    (header : ByteArray) (owner pc : Nat) (draft : Option Nat) (error : UInt8 × String) :
    Option Effect := do
  let (live, nexts, steps) ← match pc, draft with
    | 134, some slot => some ([slot,owner],[135,136],code.cleanup)
    | 135, none => some ([owner],[136],code.cleanup.drop 2)
    | 132, some slot => some ([slot,owner],[133,134],code.cleanup)
    | 133, none => some ([owner],[134],code.cleanup.drop 2)
    | _, _ => none
  guard (CallRoute.release live nexts steps)
  guard (CallRoute.release [94,1] [137,138] outer.route.cleanup ||
    CallRoute.release [94,1] [135,136] outer.route.cleanup)
  let seen ← ReportContinuation.mainError outer.main header error
  return .terminated seen (live ++ [94,1])

def execute (code : Code) (outer : ReportContinuation.Code) (header : ByteArray)
    (owner : Nat) (serialized : Except String ByteArray) (times : Times) : Option Effect := do
  guard (owner == code.source)
  match serialized with
  | .error message =>
    guard (code.serialError == 94)
    cleanup code outer header owner code.serialCleanup none
      (outer.diagnostic.exit, "internal error while rendering JSON: " ++ message)
  | .ok bytes =>
    guard (code.serialOK == 93 && code.draft == code.draftBorrow)
    match ← JsonOut.edit "rendering_ms" times.old times.new bytes with
    | .error err =>
      guard (code.firstError == 101)
      cleanup code outer header owner code.firstCleanup (some code.draft) (err.code,String.ofList err.message)
    | .ok first =>
      guard (code.firstOK == 100)
      match ← JsonOut.edit "total_ms" times.oldTotal times.newTotal first with
      | .error err =>
        guard (code.lastError == 105)
        cleanup code outer header owner code.lastCleanup (some code.draft) (err.code,String.ofList err.message)
      | .ok final =>
        guard (code.lastOK == 104)
        return .ready (final ++ "\n".toUTF8) owner

def run {mir cli : String} (image : Image mir cli) (header : ByteArray)
    (entry : ReportContinuation.Exit) (serialize : AuxRoute.ReportFields → Except String ByteArray)
    (times : Times) : Option Effect :=
  match entry with
  | .publish _ fields owner => execute image.code image.returnCode.code header owner (serialize fields) times
  | _ => none

theorem serializer_residual {mir cli : String} (image : Image mir cli) (header : ByteArray)
    (times : Times) (msg : String) :
    execute image.code image.returnCode.code header 99 (.error msg) times =
      some (.terminated ⟨.exit 3,header,("internal error while rendering JSON: " ++ msg ++ "\n").toUTF8⟩
        [99,94,1]) := by
  rcases image.exactCode with first | first <;>
    rcases image.returnCode.exactCode with second | second <;> rw [first,second] <;> rfl

theorem first_patch_residual {mir cli : String} (image : Image mir cli) (header : ByteArray)
    (times : Times) (bytes : ByteArray) (err : MatchRelG3CliControl.RunError)
    (failed : JsonOut.edit "rendering_ms" times.old times.new bytes = some (.error err)) :
    execute image.code image.returnCode.code header 99 (.ok bytes) times =
      some (.terminated ⟨.exit err.code,header,(String.ofList err.message ++ "\n").toUTF8⟩
        [138,99,94,1]) := by
  rcases image.exactCode with first | first <;>
    rcases image.returnCode.exactCode with second | second <;> rw [first,second] <;>
    simp only [execute,canonical,canonical04,guard,beq_self_eq_true,↓reduceIte,
      Bind.bind,Option.bind_some,failed] <;> rfl

theorem last_patch_residual {mir cli : String} (image : Image mir cli) (header : ByteArray)
    (times : Times) (bytes first : ByteArray) (err : MatchRelG3CliControl.RunError)
    (edited : JsonOut.edit "rendering_ms" times.old times.new bytes = some (.ok first))
    (failed : JsonOut.edit "total_ms" times.oldTotal times.newTotal first = some (.error err)) :
    execute image.code image.returnCode.code header 99 (.ok bytes) times =
      some (.terminated ⟨.exit err.code,header,(String.ofList err.message ++ "\n").toUTF8⟩
        [138,99,94,1]) := by
  rcases image.exactCode with first | first <;>
    rcases image.returnCode.exactCode with second | second <;> rw [first,second] <;>
    simp only [execute,canonical,canonical04,guard,beq_self_eq_true,↓reduceIte,
      Bind.bind,Option.bind_some,edited,failed] <;> rfl

theorem json_ready {mir cli : String} (image : Image mir cli) (header : ByteArray)
    (times : Times) (bytes first final : ByteArray)
    (edited : JsonOut.edit "rendering_ms" times.old times.new bytes = some (.ok first))
    (complete : JsonOut.edit "total_ms" times.oldTotal times.newTotal first = some (.ok final)) :
    execute image.code image.returnCode.code header 99 (.ok bytes) times =
      some (.ready (final ++ "\n".toUTF8) 99) := by
  rcases image.exactCode with first | first <;>
    rcases image.returnCode.exactCode with second | second <;> rw [first,second] <;>
    simp only [execute,canonical,canonical04,guard,beq_self_eq_true,↓reduceIte,
      Bind.bind,Option.bind_some,edited,complete] <;> rfl

end RegexRel.SourceRelation.Checked.RenderContinuation
