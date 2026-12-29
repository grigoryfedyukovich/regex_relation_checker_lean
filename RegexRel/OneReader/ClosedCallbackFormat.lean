import RegexRel.OneReader.ClosedCallbackIterator
import RegexRel.RustUnicodeSearchClassifier

namespace RegexRel.OneReader.ClosedCallbacks

def intoStringName := "<impl Into<String> as Into<std::string::String>>::into"
def alphabetArgumentName := "core::fmt::rt::Argument::<'_>::new_debug::<Alphabet>"
def formatName := "format"
def alphabetFmtName := "config::<impl at src/config.rs:7:23: 7:28>::fmt"
def queryFmtName := "analysis::<impl at src/analysis.rs:15:23: 15:28>::fmt"

def intoString (args : List Val) (s : Store) : Protocol :=
  match args with
  | [v@(.str _)] => .returnValue v s
  | _ => .refuse

/-- Creating an argument stores the borrow. The callback runs when
`format` consumes the argument, so intervening effects remain visible. -/
def alphabetArgument (args : List Val) (s : Store) : Protocol :=
  match args with
  | [r] =>
    match readRef s r with
    | some (.node "Ascii" []) | some (.node "Unicode" []) =>
        .returnValue (.node "DebugAlphabet" [r]) s
    | _ => .refuse
  | _ => .refuse

/-- External scalar rendering supplies the Rust Debug representation for
a char. First-party Debug has its own checked request in `formatProgram`. -/
structure ScalarFormat where
  debugChar : Char → String
  displayUnsigned : Nat → String

/-- The source classifier used by Rust Debug and the decimal wire format
used by the checked report assumptions. -/
def pinnedScalarFormat : ScalarFormat where
  debugChar c :=
    let value := RustDebugChar.ofChar c
    String.ofList (RustDebugChar.encode (RustUnicodeSearchClassifier.binaryPolicy value) value)
  displayUnsigned n := String.ofList (Nat.toDigits 10 n)

def ordinaryFormat (services : ScalarFormat) (s : Store) (kind : String) (r : Val) : Option String := do
  match kind, ← readRef s r with
  | "DisplayUsize", .nat n | "DisplayU64", .nat n =>
    guard (n < 2^64)
    return services.displayUnsigned n
  | "DisplayBool", .bool b => return toString b
  | _, _ => none

def mismatchTemplate :=
  "b\"\\x06match(\\xc0\\x0b) reported \\xc0\\x21 but independent NFA replay says \\xc0\\x00"
def binaryValidationTemplate :=
  "b\"\\x08witness \\xc0\\x12 replayed as left=\\xc0\\x08, right=\\xc0\\x00"
def emptyValidationTemplate :=
  "b\"\\x08witness \\xc0\\x1f did not replay in the language\\x00"

def formatProgram (services : ScalarFormat) (id : Nat) (args : List Val) (s : Store) : Protocol :=
  match args with
  | [.node "FmtArgs" [v@(.str _)]] | [.node "Arguments" [v@(.str _)]] => .returnValue v s
  | [.node "format" [.char c]] =>
      .returnValue (.str ("unexpected character " ++ services.debugChar c)) s
  | [.node "format" [.nat n]] =>
      .returnValue (.str ("group nesting exceeds the supported limit of " ++ toString n)) s
  | [.node "FmtArgs" [.str pre,.str post,.node "DebugAlphabet" [r]]] =>
    .request id alphabetFmtName [r] s fun result after =>
      match result with
      | .str text => .returnValue (.str (pre ++ text ++ post)) after
      | _ => .refuse
  | [.node "FmtArgs" [.str pre,.str post,.node "DebugQuery" [r]]] =>
    .request id queryFmtName [r] s fun result after =>
      match result with
      | .str text => .returnValue (.str (pre ++ text ++ post)) after
      | _ => .refuse
  | [.node "FmtArgs" [.str pre,.str post,.node kind [r]]] =>
    Protocol.ofResult ((ordinaryFormat services s kind r).map (fun text => (.str (pre ++ text ++ post),s)))
  | [a@(.node "arguments" [.str template,.node "[]" fields])] =>
    match fields with
    | [.node "debug" [.str _],.node "display" [.bool _],.node "display" [.bool _]] =>
      if template = mismatchTemplate ∨ template = binaryValidationTemplate then
        .returnValue (.node "String" [a]) s
      else .refuse
    | [.node "debug" [.str _]] =>
      if template = emptyValidationTemplate then .returnValue (.node "String" [a]) s else .refuse
    | _ => .refuse
  | _ => .refuse

theorem formatAlphabet_request (services : ScalarFormat) (invoke : Nat → Invoke)
    (id : Nat) (pre post : String) (r : Val) (s t : Store) (text : String)
    (answer : invoke id alphabetFmtName [r] s = some (.str text,t)) :
    (formatProgram services id [.node "FmtArgs" [.str pre,.str post,.node "DebugAlphabet" [r]]] s).run invoke =
      some (.str (pre ++ text ++ post),t,[⟨id,alphabetFmtName,[r],s,.str text,t⟩]) := by
  simp [formatProgram, Protocol.run, answer]

theorem alphabetArgument_no_callback (invoke : Nat → Invoke) (ref : Val) (s : Store)
    (held : readRef s ref = some (.node "Ascii" []) ∨ readRef s ref = some (.node "Unicode" [])) :
    (alphabetArgument [ref] s).run invoke = some (.node "DebugAlphabet" [ref],s,[]) := by
  rcases held with held | held <;> simp [alphabetArgument, held, Protocol.run]

end RegexRel.OneReader.ClosedCallbacks
