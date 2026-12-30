import RegexRel.OneReader.LinkedBodies

/-! Error construction and hint replacement from the common Rust frontend.
The string conversions and successful drop use E3 contracts; the code is read
and executed with the same interpreter as the Match worker. -/
namespace RegexRel.OneReader.FrontendErrors
open LinkedBodies (Capture)
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private def l (n : Nat) : Loc := ⟨n,[]⟩
private def lf (n f : Nat) : Loc := ⟨n,[.field f]⟩
private def a (n : Nat) : Arg := .at (l n)
private def af (n f : Nat) : Arg := .at (lf n f)

def newCapture : Capture := ⟨53573, 53583, "fn parser::<impl at src/parser.rs:24:1: 24:19>::new(_1: FrontendErrorKind, _2: impl Into<String>, _3: Span) -> FrontendError {", [
  ([], "_4 = <impl Into<String> as Into<std::string::String>>::into(copy _2) -> [return: bb1, unwind unreachable];"),
  (["_5 = copy (_3.0: usize);", "_6 = copy (_3.1: usize);", "_7 = std::option::Option::<std::string::String>::None;", "_0 = FrontendError { kind: copy _1, message: move _4, span_start: move _5, span_end: move _6, hint: move _7 };"], "return;")]⟩
def newCode : List Code := [⟨[], .call ⟨4,[]⟩ "<impl Into<String> as Into<std::string::String>>::into" [a 2] 1⟩,
   ⟨[(l 5,.use (af 3 0)),(l 6,.use (af 3 1)),(l 7,.make "None" []),
    (l 0,.make "FrontendError" [a 1,a 4,a 5,a 6,a 7])],.ret⟩]
#guard newCode.length == 2
#guard decide (compile newCapture.text = some newCode)
def newCheck (img : Array String) : Bool := newCapture.check img && decide (compile newCapture.text = some newCode)

def syntaxCapture : Capture := ⟨53596, 53602, "fn parser::<impl at src/parser.rs:24:1: 24:19>::syntax(_1: impl Into<String>, _2: Span) -> FrontendError {", [
  (["_3 = FrontendErrorKind::Syntax;"], "_0 = FrontendError::new::<impl Into<String>>(move _3, copy _1, copy _2) -> [return: bb1, unwind unreachable];"),
  ([], "return;")]⟩
def syntaxCode : List Code := [⟨[(l 3,.make "Syntax" [])], .call (l 0) "FrontendError::new::<impl Into<String>>" [a 3,a 1,a 2] 1⟩,⟨[],.ret⟩]
#guard syntaxCode.length == 2
#guard decide (compile syntaxCapture.text = some syntaxCode)
def syntaxCheck (img : Array String) : Bool := syntaxCapture.check img && decide (compile syntaxCapture.text = some syntaxCode)

def unsupportedCapture : Capture := ⟨53612, 53618, "fn parser::<impl at src/parser.rs:24:1: 24:19>::unsupported(_1: impl Into<String>, _2: Span) -> FrontendError {", [
  (["_3 = FrontendErrorKind::Unsupported;"], "_0 = FrontendError::new::<impl Into<String>>(move _3, copy _1, copy _2) -> [return: bb1, unwind unreachable];"),
  ([], "return;")]⟩
def unsupportedCode : List Code := [⟨[(l 3,.make "Unsupported" [])], .call (l 0) "FrontendError::new::<impl Into<String>>" [a 3,a 1,a 2] 1⟩,⟨[],.ret⟩]
#guard unsupportedCode.length == 2
#guard decide (compile unsupportedCapture.text = some unsupportedCode)
def unsupportedCheck (img : Array String) : Bool := unsupportedCapture.check img && decide (compile unsupportedCapture.text = some unsupportedCode)

def hintCapture : Capture := ⟨53628, 53635, "fn parser::<impl at src/parser.rs:24:1: 24:19>::with_hint(_1: FrontendError, _2: impl Into<String>) -> FrontendError {", [
  ([], "_4 = <impl Into<String> as Into<std::string::String>>::into(copy _2) -> [return: bb1, unwind unreachable];"),
  (["_3 = std::option::Option::<std::string::String>::Some(move _4);"], "drop((_1.4: std::option::Option<std::string::String>)) -> [return: bb2, unwind unreachable];"),
  (["(_1.4: std::option::Option<std::string::String>) = move _3;", "_0 = move _1;"], "return;")]⟩
def hintCode : List Code := [⟨[], .call (l 4) "<impl Into<String> as Into<std::string::String>>::into" [a 2] 1⟩,
    ⟨[(l 3,.make "Some" [a 4])],.drop (lf 1 4) 2⟩,
    ⟨[(lf 1 4,.use (a 3)),(l 0,.use (a 1))],.ret⟩]
#guard hintCode.length == 3
#guard decide (compile hintCapture.text = some hintCode)
def hintCheck (img : Array String) : Bool := hintCapture.check img && decide (compile hintCapture.text = some hintCode)

def defaultHintCapture : Capture := ⟨53651, 53660, "fn parser::<impl at src/parser.rs:24:1: 24:19>::with_default_hint(_1: FrontendError) -> FrontendError {", [
  (["_3 = &(_1.4: std::option::Option<std::string::String>);"], "_2 = std::option::Option::<std::string::String>::is_none(move _3) -> [return: bb1, unwind unreachable];"),
  ([], "switchInt(move _2) -> [0: bb5, otherwise: bb2];"),
  (["_6 = const \"run 'regexrel syntax' for the supported subset\";"], "_5 = <str as ToOwned>::to_owned(move _6) -> [return: bb3, unwind unreachable];"),
  (["_4 = std::option::Option::<std::string::String>::Some(move _5);"], "drop((_1.4: std::option::Option<std::string::String>)) -> [return: bb4, unwind unreachable];"),
  (["(_1.4: std::option::Option<std::string::String>) = move _4;"], "goto -> bb5;"),
  (["_0 = move _1;"], "return;")]⟩
def defaultHintCode : List Code := [⟨[(l 3,.ref (lf 1 4))], .call (l 2) "std::option::Option::<std::string::String>::is_none" [a 3] 1⟩,
   ⟨[],.switch (a 2) [(0,5)] (some 2)⟩,
   ⟨[(l 6,.use (.str "run 'regexrel syntax' for the supported subset"))], .call (l 5) "<str as ToOwned>::to_owned" [a 6] 3⟩,
   ⟨[(l 4,.make "Some" [a 5])],.drop (lf 1 4) 4⟩,
   ⟨[(lf 1 4,.use (a 4))],.goto 5⟩,
   ⟨[(l 0,.use (a 1))],.ret⟩]
#guard defaultHintCode.length == 6
#guard decide (compile defaultHintCapture.text = some defaultHintCode)
def defaultHintCheck (img : Array String) : Bool := defaultHintCapture.check img && decide (compile defaultHintCapture.text = some defaultHintCode)

def span (start stop : Nat) : Val := .node "Span" [.nat start,.nat stop]
def absent : Val := .node "None" []
def present (msg : String) : Val := .node "Some" [.str msg]
def error (kind : Val) (msg : String) (start stop : Nat) (hint : Val) : Val :=
  .node "FrontendError" [kind,.str msg,.nat start,.nat stop,hint]
def frame (args : List Val) : Store := fun n => if n = 0 then .released else args[n-1]?.getD .released
def dropLog : Nat := 100

/-- String conversion and retirement of the old optional hint. The log is
local to the callee; publishing this log is separate from allocating bytes. -/
def services : World where
  tagNumber := fun _ => 0
  const := fun _ => none
  call := fun n args s => match n,args with
    | "<impl Into<String> as Into<std::string::String>>::into", [.str a]
    | "<str as ToOwned>::to_owned", [.str a] => some (.str a,s)
    | "std::option::Option::<std::string::String>::is_none", [.ref r p] =>
      match sub (s r) p with
      | some (.node "None" []) => some (.bool true,s)
      | some (.node "Some" [.str _]) => some (.bool false,s)
      | _ => none
    | "@drop", [.ref 1 [4],v] => some (.node "()" [],s.set dropLog v)
    | _,_ => none

def observe (w : World) (code : List Code) (fuel : Nat) (args : List Val) : Option (Val × Val) :=
  (run w code fuel 0 (frame args)).map fun s => (s 0,s dropLog)

def construct (img : Array String) (kind : Val) (msg : String) (sp : Val) : Option Val :=
  if newCheck img then (observe services newCode 2 [kind,.str msg,sp]).map Prod.fst else none

theorem new_exact {img : Array String} (ok : newCheck img = true)
    (kind : Val) (msg : String) (start stop : Nat) :
    construct img kind msg (span start stop) = some (error kind msg start stop absent) := by
  simp only [construct,ok,↓reduceIte]
  rfl

def constructorWorld (img : Array String) : World :=
  { services with call := fun n args s => match n,args with
      | "FrontendError::new::<impl Into<String>>", [kind,.str msg,sp] =>
        (construct img kind msg sp).map (·,s)
      | _,_ => services.call n args s }

def syntaxError (img : Array String) (msg : String) (sp : Val) : Option Val :=
  if syntaxCheck img then (observe (constructorWorld img) syntaxCode 2 [.str msg,sp]).map Prod.fst else none
def unsupported (img : Array String) (msg : String) (sp : Val) : Option Val :=
  if unsupportedCheck img then (observe (constructorWorld img) unsupportedCode 2 [.str msg,sp]).map Prod.fst else none

theorem syntax_exact {img : Array String} (newOk : newCheck img = true) (ok : syntaxCheck img = true)
    (msg : String) (start stop : Nat) :
    syntaxError img msg (span start stop) = some (error (.node "Syntax" []) msg start stop absent) := by
  simp only [syntaxError,ok,↓reduceIte]
  have eq := new_exact newOk (.node "Syntax" []) msg start stop
  simp [observe, syntaxCode,run,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,constructorWorld,frame,Store.set,l,a,eq]

theorem unsupported_exact {img : Array String} (newOk : newCheck img = true) (ok : unsupportedCheck img = true)
    (msg : String) (start stop : Nat) :
    unsupported img msg (span start stop) = some (error (.node "Unsupported" []) msg start stop absent) := by
  simp only [unsupported,ok,↓reduceIte]
  have eq := new_exact newOk (.node "Unsupported" []) msg start stop
  simp [observe, unsupportedCode,run,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,constructorWorld,frame,Store.set,l,a,eq]

def withHint (img : Array String) (e : Val) (msg : String) : Option (Val × Val) :=
  if hintCheck img then observe services hintCode 3 [e,.str msg] else none

theorem hint_exact {img : Array String} (ok : hintCheck img = true)
    (kind : Val) (msg : String) (start stop : Nat) (old : Val) (replacement : String) :
    withHint img (error kind msg start stop old) replacement =
      some (error kind msg start stop (present replacement),old) := by
  simp only [withHint,ok,↓reduceIte]
  rfl

def defaultText := "run 'regexrel syntax' for the supported subset"
def withDefault (img : Array String) (e : Val) : Option (Val × Val) :=
  if defaultHintCheck img then observe services defaultHintCode 6 [e] else none

theorem default_missing {img : Array String} (ok : defaultHintCheck img = true)
    (kind : Val) (msg : String) (start stop : Nat) :
    withDefault img (error kind msg start stop absent) =
      some (error kind msg start stop (present defaultText),absent) := by
  simp only [withDefault,ok,↓reduceIte]
  rfl

theorem default_present {img : Array String} (ok : defaultHintCheck img = true)
    (kind : Val) (msg : String) (start stop : Nat) (old : String) :
    withDefault img (error kind msg start stop (present old)) =
      some (error kind msg start stop (present old),.released) := by
  simp only [withDefault,ok,↓reduceIte]
  rfl

end RegexRel.OneReader.FrontendErrors
