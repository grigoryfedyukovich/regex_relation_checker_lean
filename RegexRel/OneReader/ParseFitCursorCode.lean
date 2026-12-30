import RegexRel.OneReader.ParseFitUtf8
import RegexRel.OneReader.ParserSteps
import RegexRel.OneReader.Link

/-! The installed parser constructor makes only two external calls.
The checked three-block body retains the same configuration borrow and
uses byte offsets in the vector it returns. -/
namespace RegexRel.OneReader.ClosedRegistry.ParseFit
open RustParserStream
set_option maxRecDepth 17000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def constructorTag := "Parser::<'_>::new"

def indicesName := "core::str::<impl str>::char_indices"

def constructorCode : List Code :=
  [⟨[], .call ⟨4, []⟩ indicesName [.at ⟨1, []⟩] 1⟩,
   ⟨[], .call ⟨3, []⟩ collectName [.at ⟨4, []⟩] 2⟩,
   ⟨[(⟨0, []⟩, .make "Parser" [.at ⟨1, []⟩, .at ⟨3, []⟩, .nat 0, .at ⟨2, []⟩])], .ret⟩]

def indices (text : String) : Val := .node "CharIndices" [.nat 0,.str text]

def vector (text : String) : Val := .node "slice" ((charIndices text).map Cursor.entry)

def parserValue (text : String) (config : Val) : Val :=
  .node "Parser" [.str text,vector text,.nat 0,config]

def constructorExit (s : Store) (text : String) (config : Val) :=
  (((s.set 4 (indices text)).set 3 (vector text)).set 0 (parserValue text config))

theorem constructor_compiles {pin : Array String} (checked : ParserSteps.checkNew pin = true) :
    compile ParserSteps.newCapture.text = some constructorCode :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2

private theorem run_call {w : World} {g : List Code} {pc fuel destination next : Nat}
    {callee : String} {args : List Arg} {s : Store} {vs : List Val}
    (atpc : g[pc]? = some ⟨[], .call ⟨destination,[]⟩ callee args next⟩)
    (arguments : args.mapM (·.eval w s) = some vs) :
    run w g (fuel+1) pc s = (w.call callee vs s).bind fun result =>
      run w g fuel next (result.2.set destination result.1) := by
  cases called : w.call callee vs s with
  | none => simp [run,atpc,assignAll,End.next,arguments,called]
  | some result =>
    rcases result with ⟨v,t⟩
    simp [run,atpc,assignAll,End.next,arguments,called,store,locate,put]

theorem constructor_run {w : World} (text : String) (config : Val) (s : Store)
    (textArg : s 1 = .str text) (configArg : s 2 = config)
    (start : w.call indicesName [.str text] s = some (indices text,s))
    (collect : w.call collectName [indices text] (s.set 4 (indices text)) =
      some (vector text,s.set 4 (indices text))) (extra : Nat) :
    run w constructorCode (3+extra) 0 s = some (constructorExit s text config) := by
  apply run_add_fuel _ extra
  have firstArgs : ([Arg.at ⟨1,[]⟩]).mapM (·.eval w s) = some [.str text] := by
    change some [s 1] = _
    rw [textArg]
  rw [run_call (g := constructorCode) (pc := 0) (fuel := 2) rfl firstArgs,start]
  simp only [Option.bind_some]
  let t := s.set 4 (indices text)
  have secondArgs : ([Arg.at ⟨4,[]⟩]).mapM (·.eval w t) = some [indices text] := rfl
  rw [run_call (g := constructorCode) (pc := 1) (fuel := 1) rfl secondArgs,collect]
  change some ((t.set 3 (vector text)).set 0
    (.node "Parser" [s 1,vector text,.nat 0,s 2])) = _
  rw [textArg,configArg]
  rfl

theorem constructor_refuses {w : World} (text : String) (s : Store) (fuel : Nat)
    (textArg : s 1 = .str text)
    (start : w.call indicesName [.str text] s = some (indices text,s))
    (collect : w.call collectName [indices text] (s.set 4 (indices text)) = none) :
    run w constructorCode fuel 0 s = none := by
  have firstArgs : ([Arg.at ⟨1,[]⟩]).mapM (·.eval w s) = some [.str text] := by
    change some [s 1] = _
    rw [textArg]
  rcases fuel with _|(_|fuel)
  · rfl
  · rw [run_call (g := constructorCode) (pc := 0) (fuel := 0) rfl firstArgs,start]
    rfl
  · rw [run_call (g := constructorCode) (pc := 0) (fuel := fuel+1) rfl firstArgs,start]
    simp only [Option.bind_some]
    let t := s.set 4 (indices text)
    have secondArgs : ([Arg.at ⟨4,[]⟩]).mapM (·.eval w t) = some [indices text] := rfl
    rw [run_call (g := constructorCode) (pc := 1) (fuel := fuel) rfl secondArgs,collect]
    rfl

/-- The two external cursor calls for the constructor preserve the caller store. -/
def cursorCalls (fallback : String → List Val → Store → Option (Val × Store))
    (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  if name = indicesName then
    match args with
    | [.str text] => some (indices text,s)
    | _ => none
  else if name = collectName then collectCharIndices args s
  else fallback name args s

/-- Execute the captured constructor with the byte-indexed cursor calls. -/
theorem constructor_utf8_run (w : World) (text : String) (config : Val) (s : Store)
    (textArg : s 1 = .str text) (configArg : s 2 = config)
    (fits : text.utf8ByteSize < 2^64) (extra : Nat) :
    run {w with call := cursorCalls w.call} constructorCode (3+extra) 0 s =
      some (constructorExit s text config) :=
  constructor_run text config s textArg configArg rfl
    (collect_fresh text (s.set 4 (indices text)) fits) extra

/-- The ASCII-only collector model rejects one two-byte character for any caller store. -/
theorem legacy_collect_two_byte (s : Store) :
    (if "éa".toList.all (fun c => c.toNat < 128) then
      some (.node "slice" ("éa".toList.zipIdx.map fun (c,i) => .node "" [.nat i,.char c]),s)
      else none : Option (Val × Store)) = none := by rfl

end RegexRel.OneReader.ClosedRegistry.ParseFit
