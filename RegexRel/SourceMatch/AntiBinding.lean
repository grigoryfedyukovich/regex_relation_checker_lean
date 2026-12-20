module

public import RegexRel.SourceMatch.Anti
public import RegexRel.SourceMatch.BuiltinPin

/-!
# Antimirov Match MIR operands

The full body gate checks the remaining instructions against the capture.
Here the selected control edges and arithmetic operands are read as data
and fed into the checked walk. The facade passes AST, string and config.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Anti

open PublicPin (Body Bound Block)
open BuiltinPin (pin27078 pin27274 pinBodies Files)
open MatchRelG3Measured (Hashes)
open RustAstAdapter (Expr)
open RustPublicParsedMatch (sourceWord)
open RustResidualMatch (antimirov seed)
open RustAntimirovSearch (sourceForm)
open MatchSource (Samples)
open MatchCLI (Request)
open MatchReport (RawResult)
open MatchRelD3MirAntimirov (Image captured walkImage packRaw)
open MatchRelD3MirRawConstruct (checkedMemo)

def select (field yes no : String) : Option Bool :=
  if field == yes then some true else if field == no then some false else none

def branch (body : Body) (index : Nat) (yes no : String) : Option Bool := do
  let block ← body.blocks[index]?
  select block.terminator yes no

def lower (entry worker : Body) : Option Image := do
  let call ← entry.blocks[0]?
  guard (call.terminator ==
    "_0 = match_antimirov(copy _2, copy _4, copy _5) -> [return: bb1, unwind unreachable];")
  guard (worker.blocks.length == 55)
  let init ← worker.blocks[7]?
  guard (init.statements == ["_12 = const 0_usize;", "_13 = const 0_usize;"])
  let fetch ← worker.blocks[11]?
  guard (fetch.terminator == "switchInt(move _19) -> [0: bb37, 1: bb13, otherwise: bb12];")
  let inclusive ← branch worker 14
    "_21 = <Duration as PartialOrd>::ge(move _22, move _25) -> [return: bb15, unwind unreachable];"
    "_21 = <Duration as PartialOrd>::gt(move _22, move _25) -> [return: bb15, unwind unreachable];"
  let timeoutWhen ← branch worker 15
    "switchInt(move _21) -> [0: bb20, otherwise: bb16];"
    "switchInt(move _21) -> [0: bb16, otherwise: bb20];"
  let add ← worker.blocks[20]?
  let op ← add.statements.head?
  let charged ← select op "_36 = AddWithOverflow(copy _13, const 1_usize);"
    "_36 = AddWithOverflow(copy _13, const 0_usize);"
  let cached ← worker.blocks[22]?
  guard (cached.terminator == "switchInt(move _43) -> [0: bb23, 1: bb24, otherwise: bb12];")
  let derive ← worker.blocks[25]?
  guard (derive.terminator ==
    "_45 = partial_der_form(copy _46, copy _20, copy _49) -> [return: bb26, unwind unreachable];")
  let intern ← worker.blocks[27]?
  guard (intern.terminator == "switchInt(move _53) -> [0: bb28, 1: bb29, otherwise: bb12];")
  let deadWhen ← branch worker 36
    "switchInt(move _70) -> [0: bb10, otherwise: bb37];"
    "switchInt(move _70) -> [0: bb37, otherwise: bb10];"
  let nullableWhen ← branch worker 41
    "switchInt(move _81) -> [0: bb46, otherwise: bb42];"
    "switchInt(move _81) -> [0: bb42, otherwise: bb46];"
  return {captured with
    inclusive := inclusive
    timeoutWhen := timeoutWhen
    increment := if charged then 1 else 0
    deadWhen := deadWhen
    nullableWhen := nullableWhen}

theorem lower_exact : lower pin27078 pin27274 = some captured := by cbv

theorem reject_bad_call :
    lower {pin27078 with blocks :=
      [⟨[], "_0 = match_antimirov(copy _3, copy _4, copy _5) -> [return: bb1, unwind unreachable];"⟩,
       ⟨[], "return;"⟩]} pin27274 = none := by cbv

theorem redirect_dead :
    let wrong : Block := ⟨[], "switchInt(move _70) -> [0: bb37, otherwise: bb10];"⟩
    lower pin27078 {pin27274 with blocks := pin27274.blocks.set 36 wrong} =
      some {captured with deadWhen := false} := by cbv

def admitted (f : Files) (h : Hashes) (samples : Samples) (e : Expr)
    (s : String) (q : Request) : Option RawResult := do
  let _ ← BuiltinPin.load f
  let image ← lower pin27078 pin27274
  let out ← (walkImage antimirov (checkedMemo h.partials) image (config q) samples
    (sourceWord s) (seed (sourceForm e)) [] 0).toOption
  return packRaw image s (terminal samples out.polls) out.report

theorem admitted_exact {f : Files} {p} (admitPin : BuiltinPin.load f = some p)
    (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request) :
    admitted f h samples e s q = run h samples e s q := by
  rw [admitted,admitPin,Option.bind_eq_bind,Option.bind_some,lower_exact,
    Option.bind_eq_bind,Option.bind_some,run,invoke_eq]
  cases walkImage antimirov (checkedMemo h.partials) captured (config q) samples
    (sourceWord s) (seed (sourceForm e)) [] 0 <;> rfl

theorem admitted_complete {f : Files} {p} (admitPin : BuiltinPin.load f = some p)
    (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request)
    (bytes : s.utf8ByteSize < 2^64) :
    admitted f h samples e s q = some (raw samples e s q) ∧ Complete h samples e s q := by
  have cert := antimirov_source_complete h samples e s q bytes
  exact ⟨(admitted_exact admitPin h samples e s q).trans cert.returned,cert⟩

theorem bound {f : Files} {p} (admitPin : BuiltinPin.load f = some p) :
    ∃ text : String, f.publicFiles.nfa.mir = text.toUTF8 ∧
      Bound BuiltinPin.pin23264 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23318 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23336 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23352 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23366 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23471 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23486 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23566 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23666 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23675 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23738 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23825 (Artifact.rows text) ∧
      Bound BuiltinPin.pin23990 (Artifact.rows text) ∧
      Bound BuiltinPin.pin24065 (Artifact.rows text) ∧
      Bound BuiltinPin.pin24158 (Artifact.rows text) ∧
      Bound BuiltinPin.pin24213 (Artifact.rows text) ∧
      Bound BuiltinPin.pin24622 (Artifact.rows text) ∧
      Bound BuiltinPin.pin24906 (Artifact.rows text) ∧
      Bound BuiltinPin.pin24927 (Artifact.rows text) ∧
      Bound BuiltinPin.pin24979 (Artifact.rows text) ∧
      Bound BuiltinPin.pin26962 (Artifact.rows text) ∧
      Bound BuiltinPin.pin26976 (Artifact.rows text) ∧
      Bound BuiltinPin.pin27078 (Artifact.rows text) ∧
      Bound BuiltinPin.pin27095 (Artifact.rows text) ∧
      Bound BuiltinPin.pin27172 (Artifact.rows text) ∧
      Bound BuiltinPin.pin27274 (Artifact.rows text) ∧
      Bound BuiltinPin.pin71088 (Artifact.rows text) ∧
      Bound BuiltinPin.pin71584 (Artifact.rows text) := by
  obtain ⟨text,bytes,accepted⟩ := (BuiltinPin.load_iff.mp admitPin).1
  exact ⟨text,bytes,
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 15) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 16) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 17) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 18) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 19) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 20) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 21) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 22) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 23) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 24) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 25) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 26) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 27) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 28) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 29) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 30) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 31) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 32) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 33) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 34) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 35) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 36) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 37) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 38) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 39) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 40) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 86) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 88) rfl)⟩

end RegexRel.SourceMatch.Anti
