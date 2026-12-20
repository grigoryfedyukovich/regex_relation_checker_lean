module

public import RegexRel.SourceMatch.Trust.Refinement
public import RegexRel.SourceMatch.EpsilonCost

/-! Checked interpretation of the pinned start-subset wrapper. Its one
call is the singleton-array specialization of epsilon closure. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open RustNfaArena (Nfa NfaWF)
open MatchRelA4Matches (Operand)

structure StartProgram where
  stateLocal : Nat
  receiverLocal : Nat
  field : Nat
  arrayLocal : Nat
  element : Operand
  outputLocal : Nat
  calleeReceiver : Operand
  calleeSeeds : Operand
  next : Nat
  deriving DecidableEq, Repr

def decodeStartField (line : String) : Option (Nat × Nat × Nat) := do
  let (lhs, rhs) ← splitPair " = " line
  let (receiver, field) ← splitPair ")." (← between "copy ((*" ": usize);" rhs)
  return (← localIndex lhs, ← localIndex receiver, ← natural field)

def decodeStartArray (line : String) : Option (Nat × Operand) := do
  let (lhs, rhs) ← splitPair " = " line
  return (← localIndex lhs, ← decodeOperand (← between "[" "];" rhs))

def decodeStartCall (line : String) : Option (Nat × Operand × Operand × Nat) := do
  let (lhs, rhs) ← splitPair " = " line
  let (args, next) ← splitPair ") -> " (← stripPrefix "Nfa::epsilon_closure::<[usize; 1]>(" rhs)
  let (receiver, seeds) ← splitPair ", " args
  return (← localIndex lhs, ← decodeOperand receiver, ← decodeOperand seeds, ← decodeSuccessor next)

/-- Decode the serialized block segment, including its call and return targets. -/
def decodeStartCode (code : String) : Option StartProgram := do
  let [entry, project, array, invoke, closeEntry, gap, target, finish, closeTarget, finishBody, endOfLine] :=
    splitTokens code "\n" | none
  guard (entry == "    bb0: {" && closeEntry == "    }" && gap == "" &&
    finish == "        return;" && closeTarget == "    }" && finishBody == "}" && endOfLine == "")
  let returned ← label (← between "    " ": {" target)
  let (stateLocal, receiverLocal, field) ← decodeStartField (← stripPrefix "        " project)
  let (arrayLocal, element) ← decodeStartArray (← stripPrefix "        " array)
  let (outputLocal, calleeReceiver, calleeSeeds, next) ← decodeStartCall (← stripPrefix "        " invoke)
  guard (returned == 1 && next == returned)
  return ⟨stateLocal, receiverLocal, field, arrayLocal, element, outputLocal, calleeReceiver,
    calleeSeeds, next⟩

def pinnedStartProgram : StartProgram :=
  ⟨3, 1, 1, 2, .move 3, 0, .copy 1, .move 2, 1⟩

def startPrinted : String := r###"    bb0: {
        _3 = copy ((*_1).1: usize);
        _2 = [move _3];
        _0 = Nfa::epsilon_closure::<[usize; 1]>(copy _1, move _2) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        return;
    }
}
"###

theorem start_printed : PublicPin.pin51490.program = startPrinted := by
  have zero : toString (0 : Nat) = "0" := by
    rw [Nat.toString_eq_ofList_toDigits, Nat.toDigits_zero]
  have one : toString (1 : Nat) = "1" := by
    rw [Nat.toString_eq_ofList_toDigits, Nat.toDigits_of_lt_base (by decide : 1 < 10),
      Nat.digitChar_eq_one.mpr rfl]
  simp only [PublicPin.pin51490, PublicPin.Body.program, List.zipIdx_cons, List.zipIdx_nil,
    List.map_cons, List.map_nil, PublicPin.Block.render, List.cons_append, List.nil_append,
    Artifact.join, String.intercalate_cons_cons, String.intercalate_singleton, Nat.zero_add, zero, one]
  decide +kernel

theorem decoded_start : decodeStartCode PublicPin.pin51490.program = some pinnedStartProgram := by
  rw [start_printed]
  decide +kernel

def startPreamble : List String :=
  ["    debug self => _1;", "    let mut _0: std::vec::Vec<usize>;",
   "    let mut _2: [usize; 1];", "    let mut _3: usize;", ""]

structure StartCertificate (rows : List String) where
  body : PublicPin.Bound PublicPin.pin51490 rows
  closureBody : PublicPin.Bound PublicPin.pin51939 rows
  filterBody : PublicPin.Bound PublicPin.pin52158 rows
  locals : PublicPin.pin51490.localDecls rows = startPreamble
  program : StartProgram
  decoded : decodeStartCode (PublicPin.pin51490.codeAt rows) = some program

def certifyStart (rows : List String) : Option (StartCertificate rows) :=
  if entry : PublicPin.pin51490.check rows = true then
    if closure : PublicPin.pin51939.check rows = true then
      if filterBody : PublicPin.pin52158.check rows = true then
        if locals : PublicPin.pin51490.localDecls rows = startPreamble then
          let start := PublicPin.Body.check_iff.mp entry
          some ⟨start, PublicPin.Body.check_iff.mp closure, PublicPin.Body.check_iff.mp filterBody,
            locals, pinnedStartProgram, by rw [start.code, decoded_start]⟩
        else none
      else none
    else none
  else none

theorem certified_start_program {rows} (cert : StartCertificate rows) :
    cert.program = pinnedStartProgram := by
  have exactProgram := cert.decoded
  rw [cert.body.code, decoded_start] at exactProgram
  exact Option.some.inj exactProgram.symm

theorem certify_start_of_load {files : PublicPin.Files} {p} {text : String}
    (pin : PublicPin.load files = some p) (utf8 : files.nfa.mir = text.toUTF8)
    (preamble : PublicPin.pin51490.localDecls (Artifact.rows text) = startPreamble) :
    (certifyStart (Artifact.rows text)).isSome = true := by
  have image := PublicPin.library_bound pin
  rw [utf8] at image
  have start := image.read (List.mem_of_getElem? (rfl :
    PublicPin.pinBodies[105]? = some PublicPin.pin51490))
  have closure := image.read (List.mem_of_getElem? (rfl :
    PublicPin.pinBodies[110]? = some PublicPin.pin51939))
  have filterBody := image.read (List.mem_of_getElem? (rfl :
    PublicPin.pinBodies[111]? = some PublicPin.pin52158))
  simp [certifyStart, PublicPin.Body.check_iff.mpr start, PublicPin.Body.check_iff.mpr closure,
    PublicPin.Body.check_iff.mpr filterBody, preamble]

inductive StartValue where
  | receiver
  | index (id : Nat)
  | singleton (id : Nat)
  | vector (ids : List Nat)

abbrev StartLocals := Nat → Option StartValue

def startInitial (reg : Nat) : Option StartValue :=
  if reg = 1 then some .receiver else none

def writeStart (locals : StartLocals) (reg : Nat) (value : Option StartValue) : StartLocals :=
  fun address => if address = reg then value else locals address

def readStart (locals : StartLocals) : Operand → Option (StartValue × StartLocals)
  | .copy reg => do
    let v ← locals reg
    match v with
    | .vector _ => none
    | _ => some (v, locals)
  | .move reg => do
    return (← locals reg, writeStart locals reg none)

def readStartField (g : Nfa) (locals : StartLocals) (r f : Nat) : Option Nat := do
  let some .receiver := locals r | none
  match f with
  | 1 => some g.start
  | 2 => some g.accept
  | _ => none

/-- Interface to the closure specialization. The final argument is the
element of the owned one-element array. Failure propagates to the caller. -/
abbrev SingletonClosure := Nfa → Nat → Nat → Option (List Nat)

def StartProgram.run (program : StartProgram) (closure : SingletonClosure)
    (g : Nfa) (slots : Nat) : Option (List Nat) := do
  let id ← readStartField g startInitial program.receiverLocal program.field
  let saved := writeStart startInitial program.stateLocal (some (.index id))
  let (.index seed, afterElement) ← readStart saved program.element | none
  let built := writeStart afterElement program.arrayLocal (some (.singleton seed))
  let (.receiver, afterReceiver) ← readStart built program.calleeReceiver | none
  let (.singleton initial, afterSeeds) ← readStart afterReceiver program.calleeSeeds | none
  let ids ← closure g slots initial
  let atReturn := writeStart afterSeeds program.outputLocal (some (.vector ids))
  guard (program.next == 1)
  let some (.vector result) := atReturn 0 | none
  return result

/-- The supplied closure sees one start-state seed and returns the very vector
that this wrapper returns. The wrapper introduces no allocation itself. -/
theorem certified_start_primitive {rows} (cert : StartCertificate rows)
    (closure : SingletonClosure) (g : Nfa) (slots : Nat) :
    cert.program.run closure g slots = closure g slots g.start := by
  rw [certified_start_program cert]
  cases ran : closure g slots g.start <;>
    simp [StartProgram.run, pinnedStartProgram, startInitial, readStartField, readStart, writeStart, ran]

def epsilonSingleton : SingletonClosure :=
  fun g slots seed => (Epsilon.call g slots (.singleton seed)).result

def startMethod {rows} (cert : StartCertificate rows) (g : Nfa) (slots : Nat) : Option (List Nat) :=
  cert.program.run epsilonSingleton g slots

theorem certified_start_eq {rows} (cert : StartCertificate rows) (g : Nfa) (slots : Nat) :
    startMethod cert g slots = RustNfaStep.startSubset g slots := by
  rw [startMethod, certified_start_primitive cert]
  exact Epsilon.start_eq g slots

theorem certified_validator_start {rows} (cert : StartCertificate rows)
    (service : Service) (memory : Edges.Memory) (g : Nfa) (slots : Nat) :
    startMethod cert g slots = (Edges.methods service memory).start g slots := by
  exact (certified_start_eq cert g slots).trans (Epsilon.start_eq g slots).symm

/-- Under the closure's array/allocator model, the installed start method
returns the canonical initial epsilon-closed subset. -/
theorem checked_start_subset {rows rs} (cert : StartCertificate rows)
    {g : Nfa} (wf : NfaWF rs g) {slots : Nat} (room : g.states.length ≤ slots) :
    ∃ ids, startMethod cert g slots = some ids ∧
      RustNfaSubset.Canonical g.states.length ids ∧ ids.Nodup ∧
      (∀ id, id ∈ ids ↔ RustNfaClosure.Reach g [g.start] id) ∧
      Epsilon.Accounting g.states.length ids (Epsilon.call g slots (.singleton g.start)).trace := by
  obtain ⟨ids, result, _, _, _, accounting, canonical, distinct, reachable, _⟩ :=
    Epsilon.closure_checked wf room (.singleton g.start) (by simpa [Epsilon.Initial.iter] using wf.startValid)
  refine ⟨ids, ?_, canonical, distinct, reachable, accounting⟩
  rw [startMethod, certified_start_primitive cert]
  exact result

end RegexRel.SourceMatch.Trust
