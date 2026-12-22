module

public import RegexRel.SourceRelation.Checked.StreamCapture
public import RegexRel.SourceRelation.Checked.RecordWitness

/-! Infer a file limit from the observed process. No capacity, header
length, error number, hook status or thread number enters the interface.
The header is computed from the selected vector and snapshot. A header
abort cannot require a counterfactual search or any RR1 evidence. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StreamRecord

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input projection selected issue)
open StreamCapture (Port recover splitFrames)
open StreamLimit (flatten cut writeAll)
open CommandDispatch (Result)
open InterruptedProcess (Native)
open BudgetedHeaders (Limit)
open ClockSites (Reading)
open PairedReceipt (Pair)

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)

def gate (x : Input) := FileCommand.preflight x.config (selected program.base.base.route x)

def header (x : Input) : ByteArray := Id.run do
  let .ok argv := selected program.base.base.route x | return .empty
  let some parsed := StartupVectors.recognize argv | return .empty
  if !parsed.options.printConfig then return .empty
  let .ok (_,bytes) := Config.startup (Startup.configInput parsed.options) x.config.files.service
    (x.config.files.format ConfigSnapshot.display) | return .empty
  return bytes

theorem selected_header (x : Input) (argv : List String) (parsed : StartupVectors.Parsed)
    (pick : selected program.base.base.route x = .ok argv)
    (read : StartupVectors.recognize argv = some parsed) :
    header program x =
      if parsed.options.printConfig then
        match Config.startup (Startup.configInput parsed.options) x.config.files.service
            (x.config.files.format ConfigSnapshot.display) with
        | .ok (_,b) => b
        | .error _ => .empty
      else .empty := by
  unfold header
  rw [pick]
  cases printed : parsed.options.printConfig <;>
    cases started : Config.startup (Startup.configInput parsed.options) x.config.files.service
      (x.config.files.format ConfigSnapshot.display) <;> simp [read,printed,started]

def ioFor (x : Input) (p : Port) := p.service x.native (header program x)

/-- The alternate diagnostic branch must consume the same selected document
and may not be used as a fallback for a rejected report. -/
def run (x : Input) (a : Limit) (p : Port) (rows : List Reading) : Option (Result Unit) := do
  let io := ioFor program x p
  if gate program x then
    FileCommand.check program help x.target a x.lim projection x.probe x.files x.args x.config
      io rows x.wire p.hook p.thread (p.model x.native)
  else
    let why ← issue x.config (selected program.base.base.route x)
    guard (rows = [] ∧ x.wire = none)
    let r ← CommandDispatch.run program help x.target a x.lim projection x.probe x.files x.args
      x.config.files (fun _ => why) io rows x.wire
    guard (RecordCommand.early r ∧ FileCommand.observe p.hook p.thread r = some (p.model x.native))
    return r

def complete (x : Input) (a : Limit) (rows : List Reading) : Option Native := do
  let view ← if gate program x then
      CommandDispatch.run program help x.target a x.lim projection x.probe x.files x.args
        x.config.files ConfigSnapshot.display Emit.good rows x.wire
    else do
      let why ← issue x.config (selected program.base.base.route x)
      CommandDispatch.run program help x.target a x.lim projection x.probe x.files x.args
        x.config.files (fun _ => why) Emit.good rows x.wire
  FileCommand.observe .stderrAvailable 0 view

def headerOnly : Result Unit → Bool
  | .main _ (.stopped .header) => true
  | _ => false

def reportOnly : Result Unit → Bool
  | .main _ (.report _) => true
  | _ => false

def ideal (x : Input) (a : Limit) (rows : List Reading) : Option Native := do
  let (seen,.report answer) ← CommandTranscript.recover program x.target a x.lim
    (CommandDispatch.service x.probe projection) x.files x.args x.config.files.service
    (x.config.files.format ConfigSnapshot.display) Emit.good rows x.wire | none
  FileCommand.observe .stderrAvailable 0 (.main seen (.report answer))

def frames (x : Input) (a : Limit) (p : Port) (rows : List Reading) (r : Result Unit) :
    Option (List ByteArray) := do
  if headerOnly r then
    guard (p ≠ .stderr ∧ rows = [] ∧ x.wire = none)
    return [header program x]
  else
    guard (reportOnly r = false ∨ (p ≠ .stderr ∧ (header program x).size ≤ x.native.out.size))
    let full ← if reportOnly r then ideal program x a rows else complete program help x a rows
    splitFrames p (header program x) full

def check (x : Input) (a : Limit) : Option (Result Unit) := do
  let p ← recover x.native
  let rows ← ClockWire.read x.clock
  let view ← run program help x a p rows
  let bs ← frames program help x a p rows view
  guard (cut (flatten bs) (p.bytes x.native))
  return view

variable {x : Input} {a : Limit} {p : Port} {rows : List Reading}
    {r : Result Unit} {obs : Delivery.Seen} {ans : Pair} {bs : List ByteArray}

theorem check_iff :
    check program help x a = some r ↔
    ∃ port es parts, recover x.native = some port ∧ ClockWire.read x.clock = some es ∧
      run program help x a port es = some r ∧ frames program help x a port es r = some parts ∧
      cut (flatten parts) (port.bytes x.native) = true := by
  constructor
  · intro h
    unfold check at h
    obtain ⟨port,device,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es,clock,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨view,ran,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨parts,output,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj eq
    refine ⟨port,es,parts,device,clock,ran,output,?_⟩
    by_contra no
    simp [guard,no] at ok
  · rintro ⟨port,es,parts,device,clock,ran,output,ok⟩
    simp [check,device,clock,ran,output,ok,guard]

theorem report_iff :
    run program help x a p rows = some (.main obs (.report ans)) ↔
      FileCommand.check program help x.target a x.lim projection x.probe x.files x.args
        x.config (ioFor program x p) rows x.wire p.hook p.thread (p.model x.native) =
        some (.main obs (.report ans)) := by
  cases g : gate program x with
  | true => simp [run,g]
  | false =>
    constructor
    · intro h
      simp only [run,g,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,bad,eq⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj eq
      simp [guard,RecordCommand.early] at bad
    · intro h
      have yes : gate program x = true := ((FileCommand.check_iff program help).mp h).1
      simp [g] at yes

theorem header_stop
    (ok : check program help x a = some (.main obs (.stopped .header))) :
    x.clock = .empty ∧ x.wire = none ∧ ∃ tid, recover x.native = some (.stdout tid) ∧
       StreamLimit.cut (header program x) x.native.out = true ∧
       ioFor program x (.stdout tid) .header (header program x) =
         .abort .otherWrite x.native.out.size := by
  obtain ⟨port,es,parts,device,clock,_,output,short⟩ := (check_iff program help).mp ok
  simp only [frames,headerOnly,↓reduceIte] at output
  obtain ⟨_,guarded,eq⟩ := Option.bind_eq_some_iff.mp output
  obtain rfl := Option.some.inj eq
  have cond : port ≠ .stderr ∧ es = [] ∧ x.wire = none := by
    by_contra bad
    simp [guard,bad] at guarded
  obtain ⟨ne,rfl,no⟩ := cond
  cases port with
  | stderr => contradiction
  | stdout tid =>
    simp [flatten,Port.bytes] at short
    exact ⟨(ClockWire.empty_iff _).mp clock,no,tid,device,short,
      ((StreamCapture.header_receipt _ _ _).mpr short).1⟩

/-- An admitted file-limit trace identifies the first incomplete frame
and the unique capacity explaining it, including zero-length writes. -/
theorem first_incomplete (ok : check program help x a = some r) :
    ∃ port es parts i, recover x.native = some port ∧
      ClockWire.read x.clock = some es ∧ run program help x a port es = some r ∧
      frames program help x a port es r = some parts ∧
      (writeAll (port.bytes x.native).size parts).failedAt = some i ∧
      (∃ before b after, parts = before ++ b :: after ∧ before.length = i ∧
        (flatten before).size ≤ (port.bytes x.native).size ∧
        (port.bytes x.native).size < (flatten before).size + b.size) ∧
      ∀ k, ((writeAll k parts).bytes = port.bytes x.native ∧
        (writeAll k parts).failedAt ≠ none) ↔ k = (port.bytes x.native).size := by
  obtain ⟨port,es,parts,device,clock,ran,output,short⟩ := (check_iff program help).mp ok
  have trial := (StreamLimit.infer parts _ _).mpr ⟨short,rfl⟩
  obtain ⟨i,atI⟩ : ∃ i, (writeAll (port.bytes x.native).size parts).failedAt = some i := by
    cases eq : (writeAll (port.bytes x.native).size parts).failedAt with
    | none => exact (trial.2 eq).elim
    | some n => exact ⟨n,rfl⟩
  refine ⟨port,es,parts,i,device,clock,ran,output,atI,
    (StreamLimit.first _ _ _).mp atI,fun k => ?_⟩
  rw [StreamLimit.infer]
  simp [short]

end RegexRel.SourceRelation.Checked.StreamRecord
