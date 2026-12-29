import RegexRel.OneReader.ValuePinnedFrameGate
import RegexRel.OneReader.ParserGroupCode

/-! The existing parser lowering inserts a u32 cast at private slot 200
before a char-valued switch. The ordinary typed gate must remain exact:
this separate audit retains the actual raw operand and explicit synthetic
cast, rejects any original use of the scratch slot, and checks that the
resulting complete typed program is exactly the already-pinned code. -/
namespace RegexRel.OneReader.ValueMemory
open LinkedBodies (Capture)
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

def charSwitchPlace : Place := ⟨200,[]⟩
def charSwitchOperand : Operand := .copy false charSwitchPlace

def normalizeRawCharSwitch (locals : Nat → Option String) (b : RawBlock) : RawBlock :=
  match b.last with
  | .switch a arms =>
    if a.typeHint locals == some "char" then
      ⟨b.assignments ++ [⟨charSwitchPlace,.cast a "u32" "IntToInt"⟩],.switch charSwitchOperand arms⟩
    else b
  | _ => b

def normalizedLocals (layout : LocalLayout) (slot : Nat) : Option String :=
  if slot = 200 then some "u32" else layout.lookup slot

def scratchAbsent (cap : Capture) (layout : LocalLayout) : Bool :=
  layout.lookup 200 == none &&
    cap.text.all (fun b => (b.1 ++ [b.2]).all fun line => (line.splitOn "_200").length == 1)

def normalizedTypedProgram (cap : Capture) (img : Array String) : Option (LocalLayout × List RawBlock) := do
  let layout ← captureLocalLayout cap img
  guard (scratchAbsent cap layout)
  let raw ← readRawProgram cap.text
  return (layout,raw.map (normalizeRawCharSwitch layout.lookup))

def normalizedTypedAuditGate (cap : Capture) (img : Array String) (code : List Code) : Bool :=
  match normalizedTypedProgram cap img with
  | none => false
  | some (layout,raw) => decide (raw.mapM (RawBlock.lower (normalizedLocals layout)) = some code)

def normalizedTypedAudit (cap : Capture) (img : Array String) (code : List Code) (w : World)
    (fuel pc : Nat) (s : Store) : Option (Store × List BlockAccess) := do
  let (layout,raw) ← normalizedTypedProgram cap img
  guard (raw.mapM (RawBlock.lower (normalizedLocals layout)) = some code)
  auditRun (normalizedLocals layout) w raw fuel pc s

theorem normalizedTypedAudit_erased {cap img code} (gate : normalizedTypedAuditGate cap img code = true)
    (w : World) (fuel pc : Nat) (s : Store) :
    (normalizedTypedAudit cap img code w fuel pc s).map Prod.fst = run w code fuel pc s := by
  cases found : normalizedTypedProgram cap img with
  | none => simp [normalizedTypedAuditGate,found] at gate
  | some packet =>
    rcases packet with ⟨layout,raw⟩
    have same : raw.mapM (RawBlock.lower (normalizedLocals layout)) = some code := by
      simpa [normalizedTypedAuditGate,found] using gate
    simp only [normalizedTypedAudit,found,Option.bind_some,Bind.bind,guard,same,↓reduceIte,Pure.pure]
    exact auditRun_erased same fuel pc s

theorem normalizedTypedAuditGate_origin {cap img code} (gate : normalizedTypedAuditGate cap img code = true) :
    ∃ layout, captureLocalLayout cap img = some layout ∧ scratchAbsent cap layout = true := by
  cases found : normalizedTypedProgram cap img with
  | none => simp [normalizedTypedAuditGate,found] at gate
  | some packet =>
    unfold normalizedTypedProgram at found
    cases held : captureLocalLayout cap img with
    | none => simp [held] at found
    | some layout =>
      by_cases fresh : scratchAbsent cap layout = true
      · exact ⟨layout,rfl,fresh⟩
      · simp [held,guard,fresh] at found
        change (none : Option (LocalLayout × List RawBlock)) = some packet at found
        contradiction

theorem normalizedTypedAuditGate_capture {cap img code} (gate : normalizedTypedAuditGate cap img code = true) :
    cap.check img = true := by
  obtain ⟨layout,found,_⟩ := normalizedTypedAuditGate_origin gate
  unfold captureLocalLayout at found
  simp only [Bind.bind] at found
  obtain ⟨_,checked,_⟩ := Option.bind_eq_some_iff.mp found
  by_cases good : cap.check img = true
  · exact good
  · simp [guard,good] at checked

/-- Restrict the additional normalization to named known parser-body
capture starts. Ordinary typed gates remain unchanged everywhere. -/
def parserCharSwitchAllowed (cap : Capture) : Bool :=
  [54102,54411,54657,56131,55151,56705,57159,57282,57855].contains cap.first

def parserTypedAuditGate (cap : Capture) (img : Array String) (code : List Code) : Bool :=
  typedAuditGate cap img code || (parserCharSwitchAllowed cap && normalizedTypedAuditGate cap img code)

def parserTypedAudit (cap : Capture) (img : Array String) (code : List Code) (w : World)
    (fuel pc : Nat) (s : Store) : Option (Store × List BlockAccess) :=
  if typedAuditGate cap img code then typedAudit cap img code w fuel pc s else
    if parserCharSwitchAllowed cap then normalizedTypedAudit cap img code w fuel pc s else none

theorem parserTypedAuditGate_of_ordinary {cap img code} (gate : typedAuditGate cap img code = true) :
    parserTypedAuditGate cap img code = true := by simp [parserTypedAuditGate,gate]

theorem parserTypedAuditGate_capture {cap img code} (gate : parserTypedAuditGate cap img code = true) :
    cap.check img = true := by
  simp only [parserTypedAuditGate,Bool.or_eq_true,Bool.and_eq_true] at gate
  rcases gate with ordinary|⟨_,normalized⟩
  · exact typedAuditGate_capture ordinary
  · exact normalizedTypedAuditGate_capture normalized

theorem parserTypedAudit_erased {cap img code} (gate : parserTypedAuditGate cap img code = true)
    (w : World) (fuel pc : Nat) (s : Store) :
    (parserTypedAudit cap img code w fuel pc s).map Prod.fst = run w code fuel pc s := by
  by_cases old : typedAuditGate cap img code = true
  · simpa [parserTypedAudit,old] using typedAudit_erased old w fuel pc s
  · have newer : parserCharSwitchAllowed cap = true ∧ normalizedTypedAuditGate cap img code = true := by
      simpa [parserTypedAuditGate,old] using gate
    simpa [parserTypedAudit,old,newer.1] using normalizedTypedAudit_erased newer.2 w fuel pc s

theorem parserTypedAudit_exists {cap img code w fuel pc s out}
    (gate : parserTypedAuditGate cap img code = true) (returned : run w code fuel pc s = some out) :
    ∃ accesses, parserTypedAudit cap img code w fuel pc s = some (out,accesses) := by
  have proj := (parserTypedAudit_erased gate w fuel pc s).trans returned
  cases audited : parserTypedAudit cap img code w fuel pc s with
  | none => simp [audited] at proj
  | some result =>
    rcases result with ⟨v,accesses⟩
    have eq : v = out := by simpa [audited] using proj
    subst out
    exact ⟨accesses,rfl⟩

def CapturedBinding.parserGate (img : Array String) (b : CapturedBinding) : Bool :=
  directFrameAllowed b.binding.record.name b.capture &&
    parserTypedAuditGate b.capture img b.binding.frame.code && b.binding.frame.pc == 0

theorem capturedParserFrame_sound_ofCall (worlds : Nat → World) (first : Nat → String → Bool)
    (img : Array String) (parent : Nat) (record : CallRecord) (f : Frame) (cap : Capture)
    (classified : first parent record.name = true) (actual : record.Exact (worlds parent))
    (called : (worlds parent).call record.name record.args record.caller = f.invoke worlds)
    (allowed : directFrameAllowed record.name cap = true)
    (typed : parserTypedAuditGate cap img f.code = true) (entry : f.pc = 0) :
    let b : CapturedBinding := ⟨⟨parent,record,f⟩,cap⟩
    b.parserGate img = true ∧ b.binding.Sound worlds first := by
  constructor
  · simp [CapturedBinding.parserGate,allowed,typed,entry]
  · exact ReachedBinding.sound_of_selected classified actual called

theorem CapturedBinding.parserGate_parts {img} {b : CapturedBinding} (h : b.parserGate img = true) :
    directFrameAllowed b.binding.record.name b.capture = true ∧ b.capture.check img = true ∧
    parserTypedAuditGate b.capture img b.binding.frame.code = true ∧ b.binding.frame.pc = 0 := by
  simp only [CapturedBinding.parserGate,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,parserTypedAuditGate_capture h.1.2,h.1.2,h.2⟩

end RegexRel.OneReader.ValueMemory
