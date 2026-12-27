module

public import RegexRel.SourceMatch.Trust.MirShorthandDispatch14
public import RegexRel.SourceMatch.Trust.MirCursorBridge14
public import RegexRel.SourceRelation.Checked.CaptureAdmission13

/-! Additive Stage 14 command admission. Both the previous command proof
and the new typed local execution readers are required on the same capture.
The old conditional theorem signatures are preserved. This is an explicit
stronger gate, not a claim that every native first-party path has been
replaced by a typed execution. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.TypedCommand14

open SourceMatch SourceMatch.Trust

structure Certificate (pin : Canonical.Capture) where
  base : Command42.Certificate pin
  typed : TypedCharsetRegions14.Image (Artifact.rows pin.mir)

def certify (pin : Canonical.Capture) : Option (Certificate pin) := do
  let typed ← TypedCharsetRegions14.load (Artifact.rows pin.mir)
  let base ← Command42.certify pin
  return ⟨base,typed⟩

variable {pin : Canonical.Capture}

theorem certify_iff {c : Certificate pin} :
    certify pin = some c ↔
      TypedCharsetRegions14.load (Artifact.rows pin.mir) = some c.typed ∧ Command42.certify pin = some c.base := by
  constructor
  · intro accepted
    unfold certify at accepted
    obtain ⟨typed,ht,accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨base,hb,accepted⟩ := Option.bind_eq_some_iff.mp accepted
    cases accepted
    exact ⟨ht,hb⟩
  · rintro ⟨ht,hb⟩
    simp [certify,ht,hb]

theorem refuses_typed (pin : Canonical.Capture)
    (bad : TypedCharsetRegions14.load (Artifact.rows pin.mir) = none) : certify pin = none := by
  simp [certify,bad]

theorem refuses_base (pin : Canonical.Capture)
    (bad : Command42.certify pin = none) : certify pin = none := by
  cases h : certify pin with
  | none => rfl
  | some c => have loaded := (certify_iff.mp h).2; rw [bad] at loaded; contradiction

theorem admitted (c : Certificate pin) : TypedCharsetRegions14.Image.Checked c.typed ∧ ReleaseEvidence13.Verified c.base :=
  ⟨c.typed.checked,ReleaseEvidence13.verified c.base⟩

structure Files where
  base : Record.Files
  typed : TypedCharsetRegions14.Image (Artifact.rows base.pin.mir)

def Files.cert (f : Files) : Certificate f.base.pin := ⟨f.base.cert,f.typed⟩

def load (sources : ProcessPin.Files) (lib cli supplementary : ByteArray)
    (libLayout cliLayout : String) : Option Files := do
  let base ← Record.load sources lib cli supplementary libLayout cliLayout
  let typed ← TypedCharsetRegions14.load (Artifact.rows base.pin.mir)
  return ⟨base,typed⟩

theorem load_iff {sources : ProcessPin.Files} {lib cli supplementary : ByteArray}
    {libLayout cliLayout : String} {f : Files} :
    load sources lib cli supplementary libLayout cliLayout = some f ↔
      Record.load sources lib cli supplementary libLayout cliLayout = some f.base ∧
      TypedCharsetRegions14.load (Artifact.rows f.base.pin.mir) = some f.typed := by
  constructor
  · intro accepted
    unfold load at accepted
    obtain ⟨base,hb,accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨typed,ht,accepted⟩ := Option.bind_eq_some_iff.mp accepted
    cases accepted
    exact ⟨hb,ht⟩
  · rintro ⟨hb,ht⟩
    simp [load,hb,ht]

theorem loaded {sources : ProcessPin.Files} {lib cli supplementary : ByteArray}
    {libLayout cliLayout : String} {f : Files}
    (accepted : load sources lib cli supplementary libLayout cliLayout = some f) :
    certify f.base.pin = some f.cert := by
  obtain ⟨hb,ht⟩ := load_iff.mp accepted
  exact certify_iff.mpr ⟨ht,CaptureAdmission13.record_loaded hb⟩

theorem record_bound {sources : ProcessPin.Files} {lib cli supplementary : ByteArray}
    {libLayout cliLayout : String} {f : Files}
    (_accepted : load sources lib cli supplementary libLayout cliLayout = some f) :
    Record.Bound f.base ∧ TypedCharsetRegions14.Image.Checked f.typed ∧ ReleaseEvidence13.Verified f.base.cert :=
  ⟨Record.files_bound f.base,f.typed.checked,ReleaseEvidence13.verified f.base.cert⟩

def runAt (c : Certificate pin) (m : BuilderDispatch.Memory) (host : Command42.Host)
    (snap : ConfigSnapshot.Snapshot) (argv : List String) : Option Command42.Result :=
  Command42.runAt c.base m host snap argv

def run (c : Certificate pin) (m : BuilderDispatch.Memory) (host : Command42.Host)
    (argv : List String) : Option Command42.Result :=
  runAt c m host .defaults argv

theorem run_eq (c : Certificate pin) (m : BuilderDispatch.Memory) (host : Command42.Host)
    (argv : List String) : run c m host argv = Command42.run c.base m host argv := rfl

/- These typed operations use the *actual* admitted command's semantic
    program, not a second program provided independently by the caller. -/
open MirNormalization14 (WordInterval Vector project)
open MirBorrow14 (Cell Ref read)

theorem cursor_init (c : Certificate pin) (input : String) (data : cfg) :
    (MirCursor14.newBody (MirCursor14.createArgs input data)).bind MirCursorBridge14.parserView =
      CursorRoute.init (CommandParser13.cursor c.base).program input :=
  MirCursorBridge14.init_transfer (CommandParser13.cursor c.base) input data

theorem cursor_bump (c : Certificate pin) (cell : Cell (MirCursor14.Cursor cfg)) (r : Ref)
    (s : MirCursor14.Cursor cfg) (live : read cell r = some s)
    (exclusive : r.loan.kind = .exclusive) (related : MirCursorModel14.Related s)
    (width : s.input.utf8ByteSize < 2^64) :
    (MirBump14.body cell (MirBump14.parentArgs r)).bind MirCursorBridge14.consumeView =
      CursorRoute.bump (CommandParser13.cursor c.base).program (MirCursorBridge14.state s) :=
  MirCursorBridge14.bump_transfer (CommandParser13.cursor c.base) cell r s live exclusive related width

theorem union_transfer (c : Certificate pin) (left right : Vector) (l r : Ref)
    (xs ys : List WordInterval) (hl : read left l = some xs) (hr : read right r = some ys)
    (width : xs.length+ys.length < 2^64) :
    (MirUnion14.body left right l r).map (fun out => .ok (out.value.map project)) =
      c.base.semantic.charset.union.val.run (xs.map project) (ys.map project) :=
  MirSetTransfer14.union_transfer c.base.semantic.charset left right l r xs ys hl hr width

theorem intersect_transfer (c : Certificate pin) (left right : Vector) (l r : Ref)
    (xs ys : List WordInterval) (hl : read left l = some xs) (hr : read right r = some ys)
    (widthL : xs.length < 2^64) (widthR : ys.length < 2^64) :
    (MirIntersect14.body left right l r).map (fun out => .ok (out.value.map project)) =
      c.base.semantic.charset.intersect.val.run (xs.map project) (ys.map project) :=
  MirSetTransfer14.intersect_transfer c.base.semantic.charset left right l r xs ys hl hr widthL widthR

theorem subtract_transfer (c : Certificate pin) (left right : Vector) (l r : Ref)
    (xs ys : List WordInterval) (hl : read left l = some xs) (hr : read right r = some ys) :
    (MirSubtract14.body left right l r).map (fun out => .ok (out.value.map project)) =
      some (c.base.semantic.charset.subtract.val.run (xs.map project) (ys.map project)) :=
  MirSetTransfer14.subtract_transfer c.base.semantic.charset left right l r xs ys hl hr

theorem complement_transfer (c : Certificate pin) (input : Vector) (r : Ref)
    (mode : Alphabet) (xs : List WordInterval) (live : read input r = some xs) :
    (MirAlphabet14.complement input r mode).map (fun out => .ok (out.value.map project)) =
      some (c.base.semantic.charset.subtract.val.run (RustCharsetPrimitives.alphabetIntervals mode) (xs.map project)) :=
  MirSetTransfer14.complement_transfer c.base.semantic.charset input r mode xs live

theorem clipped_transfer (c : Certificate pin) (input : Vector) (r : Ref)
    (mode : Alphabet) (xs : List WordInterval) (live : read input r = some xs)
    (width : xs.length < 2^64) :
    (MirAlphabet14.clipped input r mode).map (fun out => .ok (out.value.map project)) =
      c.base.semantic.charset.intersect.val.run (xs.map project) (RustCharsetPrimitives.alphabetIntervals mode) :=
  MirSetTransfer14.clipped_transfer c.base.semantic.charset input r mode xs live width

theorem lookup_transfer (c : Certificate pin) (v : Vector) (r : Ref)
    (xs : List WordInterval) (label : RustAstAdapter.CheckedSet) (ch : Scalar)
    (live : read v r = some xs) (width : xs.length < 2^64)
    (related : label.val = xs.map project) :
    MirLookup14.body v r ch = PackedLabel.contains c.base.semantic.charsetInputs.code.val.lookup label ch :=
  MirSemanticBridge14.lookup_transfer c.base.semantic.charsetInputs v r xs label ch live width related

theorem dot_transfer (c : Certificate pin) (layout : MirBox14.Layout) (owner : Nat)
    (address : MirBox14.Usize) (mode : Alphabet) (newline : Bool) (k : Nat)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh (owner+4) address)) = true) :
    (MirDot14.run layout owner address mode newline).map (fun result => result.value.map project) =
      CharsetAny13.run (CharsetAny13.linkedCalls c.base.semantic.charset) c.base.semantic.dot.code.val
        mode newline (9+k) 0 {} :=
  MirDotAdmission14.transfer c.base.semantic.dot c.base.semantic.charset layout owner address mode newline k admitted

theorem shorthand_transfer (c : Certificate pin) (addr : MatchRelB2MirEndpoint.Address)
    (owner : Nat) (policy : RegexSourceLanguage.Policy) (ch : Char) :
    (MirShorthandDispatch14.run addr owner policy.alphabet ch).map Except.ok =
      ShorthandRoute.run c.base.semantic.shorthand.program.val policy.alphabet (some addr.value) ch := by
  rw [c.base.semantic.shorthand.program.property]
  exact MirShorthandDispatch14.run_exact addr owner policy ch

/-- The compared bit is obtained from the same worker replay used by the
    command's witness plan. The typed execution consumes the live report
    record for the verdict and the actual observed replay bit. -/
theorem witness_transfer (c : Certificate pin) (rs : RustNfaArena.Resources)
    (g : RustNfaArena.Nfa) (input : String) (owners : List RunReport.Allocation)
    (root : Cell MatchReportValidation.Fields) (r : Ref) (a : MatchReportValidation.Fields)
    (live : read root r = some a) :
    (MirEnum14.witness root r (WitnessReplay13.observed (CommandWitness13.forward c.base) rs g input)).map Prod.fst =
      (WitnessReplay13.plan c.base.semantic.witness c.base.semantic.enums
        (CommandWitness13.forward c.base) rs g input owners a.verdict).result := by
  rw [WitnessReplay13.plan_exact]
  exact MirEnum14.witness_exact root r a _ live

/-- A temporary typed report owner constructed from the returned draft
    closes the gap of allowing an independently supplied verdict. -/
def validateDraft (c : Certificate pin) (rs : RustNfaArena.Resources)
    (g : RustNfaArena.Nfa) (input : String) (draft : RunReport.Draft) : Option Bool := do
  let record := MatchRelA4ValidateRefine.ofRecord draft.record
  let fields : MatchReportValidation.Fields := ⟨record.verdict,record.witness,draft.record.id,draft.record.input⟩
  let (r,root) ← MirBorrow14.borrow (MirBorrow14.fresh 0 fields) .shared
  (MirEnum14.witness root r (WitnessReplay13.observed (CommandWitness13.forward c.base) rs g input)).map Prod.fst

theorem validateDraft_exact (c : Certificate pin) (rs : RustNfaArena.Resources)
    (g : RustNfaArena.Nfa) (input : String) (draft : RunReport.Draft) :
    validateDraft c rs g input draft =
      (WitnessReplay13.plan c.base.semantic.witness c.base.semantic.enums
        (CommandWitness13.forward c.base) rs g input draft.owners
        (MatchRelA4ValidateRefine.ofRecord draft.record).verdict).result := by
  unfold validateDraft
  dsimp only
  rw [MirBorrow14.borrow_fresh]
  let record := MatchRelA4ValidateRefine.ofRecord draft.record
  let fields : MatchReportValidation.Fields := ⟨record.verdict,record.witness,draft.record.id,draft.record.input⟩
  let root := MirBorrow14.fresh 0 fields
  have live : read (MirBorrow14.push root .shared) (MirBorrow14.handle root .shared) = some fields :=
    MirBorrow14.read_new root .shared
  exact witness_transfer c rs g input draft.owners _ _ fields live

theorem draft_validation_status (c : Certificate pin) (rs : RustNfaArena.Resources)
    (time : Public.Time) (g : RustNfaArena.Nfa) (input : String)
    (draft : RunReport.Draft) (out : MatchCleanup.Validation MatchReport.Record)
    (returned : (RunReport.validationPlan (CommandWitness13.forward c.base) rs time g input draft).result = some out) :
    validateDraft c rs g input draft = some (WitnessReplay13.statusBit out.status) := by
  rw [validateDraft_exact]
  exact WitnessReplay13.validation_status c.base.semantic.witness c.base.semantic.enums
    (CommandWitness13.forward c.base) rs time g input draft out returned

end RegexRel.SourceRelation.Checked.TypedCommand14
