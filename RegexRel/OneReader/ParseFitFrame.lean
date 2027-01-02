import RegexRel.OneReader.ParseFitSelection
import RegexRel.OneReader.ParserOuterCode
import RegexRel.OneReader.SyncWorkerCapture

/-! Identify the ordinary stack frame of the shared parser. The body
comes from the independent control image and keeps the standard return
translation, including the entire caller store. -/
namespace RegexRel.OneReader.ClosedRegistry.ParseFit
open ClosedImage ClosedStack ValueMemory ParserOuter
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

def location : Location := ⟨79011,79032,79069,9⟩

theorem capture_of_check {pin : Array String} (h : parseCheck pin = true) :
    readCapture location pin = some parseCapture := by
  have checked := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1).1
  exact SyncReport.read_checked checked rfl rfl rfl (by decide) (by decide)
    (SyncWorker.reopen_exact _)

set_option cbv.maxSteps 4000000 in
private theorem parse_signature :
    signatureDecls parseCapture.signature = some [(1,"&str"),(2,"&Config")] := by
  cbv

/-- Check the captured outer body and the ordinary typed lowering used by
the installed frame selector. -/
def parseFrameCheck (pin : Array String) : Bool :=
  parseCheck pin && typedAuditGate parseCapture pin parseCode

theorem typed_of_check {pin : Array String} (h : parseFrameCheck pin = true) :
    typedAuditGate parseCapture pin parseCode = true :=
  (Bool.and_eq_true_iff.mp h).2

theorem body_exact {pin img : Array String} {b : Body}
    (check : parseFrameCheck pin = true) (found : directBody pin img "parse" = some b) :
    b.capture = parseCapture ∧ b.code = parseCode := by
  have start : directBodyStart "parse" = some 79011 := rfl
  have whereAt : ClosedImage.location 79011 = some location := rfl
  have capture := capture_of_check (Bool.and_eq_true_iff.mp check).1
  exact body_lookup_capture start whereAt capture (typed_of_check check) found

def owner : Portal → Nat
  | .membership => 70
  | _ => 994

def args (p : Portal) (text : String) : List Val := [.str text,.ref (owner p) []]

theorem select_stack {pin img : Array String} {b : Body} (p : Portal)
    (check : parseFrameCheck pin = true) (found : directBody pin img "parse" = some b)
    (fuel : Nat) (text : String) (s : Store) :
    ClosedStack.select pin img fuel "parse" (args p text) s =
      some (makeFrame b parseCode fuel (args p text) s) := by
  have body := body_exact check found
  have ordinary : parserCharSwitchAllowed b.capture = false := by rw [body.1]; decide
  have arity : arguments b (args p text) = true := by
    unfold arguments
    rw [body.1]
    rw [parse_signature]
    change (true && decide (2 < width b)) = true
    have space := cast_private b
    simp [show 2 < width b by omega]
  rw [←body.2]
  exact select_checked_code found ordinary (args p text) arity fuel s

theorem parse_direct (p : Portal) : p.core.policy.child "parse" = true := by cases p <;> decide

theorem prepare_outer (cfg : Setup) (p : Portal) (vs : List Val) (s : Store) (f : Frame) :
    Sync.prepare cfg.pin cfg.img p.core.journalOwner "parse" vs s f = some f := by
  have available : Sync.available cfg.pin cfg.img "parse" = true := rfl
  have ready : prepared cfg.pin cfg.img "parse" f = some f :=
    prepared_identity (by rfl) (by rfl) (by rfl)
  unfold Sync.prepare
  rw [ite_eq_left available,ready]
  cases p <;> rfl

theorem pick_outer (cfg : Setup) (p : Portal) {b : Body}
    (check : parseFrameCheck cfg.pin = true) (found : directBody cfg.pin cfg.img "parse" = some b)
    (text : String) (s : Store) :
    cfg.pickRoot p.core "parse" (args p text) s =
      some (makeFrame b parseCode cfg.fuel (args p text) s,.direct "parse") := by
  have kind : "parse" ≠ ErrorLeaf.kind.name := by decide
  have into : "parse" ≠ ErrorLeaf.into.name := by decide
  have budget : "parse" ≠ Budget.name := by decide
  have size : "parse" ≠ Ranked.sizeName := by decide
  have callback : ClosedCallbacks.isChildName "parse" = false := by decide
  simp [Setup.pickRoot,kind,into,budget,size,Setup.standardPick,callback,show "parse" ≠ scalarCallName by decide,
    select_stack p check found,prepare_outer]

theorem core_call (cfg : Setup) (p : Portal) (depth : Nat) {b : Body}
    (check : parseFrameCheck cfg.pin = true) (found : directBody cfg.pin cfg.img "parse" = some b)
    (text : String) (s : Store) :
    (cfg.machine.eval (depth+1) p.core).call "parse" (args p text) s =
      (run (cfg.machine.eval depth (.direct "parse")) parseCode cfg.fuel 0
        (enter (width b) (args p text) s)).bind (finish (width b)) := by
  have picked : cfg.machine.pick p.core "parse" (args p text) s =
      some (makeFrame b parseCode cfg.fuel (args p text) s,.direct "parse") := by
    have foundFrame := pick_outer cfg p check found text s
    cases p <;> exact foundFrame
  rw [eval_selected_child _ _ _ _ (parse_direct p) picked]
  rfl

/-- The two live operands after the primary call's stack adjustment.
The configuration remains borrowed from the original caller. -/
theorem initial_fields (b : Body) (p : Portal) (s : Store) (text : String) :
    let initial := enter (width b) (args p text) s
    initial 1 = .str text ∧
    initial 2 = .ref (owner p + width b) [] ∧
    initial (owner p + width b) = push (width b) (s (owner p)) ∧
    parent (width b) initial = s := by
  intro initial
  have space := cast_private b
  refine ⟨?_,?_,?_,parent_enter _ _ _⟩
  · exact argument (k := width b) (i := 0) s (args := args p text) (by omega) rfl
  · exact argument (k := width b) (i := 1) s (args := args p text) (by omega) rfl
  · have notLocal : ¬ owner p + width b < width b := by omega
    simp [initial,enter,notLocal]

end RegexRel.OneReader.ClosedRegistry.ParseFit
