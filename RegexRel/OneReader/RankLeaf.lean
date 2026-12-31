import RegexRel.OneReader.ValuePinnedFrameGate
import RegexRel.OneReader.ParserAtomNextReportError

/-! The error-kind equality and error conversion bodies execute in
leaf worlds. Admission checks both the capture and the typed code. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory ParserOuter Leaves
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

inductive ErrorLeaf where
  | kind
  | into

namespace ErrorLeaf

def name : ErrorLeaf → String
  | .kind => "<FrontendErrorKind as PartialEq>::eq"
  | .into => "<FrontendError as Into<AnalyzeError>>::into"

def capture : ErrorLeaf → LinkedBodies.Capture
  | .kind => Leaves.Id.errorKindEq.capture
  | .into => Leaves.Id.inputError.capture

def service : ErrorLeaf → World
  | .kind => Leaves.world Leaves.errorKindTag
  | .into => Leaves.world

def accepts (img : Array String) (e : ErrorLeaf) : Bool :=
  e.capture.check img && directFrameAllowed e.name e.capture &&
    match compile e.capture.text with
    | none => false
    | some g => typedAuditGate e.capture img g

def gate (img : Array String) := accepts img .kind && accepts img .into

theorem accepted {img : Array String} (e : ErrorLeaf) (ok : gate img = true) :
    ∃ code, e.capture.check img = true ∧ directFrameAllowed e.name e.capture = true ∧
      compile e.capture.text = some code ∧ typedAuditGate e.capture img code = true := by
  have yes : accepts img e = true := by
    cases e
    · exact (Bool.and_eq_true_iff.mp ok).1
    · exact (Bool.and_eq_true_iff.mp ok).2
  unfold accepts at yes
  obtain ⟨⟨read,allowed⟩,typed⟩ := (Bool.and_eq_true_iff.mp yes).imp_left Bool.and_eq_true_iff.mp
  split at typed
  · contradiction
  · exact ⟨_,read,allowed,by assumption,typed⟩

def compareInput (a b : Val) (s : Store) : Option Store := do
  let .node x [] := a | none
  let .node y [] := b | none
  guard (validKind x && validKind y)
  return pairFrame s a b

def convertInput (v : Val) (s : Store) : Option Store := do
  let .node "FrontendError" [.node k [],.str _,.nat _,.nat _,hint] := v | none
  guard (validKind k && validHint hint)
  return s.set 1 v

def packet (relation : Bool) (args : List Val) (s : Store) (e : ErrorLeaf) : Option Store :=
  match e with
  | .kind =>
    if relation then
      match args with
      | [.ref owner [0,0],.ref 996 []] =>
        if owner = 20 || owner = 35 || owner = 6 then do
          compareInput (← sub (s owner) [0,0]) (s 996) s
        else none
      | _ => none
    else
      match args with
      | [.ref 7 [0,0],.ref 72 []] => do compareInput (← sub (s 7) [0,0]) (s 72) s
      | _ => none
  | .into =>
    match args with
    | [v] => convertInput v s
    | _ => none

def frame (img : Array String) (s : Store) (e : ErrorLeaf) (initial : Store) : Option Frame := do
  guard (gate img)
  let code ← compile e.capture.text
  return ⟨0,code,1,0,initial,fun final => some (final 0,s)⟩

def select (img : Array String) (relation : Bool) (args : List Val) (s : Store) (e : ErrorLeaf) :=
  (packet relation args s e).bind (frame img s e)

theorem checked {img rel args s e f} (chosen : select img rel args s e = some f) :
    directFrameAllowed e.name e.capture = true ∧ typedAuditGate e.capture img f.code = true ∧ f.pc = 0 := by
  obtain ⟨initial,_,picked⟩ := Option.bind_eq_some_iff.mp chosen
  by_cases h : gate img = true
  · obtain ⟨code,_,allow,compiled,typed⟩ := accepted e h
    simp [frame,h,compiled,guard] at picked
    subst f
    exact ⟨allow,typed,rfl⟩
  · simp [frame,h,guard,failure] at picked

def invoke (e : ErrorLeaf) (f : Frame) := f.invoke (fun _ => e.service)

theorem frame_run {img : Array String} (s : Store) (e : ErrorLeaf) (input : Store) (ok : gate img = true) :
    (frame img s e input).bind (invoke e) = (runChecked e.capture img e.service input).map (·,s) := by
  obtain ⟨code,read,_,compiled,_⟩ := accepted e ok
  rw [runChecked_eq _ _ _ _ read]
  simp [frame,ok,guard,compiled,invoke,Frame.invoke,runText,Option.map_map,Function.comp_def]
  cases run e.service code 1 0 input <;> rfl

theorem kind_run {img : Array String} (a b : Val) (s : Store) (ok : gate img = true) :
    ((compareInput a b s).bind (frame img s .kind)).bind (invoke .kind) =
      (checkedErrorKindEq img a b s).map (·,s) := by
  rw [Option.bind_assoc]
  simp only [frame_run _ _ _ ok]
  unfold compareInput checkedErrorKindEq
  split <;> try rfl
  split <;> try rfl
  simp [guard,Bind.bind]
  split <;> rfl
  all_goals simp only [Option.bind_none,Option.map_none] <;> (split <;> first | rfl | grind)

theorem into_run {img : Array String} (v : Val) (s : Store) (ok : gate img = true) :
    ((convertInput v s).bind (frame img s .into)).bind (invoke .into) =
      (checkedErrorInto img v s).map (·,s) := by
  rw [Option.bind_assoc]
  simp only [frame_run _ _ _ ok]
  unfold convertInput checkedErrorInto
  split <;> try rfl
  simp [guard,Bind.bind]
  split <;> rfl
  all_goals simp only [Option.bind_none,Option.map_none] <;> (split <;> first | rfl | grind)

/-- Operational shape at the two root error sites. The relation
comparison receives a different operand and a different promotion. -/
def reference (img : Array String) (rel : Bool) (args : List Val) (s : Store)
    (e : ErrorLeaf) : Option (Val × Store) :=
  match e with
  | .kind =>
    if rel then
      match args with
      | [.ref owner [0,0],.ref 996 []] =>
        if owner = 20 || owner = 35 || owner = 6 then do
          let a ← sub (s owner) [0,0]
          let result ← checkedErrorKindEq img a (s 996) s
          return (result,s)
        else none
      | _ => none
    else
      match args with
      | [.ref 7 [0,0],.ref 72 []] => do
        let a ← sub (s 7) [0,0]
        let result ← checkedErrorKindEq img a (s 72) s
        return (result,s)
      | _ => none
  | .into =>
    match args with
    | [v] => (checkedErrorInto img v s).map (·,s)
    | _ => none

private theorem entered_kind (img : Array String) (s : Store) (ok : gate img = true)
    (operand : Option Val) (b : Val) :
    (do let a ← operand
        let result ← checkedErrorKindEq img a b s
        pure (result,s)) =
    ((operand.bind (fun a => compareInput a b s)).bind (frame img s .kind)).bind (invoke .kind) := by
  cases operand with
  | none => rfl
  | some a =>
    simp only [Bind.bind,Option.bind_some,kind_run _ _ _ ok]
    cases checkedErrorKindEq img a b s <;> rfl

theorem realizes {img : Array String} (ok : gate img = true) (rel : Bool) (e : ErrorLeaf)
    (args : List Val) (s : Store) :
    reference img rel args s e = (select img rel args s e).bind (invoke e) := by
  cases e with
  | kind =>
    unfold reference select packet
    dsimp only
    split
    · split
      · split
        · exact entered_kind img s ok _ _
        · rfl
      · rfl
    · split
      · exact entered_kind img s ok _ _
      · rfl
  | into =>
    unfold reference select packet
    dsimp only
    split
    · exact (into_run _ _ ok).symm
    · rfl

theorem match_call (img : Array String) (base : World) (e : ErrorLeaf) (args : List Val) (s : Store) :
    (installReportErrorLeaves base img).call e.name args s = reference img false args s e := by
  cases e with
  | kind => rfl
  | into =>
    change (match args with
      | [v] => do let res ← checkedErrorInto img v s; pure (res,s)
      | _ => none) = _
    split
    · rename_i v
      simp [reference]
      cases checkedErrorInto img v s <;> rfl
    · unfold reference
      split <;> first | rfl | grind

end ErrorLeaf
end RegexRel.OneReader.ClosedRegistry
