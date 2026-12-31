import RegexRel.OneReader.ClosedDirectSet
import RegexRel.OneReader.ClosedBodySelector

namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory ClosedImage CharsetViews
open private CharsetViews.decodeAlphabet from RegexRel.OneReader.CharsetViews
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def scalarCallName := "Alphabet::scalar_intervals"

def scalarSymbol : Alphabet → String
  | .ascii => "config::Alphabet::scalar_intervals::ASCII"
  | .unicode => "config::Alphabet::scalar_intervals::UNICODE"

def scalarCallerName (parent : String) : Bool :=
  ["CharSet::any","CharSet::complement","CharSet::clipped"].contains parent

def scalarCallerCheck (pin img : Array String) (parent : String) : Bool :=
  scalarCallerName parent &&
    match directBody pin img parent with
    | some body => body.locals.all (fun l => decide (l.1 < 60))
    | none => false

def scalarImageCheck (img : Array String) : Bool :=
  ScalarIntervals.check img &&
    (compile ScalarIntervals.scalarCapture.text).any (typedAuditGate ScalarIntervals.scalarCapture img)

theorem selectScalar_info {img : Array String} {mode : Alphabet} {s : Store} {p : DirectSet}
    (selected : selectScalar img 0 s mode = some p) :
    p.capture = ScalarIntervals.scalarCapture ∧ p.role = .scalar mode ∧
      p.frame.pc = 0 ∧ compile ScalarIntervals.scalarCapture.text = some p.frame.code := by
  simp only [selectScalar,Bind.bind,Option.bind_eq_some_iff] at selected
  obtain ⟨_,_,body,_,t,_,selected⟩ := selected
  split at selected
  · simp only [Option.bind_eq_some_iff] at selected
    obtain ⟨data,_,cast,_,slice,_,selected⟩ := selected
    split at selected
    · simp only [Option.bind_eq_some_iff,pure] at selected
      obtain ⟨_,_,g,code,eq⟩ := selected
      cases Option.some.inj eq
      exact ⟨rfl,rfl,rfl,code⟩
    · contradiction
  · contradiction

theorem scalar_select_typed {img : Array String} {mode : Alphabet} {s : Store} {p : DirectSet}
    (image : scalarImageCheck img = true) (selected : selectScalar img 0 s mode = some p) :
    p.checked img scalarCallName = true := by
  obtain ⟨capture,_,pc,code⟩ := selectScalar_info selected
  have typed := (Bool.and_eq_true_iff.mp image).2
  rw [code] at typed
  have name : directFrameAllowed scalarCallName ScalarIntervals.scalarCapture = true := by decide
  simp [DirectSet.checked,capture,pc,name,show typedAuditGate ScalarIntervals.scalarCapture img p.frame.code = true from typed]

/-- The checked scalar promotion publishes only into the caller's reserved
slot for the chosen Alphabet. The pinned caller layout leaves those slots free. -/
def selectParserScalar (pin img : Array String) (fuel : Nat) (parent : String)
    (args : List Val) (s : Store) : Option (Frame × String) := do
  guard (scalarCallerCheck pin img parent)
  guard (3 ≤ fuel)
  let [mode] := args | none
  let mode ← CharsetViews.decodeAlphabet mode
  let selected ← selectScalar img 0 s mode
  guard (selected.checked img scalarCallName)
  return (selected.frame,scalarSymbol mode)

theorem selectParserScalar_checked {pin img : Array String} {fuel : Nat} {parent : String}
    {args : List Val} {s : Store} {f : Frame} {symbol : String}
    (selected : selectParserScalar pin img fuel parent args s = some (f,symbol)) :
    ∃ cap, directFrameAllowed scalarCallName cap = true ∧ typedAuditGate cap img f.code = true ∧ f.pc = 0 := by
  simp only [selectParserScalar,Bind.bind,Option.bind_eq_some_iff] at selected
  obtain ⟨_,_,_,_,selected⟩ := selected
  split at selected
  · simp only [Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at selected
    obtain ⟨mode,_,p,picked,_,typed,rfl,_⟩ := selected
    simp only [guard] at typed
    split at typed
    · rename_i checked
      have facts := Bool.and_eq_true_iff.mp checked
      obtain ⟨allowed,audit⟩ := Bool.and_eq_true_iff.mp facts.1
      exact ⟨p.capture,allowed,audit,of_decide_eq_true (by simpa using facts.2)⟩
    · contradiction
  · contradiction

def scalarBaseWorld (img : Array String) : String → Option World
  | "config::Alphabet::scalar_intervals::ASCII" => some (DirectSetRole.world img (.scalar .ascii))
  | "config::Alphabet::scalar_intervals::UNICODE" => some (DirectSetRole.world img (.scalar .unicode))
  | _ => none

theorem scalar_base_symbol (img : Array String) (mode : Alphabet) :
    scalarBaseWorld img (scalarSymbol mode) = some (DirectSetRole.world img (.scalar mode)) := by
  cases mode <;> rfl

theorem scalar_base_other (img : Array String) {name : String}
    (ascii : name ≠ scalarSymbol .ascii) (unicode : name ≠ scalarSymbol .unicode) :
    scalarBaseWorld img name = none := by
  unfold scalarBaseWorld
  split
  · exact (ascii rfl).elim
  · exact (unicode rfl).elim
  · rfl

theorem scalar_select_exact {pin img : Array String} {parent : String} {mode : Alphabet}
    {fuel : Nat} {s : Store} (image : scalarImageCheck img = true)
    (caller : scalarCallerCheck pin img parent = true) (enough : 3 ≤ fuel) :
    ∃ p : DirectSet, selectParserScalar pin img fuel parent [ScalarIntervals.tag mode] s =
      some (p.frame,scalarSymbol mode) ∧ p.role = .scalar mode ∧
      compile ScalarIntervals.scalarCapture.text = some p.frame.code ∧
      p.invoke img = some (.ref (ScalarIntervals.root mode) [],
        s.set (ScalarIntervals.root mode) (ScalarIntervals.staticValue mode)) := by
  have old := ScalarIntervals.exact img s mode (Bool.and_eq_true_iff.mp image).1
  rw [selectScalar_call img 0] at old
  obtain ⟨p,selected,eq⟩ := Option.bind_eq_some_iff.mp old
  have checked := scalar_select_typed image selected
  have decode : CharsetViews.decodeAlphabet (ScalarIntervals.tag mode) = some mode := by
    cases mode <;> rfl
  obtain ⟨_,role,_,code⟩ := selectScalar_info selected
  exact ⟨p,by simp [selectParserScalar,caller,enough,checked,decode,selected,guard],role,code,eq⟩

#print axioms scalar_select_exact
end RegexRel.OneReader.ClosedRegistry
