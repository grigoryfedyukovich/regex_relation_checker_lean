import RegexRel.OneReader.ValueCallFrames

/-! The pinned Match validator has one destructor for the previous witness
relation. Record its acknowledged drop in the validator's private frame
and publish it when the frame returns to Match. -/
namespace RegexRel.OneReader.SyncValidation
open ValueMemory (Frame)

def validatorName : String := "validate_match_witness"
def retirementCell : Nat := 198
def validationJournal : Nat := 95

def recordDrop (args : List Val) (before : Store) (answer : Val × Store) : Val × Store :=
  match args, before 1, answer with
  | [.ref owner [5,0,1],_], .ref reportRoot [], (.node "()" [],after) =>
    if owner = reportRoot then
      match sub (before owner) [5,0,1] with
      | some old@(.str _) => (answer.1,after.set retirementCell (.node "retired" [old]))
      | _ => answer
    else answer
  | _,_,_ => answer

def instrumentWorld (name : String) (w : World) : World :=
  if name = validatorName then
    {w with call := fun n args before =>
      if n = "@drop" then (w.call n args before).map (recordDrop args before)
      else w.call n args before}
  else w

def publish (event : Val) (answer : Val × Store) : Val × Store :=
  match event with
  | .node "retired" [old@(.str _)] =>
    (answer.1,answer.2.set validationJournal (.node "retired" [old,answer.2 validationJournal]))
  | _ => answer

def instrumentFrame (name : String) (args : List Val) (f : Frame) : Frame :=
  if name = validatorName then
    match args with
    | [.ref 55 [],.ref 37 [],.str _] =>
      {f with finish := fun final => (f.finish final).map (publish (final retirementCell))}
    | _ => f
  else f

@[simp] theorem instrumentFrame_code (name : String) (args : List Val) (f : Frame) :
    (instrumentFrame name args f).code = f.code := by
  unfold instrumentFrame
  split
  · split <;> rfl
  · rfl

@[simp] theorem instrumentFrame_pc (name : String) (args : List Val) (f : Frame) :
    (instrumentFrame name args f).pc = f.pc := by
  unfold instrumentFrame
  split
  · split <;> rfl
  · rfl

@[simp] theorem instrumentFrame_fuel (name : String) (args : List Val) (f : Frame) :
    (instrumentFrame name args f).fuel = f.fuel := by
  unfold instrumentFrame
  split
  · split <;> rfl
  · rfl

@[simp] theorem instrumentFrame_initial (name : String) (args : List Val) (f : Frame) :
    (instrumentFrame name args f).initial = f.initial := by
  unfold instrumentFrame
  split
  · split <;> rfl
  · rfl

@[simp] theorem instrumentFrame_callee (name : String) (args : List Val) (f : Frame) :
    (instrumentFrame name args f).callee = f.callee := by
  unfold instrumentFrame
  split
  · split <;> rfl
  · rfl

@[simp] theorem instrumentWorld_tagNumber (name : String) (w : World) :
    (instrumentWorld name w).tagNumber = w.tagNumber := by
  unfold instrumentWorld
  split <;> rfl

@[simp] theorem instrumentWorld_const (name : String) (w : World) :
    (instrumentWorld name w).const = w.const := by
  unfold instrumentWorld
  split <;> rfl

theorem instrumentWorld_call_of_ne_drop (name : String) (w : World) (n : String)
    (args : List Val) (s : Store) (other : n ≠ "@drop") :
    (instrumentWorld name w).call n args s = w.call n args s := by
  unfold instrumentWorld
  split <;> simp [other]

theorem successfulDrop {w : World} {owner : Nat} {old : String} {before after : Store}
    (receiver : before 1 = .ref owner [])
    (live : sub (before owner) [5,0,1] = some (.str old))
    (ack : w.call "@drop" [.ref owner [5,0,1],.str old] before = some (.node "()" [],after)) :
    (instrumentWorld validatorName w).call "@drop" [.ref owner [5,0,1],.str old] before =
      some (.node "()" [],after.set retirementCell (.node "retired" [.str old])) := by
  simp [instrumentWorld,recordDrop,receiver,live,ack]

theorem refusedDrop {w : World} {args : List Val} {s : Store}
    (refused : w.call "@drop" args s = none) :
    (instrumentWorld validatorName w).call "@drop" args s = none := by
  simp [instrumentWorld,refused]

theorem finish_exact (subject : String) (f : Frame) (t : Store) :
    (instrumentFrame validatorName [.ref 55 [],.ref 37 [],.str subject] f).finish t =
      (f.finish t).map (publish (t retirementCell)) := by
  simp [instrumentFrame]

theorem finish_unchanged {subject : String} {f : Frame} {t : Store}
    (unreached : t retirementCell = .released) :
    (instrumentFrame validatorName [.ref 55 [],.ref 37 [],.str subject] f).finish t =
      f.finish t := by
  cases h : f.finish t <;> simp [finish_exact,unreached,h,publish]

theorem finish_refused {subject : String} {f : Frame} {t : Store}
    (refused : f.finish t = none) :
    (instrumentFrame validatorName [.ref 55 [],.ref 37 [],.str subject] f).finish t = none := by
  simp [finish_exact,refused]

end RegexRel.OneReader.SyncValidation
