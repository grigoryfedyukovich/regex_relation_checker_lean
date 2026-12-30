import RegexRel.OneReader.ClosedCallbackFrame
import RegexRel.OneReader.QueryFmt
import RegexRel.OneReader.ReportHelpers

namespace RegexRel.OneReader.ClosedCallbacks
open LinkedBodies (Capture)

inductive ReportChild where
  | alphabet | query | witness

def reportChildren : List (String × ReportChild) :=
  [(alphabetFmtName,.alphabet), (queryFmtName,.query), (witnessClosureName,.witness)]

def reportChild (name : String) : Option ReportChild :=
  (reportChildren.find? (fun p => p.1 == name)).map Prod.snd

def ReportChild.capture : ReportChild → Capture
  | .alphabet => AlphabetFmt.capture
  | .query => QueryFmt.capture
  | .witness => ReportHelpers.closureBody.capture

def ReportChild.initial (kind : ReportChild) (args : List Val) (s : Store) : Option Store :=
  match kind, args with
  | .alphabet, [r] =>
    match readRef s r with
    | some (.node "Ascii" []) => some (AlphabetFmt.frame true "")
    | some (.node "Unicode" []) => some (AlphabetFmt.frame false "")
    | _ => none
  | .query, [r] => do
    let value@(.node tag []) ← readRef s r | none
    guard (QueryFmt.tag tag < 5)
    return (((emptyStore.set 100 value).set 101 (.str "")).set 1 (.ref 100 [])).set 2 (.ref 101 [])
  | .witness, [_,value@(.str _)] => some (emptyStore.set 2 value)
  | _, _ => none

def ReportChild.finish (kind : ReportChild) (caller output : Store) : Option (Val × Store) :=
  match kind with
  | .alphabet | .query => do
    let .node "Ok" [.node "" []] := output 0 | none
    let text@(.str _) := output 101 | none
    return (text,caller)
  | .witness => some (output 0,caller)

def ReportChild.world (img : Array String) : ReportChild → World
  | .alphabet => AlphabetFmt.world AlphabetFmt.appendWrite
  | .query => QueryFmt.world QueryFmt.appendWrite
  | .witness => ReportHelpers.closureWorld img

def reportInput : Inputs := fun name args s => do
  let kind ← reportChild name
  let initial ← kind.initial args s
  return ⟨kind.capture,initial,kind.finish s⟩

def reportWorldSeed (img : Array String) (name : String) : Option World :=
  (reportChild name).map (ReportChild.world img)

theorem reportInput_exact {name args s input}
    (selected : reportInput name args s = some input) :
    ∃ kind, reportChild name = some kind ∧ kind.initial args s = some input.initial ∧
      input.capture = kind.capture ∧ input.finish = kind.finish s := by
  simp only [reportInput, Bind.bind, Option.bind_eq_some_iff] at selected
  obtain ⟨kind, identified, initial, packet, selected⟩ := selected
  have same := (Option.some.inj selected).symm
  subst input
  exact ⟨kind,identified,packet,rfl,rfl⟩

end RegexRel.OneReader.ClosedCallbacks
