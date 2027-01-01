import RegexRel.OneReader.ReportBackendMetadataCallers
import RegexRel.OneReader.WorldExtension

/-! The actual Match report's verdict comparison is a first-party derived
PartialEq body, not an external string-equality callback. It resolves the
two borrowed enum places, refuses malformed tags, and runs the pinned
one-block body using its real discriminant numbering. -/
namespace RegexRel.OneReader.ReportVerdictLeaf
open MatchRelA4BaseReport (Runtime Value)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def validTag (x : String) : Prop := x ∈ ["Yes","No","Unknown","Unsupported"]
instance (x : String) : Decidable (validTag x) := inferInstanceAs (Decidable (x ∈ ["Yes","No","Unknown","Unsupported"]))

def gate (img : Array String) : Bool := Leaves.Id.verdictEq.capture.check img

theorem tag_eq {a b : String} (ha : validTag a) (hb : validTag b) :
    (Leaves.verdictTag a == Leaves.verdictTag b) = (a == b) := by
  simp only [validTag,List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> rfl

def checkPair (img : Array String) (a b : String) : Option Val := do
  guard (decide (validTag a ∧ validTag b))
  Leaves.runChecked Leaves.Id.verdictEq.capture img (Leaves.world Leaves.verdictTag)
    (Leaves.pairFrame BaseReport.scratch (.node a []) (.node b []))

theorem checkPair_exact {img a b} (ok : gate img = true) (ha : validTag a) (hb : validTag b) :
    checkPair img a b = some (.bool (a == b)) := by
  simp [checkPair,guard,ha,hb,Leaves.runChecked_eq _ _ _ _ ok,Leaves.verdictEq_exact,tag_eq ha hb]

theorem checkPair_success {img a b v} (ok : gate img = true) (ran : checkPair img a b = some v) :
    validTag a ∧ validTag b ∧ v = .bool (a == b) := by
  by_cases h : validTag a ∧ validTag b
  · rw [checkPair_exact ok h.1 h.2] at ran
    cases ran
    exact ⟨h.1,h.2,rfl⟩
  · simp [checkPair,guard,h] at ran

def readPair (s : Store) : List Val → Option (String × String)
  | [a,b] => do
    let (none,.node left []) ← receiver s a | none
    let (none,.node right []) ← receiver s b | none
    return (left,right)
  | _ => none

def checkedCall (img : Array String) (args : List Val) (s : Store) : Option (Val × Store) :=
  (readPair s args).bind fun (a,b) => (checkPair img a b).map (·,s)

def oldCall (args : List Val) (s : Store) : Option (Val × Store) :=
  (readPair s args).map fun (a,b) => (.bool (a == b),s)

theorem oldCall_exact (img : Array String) (r : Runtime) (enc : Value → Val) (args : List Val) (s : Store) :
    (ReportBackendMetadata.outcomeWorld img r enc).call "<Verdict as PartialEq>::eq" args s = oldCall args s := by
  cases args with
  | nil => rfl
  | cons a args =>
    cases args with
    | nil => rfl
    | cons b args =>
      cases args with
      | cons c args => rfl
      | nil =>
        change (do
          let (none,.node left []) ← receiver s a | none
          let (none,.node right []) ← receiver s b | none
          return (.bool (left == right),s)) = oldCall [a,b] s
        simp only [oldCall,readPair]
        cases ha : receiver s a with
        | none => simp [ha]
        | some pair =>
          rcases pair with ⟨m,v⟩
          cases m <;> cases v <;> simp [ha]
          rename_i tag fields
          cases fields with
          | cons x xs => rfl
          | nil =>
            cases hb : receiver s b with
            | none => simp [hb]
            | some pair =>
              rcases pair with ⟨m,v⟩
              cases m <;> cases v <;> simp [hb]
              rename_i tag' fields'
              cases fields' <;> rfl

def world (img : Array String) (r : Runtime) (enc : Value → Val) : World :=
  let old := ReportBackendMetadata.outcomeWorld img r enc
  {old with call := fun name args s =>
    if name = "<Verdict as PartialEq>::eq" then checkedCall img args s else old.call name args s}

theorem checkedCall_eq {img args s a b} (ok : gate img = true) (read : readPair s args = some (a,b))
    (ha : validTag a) (hb : validTag b) : checkedCall img args s = oldCall args s := by
  simp [checkedCall,oldCall,read,checkPair_exact ok ha hb]

/-- A successful stricter comparison is always the original value-model
comparison. An invalid tag or corrupted body cannot become a success. -/
theorem checkedCall_success {img args s v t} (ok : gate img = true)
    (ran : checkedCall img args s = some (v,t)) : oldCall args s = some (v,t) := by
  obtain ⟨⟨a,b⟩,read,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨val,pair,eq⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨ha,hb,model⟩ := checkPair_success ok pair
  subst val
  cases eq
  simp [oldCall,read]

theorem strictExt {img r enc} (ok : gate img = true) :
    WorldExt (world img r enc) (ReportBackendMetadata.outcomeWorld img r enc) := by
  refine ⟨rfl,rfl,?_⟩
  intro name args s v t ran
  by_cases h : name = "<Verdict as PartialEq>::eq"
  · subst name
    change checkedCall img args s = some (v,t) at ran
    rw [oldCall_exact]
    exact checkedCall_success ok ran
  · simpa [world,h] using ran

theorem old_unchanged (img r enc name args s v t)
    (ran : (ReportBackendMetadata.outcomeWorld img r enc).call name args s = some (v,t)) : t = s := by
  by_cases base : name = "base_report"
  · subst name
    change (ReportBackendMetadata.baseInvokeArgs img r enc s args).map (·,s) = some (v,t) at ran
    obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp ran
    exact (Prod.mk.inj eq).2.symm
  · exact MatchOutcomeNested.unchanged img r enc name args s v t (by simpa [ReportBackendMetadata.outcomeWorld,base] using ran)

end RegexRel.OneReader.ReportVerdictLeaf
