import RegexRel.OneReader.RelationAlphabetRepresentatives
import RegexRel.OneReader.RelationSearchWorldFacts

/-! Install the checked alphabet interpreter in both actual BFS bodies. The
outgoing iterator's read-only &CharSet values were obtained by dereferencing
the checked transition-label callback. Decode those values, rebase them
onto the local immutable slice, and execute the same generic T MIR. The
output is read back from the actual returned Vec<char>, not supplied by an
oracle. -/
namespace RegexRel.OneReader.RelationAlphabet
open RustSearchMachine (Query)
open RelationSearch (Services)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def readChars (xs : List Val) : Option (List Char) := xs.mapM fun
  | .char c => some c
  | _ => none
@[simp] theorem readChars_exact (xs : List Char) : readChars (xs.map Val.char) = some xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp [readChars] at ih
    simp [readChars,List.mapM_cons,ih]

def checkedRepresentatives (img : Array String) (address : Nat) (labels : List Val) : Option (List Char) := do
  let decoded ← labels.mapM readCharSet
  let .node "Vec" vals ← invokeRepresentatives img address decoded | none
  readChars vals

def checkedServices (img : Array String) (address : Nat) (svc : Services) : Services :=
  {svc with representatives := checkedRepresentatives img address}

theorem checkedCall (img : Array String) (address : Nat) (q : Query) (svc : Services)
    (s : Store) (ref : Val) :
    (RelationSearch.proofWorld img q (checkedServices img address svc)).call "representative_chars::<&CharSet>" [ref] s =
      (do let .node "slice" labels ← RelationSearch.deref s ref | none
          let cs ← checkedRepresentatives img address labels
          return (.node "Chars" (cs.map Val.char),s)) := rfl

end RegexRel.OneReader.RelationAlphabet
