import RegexRel.OneReader.ParserAtomNextGroupCloseDefs
import RegexRel.OneReader.ParserAtomNextGroupExtend

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

/-- The only recursive result expected at the atom-to-alternation edge. -/
inductive AltAnswer where
  | failure (diagnostic : Val) (next : Nat)
  | success (kind : Val) (lo hi next : Nat)

def AltAnswer.out : AltAnswer → Val
  | .failure diagnostic _ => err diagnostic
  | .success kind lo hi _ => ok (expr kind lo hi)

def AltAnswer.next : AltAnswer → Nat
  | .failure _ next => next
  | .success _ _ _ next => next

def groupBranchSpec (inner : AltAnswer) (input : String) (pos : Nat) (e : Entry) : Val × Nat :=
  if ((peek input pos).map fun x => x.character.toNat) = some 63 then
    match peek input pos with
    | some look => (err (FrontendErrors.error (.node "Unsupported" []) groupPrefixMessage e.offset
          (look.offset+1) (FrontendErrors.present groupPrefixHint)),pos)
    | none => (err .released,pos)
  else
    match inner with
    | .failure diagnostic next => (err diagnostic,next)
    | .success kind _ _ next => closeSpec input next e.offset kind

def atomSpec (mode : Alphabet) (newline : Bool) (inner : AltAnswer) (input : String) (pos : Nat) : Option (Val × Nat) :=
  match peek input pos with
  | some e => if leafTarget e.character = 17 then some (groupBranchSpec inner input (pos+1) e)
              else leafSpec mode newline input pos
  | none => leafSpec mode newline input pos

theorem leafIntoGroup {img : Array String} (gate : groupCheck img = true) (clip classFuel fuel : Nat)
    (alt : AltCall) (owner cfg out next : Val)
    (ran : runLeafAtom img clip classFuel fuel owner cfg = some (out,next)) :
    ∀ extra, runAtomWithAlt img clip classFuel (fuel+extra) alt owner cfg = some (out,next) := by
  let g := groupReadyOfCheck gate
  simp [runLeafAtom,g.base.body] at ran
  cases executed : run (leafWorld img clip classFuel) code56131 fuel 0 (leafFrame owner cfg) with
  | none => simp [executed] at ran
  | some t =>
    simp [executed] at ran
    intro extra
    simp [runAtomWithAlt,gate,runGroupExt img clip classFuel alt code56131 fuel extra 0 (leafFrame owner cfg) t executed,ran.1,ran.2]

end RegexRel.OneReader.ParserAtomLeaves
