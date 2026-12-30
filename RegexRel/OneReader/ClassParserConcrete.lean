import RegexRel.OneReader.ClassParserClassWorld
import RegexRel.OneReader.EscapeLiteralClassLiteral
import RegexRel.OneReader.EscapeLiteralEscapeWorld

/-! Concrete dependency composition: every first-party call dispatches to
its own capture-checked interpreter, sharing only the owner and returned
value (and the class-local drop audit). -/
namespace RegexRel.OneReader.ClassParser

def checkedAtomDeps (img : Array String) (cfg : Val) : AtomDeps :=
  ⟨EscapeLiteral.runClassEof img,
   fun owner c sp => EscapeLiteral.invokeLiteral img owner cfg c sp,
   fun owner => EscapeLiteral.invokeEscape img owner cfg true,
   EscapeLiteral.invokeClassLiteral img⟩

def checkedAtom (img : Array String) (owner cfg : Val) (start : Nat) (seen : Bool) : Option (Val × Val) :=
  runAtom img (checkedAtomDeps img cfg) owner cfg start seen

def checkedClass (img : Array String) (clipFuel fuel : Nat) (owner cfg : Val) (start : Nat) : Option (Val × Val) :=
  runClass img (checkedAtomDeps img cfg) clipFuel fuel owner cfg start

def checkedClassAudit (img : Array String) (clipFuel fuel : Nat) (owner cfg : Val) (start : Nat) : Option (Val × Val × Val) :=
  runClassAudit img (checkedAtomDeps img cfg) clipFuel fuel owner cfg start

end RegexRel.OneReader.ClassParser
