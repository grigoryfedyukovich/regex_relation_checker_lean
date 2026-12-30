import RegexRel.OneReader.EscapeLiteralFacts
import RegexRel.OneReader.EscapeLiteralConstructorBasicFacts

namespace RegexRel.OneReader.EscapeLiteral
open EscapeLiteralCode
open Decimal (blank)
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
def classLiteralGate (img : Array String) : Bool :=
  classLiteralCheck img && singletonCheck img && intervalNewCheck img

def classLiteralWorld (img : Array String) : World :=
  { inert with call := fun n args s =>
     match n,args with
     | "CharSet::singleton",[.char c] => (ConstructorWorld.runSingleton img c).map (·,s)
     | _,_ => none }

def invokeClassLiteral (img : Array String) (c : Char) (sp : Val) : Option Val := do
  guard (classLiteralGate img)
  let g ← classLiteralRead
  let t ← run (classLiteralWorld img) g 2 0 ((blank.set 1 (.char c)).set 2 sp)
  return t 0

def runClassLiteral (img : Array String) (c : Char) (lo hi : Nat) : Option Val :=
  invokeClassLiteral img c (FrontendErrors.span lo hi)

def classLiteralValue (c : Char) (sp : Val) : Val :=
  .node "ClassAtom" [CharSets.charset (RustCharsetPrimitives.singleton (RustDebugChar.ofChar c)),
    .node "Some" [.char c],sp]

theorem classLiteral_exact {img} (ready : classLiteralGate img = true) (c : Char) (sp : Val) :
    invokeClassLiteral img c sp = some (classLiteralValue c sp) := by
  have checks := ready
  simp only [classLiteralGate,Bool.and_eq_true] at checks
  obtain ⟨⟨cap,sing⟩, intr⟩ := checks
  have singleton := ConstructorWorld.singleton_exact sing intr c
  unfold invokeClassLiteral
  rw [ready,classLiteralLowered cap]
  simp [guard, run, classLiteralCode, assignAll, End.next,Rhs.eval,Arg.eval,load,
    store,locate,walk,sub,put,Store.set,classLiteralWorld,singleton,classLiteralValue]

end RegexRel.OneReader.EscapeLiteral
