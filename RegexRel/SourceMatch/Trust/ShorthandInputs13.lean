module

public import RegexRel.SourceMatch.Trust.EscapeValue13

/-! Admit shorthand array endpoints, write order, constructor call and
domain projection on the independently selected body table. Reuse the
existing decoded shorthand instruction semantics, and tie its program
to the new table certificate by canonical equality. Normal allocation
and native container effects still use ambient contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ShorthandInputs13

open PublicPin (Body pin56705 pin29704 pin29716 pin29807 pin30663 pin33110
  pin33139 pin33160 pin33173 pin33195)
open CharsetGraph12 (bodyFor certify)
open ShorthandRoute (Program Kind)
open MatchRelB2MirEndpoint (Address)

def templates : List Body := pin56705 :: ShorthandRoute.bodies

def read (bodies : List Body) : Option Program := do
  let select := fun template => (bodyFor template bodies).map (Artifact.rows ∘ Body.program)
  let escape ← select pin56705
  let [selector] ← ShorthandRoute.block escape 14 | none
  let table ← Atom.parseTable "switchInt(copy _14) -> [" selector
  let targets ← Parser.branchPairs escape 37
  let arms ← [16,17,18,19,20,21].mapM fun label => do
    return (label,← ShorthandRoute.readArm escape label)
  let a ← bodyFor pin33139 bodies
  let u ← bodyFor pin33173 bodies
  guard (EscapeValue13.wiring a pin33139 (List.range a.blocks.length) &&
    a.blocks.length == pin33139.blocks.length &&
    EscapeValue13.wiring u pin33173 (List.range u.blocks.length) &&
    u.blocks.length == pin33173.blocks.length)
  return ⟨table,targets,arms,← ShorthandRoute.readCommit escape,← ShorthandRoute.readDigits (← select pin29704),
    ← ShorthandRoute.readArray (← select pin29716) 4 9,← ShorthandRoute.readArray (← select pin29807) 2 7,
    ← ShorthandRoute.readDomain (← select pin33160),← ShorthandRoute.readDomain (← select pin33195),
    ← Parser.branchPairs (← select pin33110) 2,← ShorthandRoute.readComplement (← select pin30663)⟩

def decodeBodies (bs : List Body) : Option {p : Program // p = ShorthandRoute.canonical} :=
  certify ShorthandRoute.canonical (read bs)

def admit (bs : List Body) : Bool := (decodeBodies bs).isSome

structure Image (rows : List String) where
  program : {p : Program // p = ShorthandRoute.canonical}
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some program
  bound : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true

def load (rows : List String) : Option (Image rows) := do
  match h : decodeBodies Fix04.PublicPin.pinBodies with
  | none => none
  | some p =>
    if hb : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true then
      some ⟨p,h,hb⟩ else none

theorem Image.agrees {mir : String} (im : Image (Artifact.rows mir)) (sets : CharsetMatch.Image mir) :
    im.program.val = sets.norm.classes.sh.program :=
  im.program.property.trans sets.norm.classes.sh.expected.symm

theorem Image.construct_exact {mir : String} (im : Image (Artifact.rows mir)) (sets : CharsetMatch.Image mir)
    (a : Option UInt64) (kind : Kind) :
    ShorthandRoute.construct im.program.val a kind =
      ShorthandRoute.construct sets.norm.classes.sh.program a kind := by rw [im.agrees sets]

theorem Image.domain_exact {mir : String} (im : Image (Artifact.rows mir)) (sets : CharsetMatch.Image mir)
    (mode : Alphabet) :
    ShorthandRoute.domainRanges im.program.val mode =
      ShorthandRoute.domainRanges sets.norm.classes.sh.program mode := by rw [im.agrees sets]

theorem Image.run_exact {mir : String} (im : Image (Artifact.rows mir))
    (p : RegexSourceLanguage.Policy) (a : Address) (inside : Bool) (c : Char) :
    ShorthandRoute.run im.program.val p.alphabet (some a.value) c =
      some (.ok ((MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape inside c)).map
        (RustCharsetAlphabet.encodeClass p.alphabet))) := by
  rw [im.program.property,ShorthandRoute.run_policy_exact p a inside]

end RegexRel.SourceMatch.Trust.ShorthandInputs13
