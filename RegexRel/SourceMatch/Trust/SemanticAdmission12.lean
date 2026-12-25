module

public import RegexRel.SourceMatch.Trust.CharsetAdmission12
public import RegexRel.SourceMatch.Trust.ClassAdmission12
public import RegexRel.SourceMatch.Trust.ParserBranch12
public import RegexRel.SourceMatch.Trust.ParserBridge12
public import RegexRel.SourceMatch.Trust.EnumBridge12
public import RegexRel.SourceMatch.Trust.AnchorBridge12

/-! All three semantic gates consume the same versioned MIR bodies as
the command certificate. Program evidence binds their decoded inputs
to the concrete capture. The remaining native-to-model obligations are
explicitly listed under E9 in the release ledger. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.SemanticAdmission12

open PublicPin (Body Bound)

def checks (bodies : List Body) : List (String × Bool) :=
  [("charset", CharsetAdmission12.admit bodies),
   ("class", ClassAdmission12.admit bodies),
   ("parser", ParserBranch12.admit bodies),
   ("anchors", AnchorBridge12.admit bodies)]

def admit (bodies : List Body) : Bool := (checks bodies).all Prod.snd

def enter {α : Type} (bodies : List Body) (k : Unit → Option α) : Option α :=
  if admit bodies then k () else none

theorem reject {α : Type} (bodies : List Body) (k : Unit → Option α)
    (bad : admit bodies = false) : enter bodies k = none := by
  simp [enter,bad]

def charsetStarts : List Nat := [30035,30293,30460,30736]

structure Image (rows : List String) where
  admitted : admit Fix04.PublicPin.pinBodies = true
  charset : CharsetAdmission12.Program
  charsetDecoded : CharsetAdmission12.decodeBodies Fix04.PublicPin.pinBodies = some charset
  charsetBound : GuardMir.check rows charsetStarts = true
  charsetImageBodies : CharsetAdmission12.checkImageBodies rows Fix04.PublicPin.pinBodies = true
  classes : ClassAdmission12.Image rows
  parser : ParserBranch12.Image rows
  enums : EnumBridge12.Image parser
  anchors : AnchorBridge12.Image rows

def load (rows : List String) : Option (Image rows) := do
  if h : admit Fix04.PublicPin.pinBodies = true then
    if b : GuardMir.check rows charsetStarts = true then
      if bound : CharsetAdmission12.checkImageBodies rows Fix04.PublicPin.pinBodies = true then
        match hc : CharsetAdmission12.decodeBodies Fix04.PublicPin.pinBodies with
        | none => none
        | some program =>
          let classes ← ClassAdmission12.load rows
          let parser ← ParserBranch12.load rows
          let enums ← EnumBridge12.load parser
          return ⟨h, program, hc, b, bound, classes, parser, enums, ← AnchorBridge12.load rows⟩
      else none
    else none
  else none

theorem Image.charset_selected (im : Image rows) (mem : first ∈ charsetStarts) :
    ∃ b, Fix04.PublicPin.pinBodies.find? (·.first == first) = some b ∧ Bound b rows :=
  GuardMir.selected im.charsetBound mem

/-- Bind by the unique-signature selector used in the character-set
decoders. The start-based selector remains available for route inventories. -/
theorem Image.charset_decoded_body (im : Image rows)
    (mem : template ∈ CharsetAdmission12.templates)
    (selected : CharsetGraph12.bodyFor template Fix04.PublicPin.pinBodies = some body) :
    Bound body rows :=
  CharsetAdmission12.checked_body im.charsetImageBodies mem selected

end RegexRel.SourceMatch.Trust.SemanticAdmission12
