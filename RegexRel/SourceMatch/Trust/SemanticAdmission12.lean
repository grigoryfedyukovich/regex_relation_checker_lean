module

public import RegexRel.SourceMatch.Trust.CharsetAdmission12
public import RegexRel.SourceMatch.Trust.ClassAdmission12
public import RegexRel.SourceMatch.Trust.ParserBranch12
public import RegexRel.SourceMatch.Trust.ParserBridge12
public import RegexRel.SourceMatch.Trust.EnumBridge12
public import RegexRel.SourceMatch.Trust.AnchorBridge12
public import RegexRel.SourceMatch.Trust.SpanOperands13
public import RegexRel.SourceMatch.Trust.ParserControls13
public import RegexRel.SourceMatch.Trust.WitnessDispatch13
public import RegexRel.SourceMatch.Trust.CharsetAny13
public import RegexRel.SourceMatch.Trust.ParserSequence13
public import RegexRel.SourceMatch.Trust.ParserLoop13
public import RegexRel.SourceMatch.Trust.ParserEntry13
public import RegexRel.SourceMatch.Trust.DotCaller13
public import RegexRel.SourceMatch.Trust.EscapeCursor13
public import RegexRel.SourceMatch.Trust.EscapeValue13
public import RegexRel.SourceMatch.Trust.ShorthandInputs13
public import RegexRel.SourceMatch.Trust.GroupCaller13
public import RegexRel.SourceMatch.Trust.CharsetInputs13
public import RegexRel.SourceMatch.Trust.AtomDispatch13
public import RegexRel.SourceMatch.Trust.EnumCallers13
public import RegexRel.SourceMatch.Trust.ParserBoundary13
public import RegexRel.SourceMatch.Trust.ReportOutcome13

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
   ("anchors", AnchorBridge12.admit bodies),
   ("span operands", SpanOperands13.admit bodies && SpanOperands13.closureAccept bodies),
   ("parser controls", ParserControls13.admit bodies),
   ("witness dispatch", WitnessDispatch13.admit bodies),
   ("dot character set", CharsetAny13.admit bodies),
   ("sequence finalizers", ParserSequence13.admit bodies),
   ("sequence calls", ParserLoop13.admit bodies),
   ("parser entry", ParserEntry13.admit bodies),
   ("dot caller", DotCaller13.admit bodies),
   ("escape cursor", EscapeCursor13.admit bodies),
   ("escape value", EscapeValue13.admit bodies),
   ("shorthand inputs", ShorthandInputs13.admit bodies),
   ("group caller", GroupCaller13.admit bodies),
   ("charset inputs", CharsetInputs13.admit bodies),
   ("atom dispatch", AtomDispatch13.admit bodies),
   ("enum callers", EnumCallers13.admit bodies),
   ("parser boundary", ParserBoundary13.admit bodies),
   ("report outcome", ReportOutcome13.admit bodies)]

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
  spans : SpanOperands13.Image rows
  controls : ParserControls13.Image rows
  witness : WitnessDispatch13.Image rows
  dot : CharsetAny13.Image rows
  sequence : ParserSequence13.Image rows
  loop : ParserLoop13.Image rows
  entry : ParserEntry13.Image rows
  dotCaller : DotCaller13.Image rows
  escapeCursor : EscapeCursor13.Image rows
  escapeValue : EscapeValue13.Image rows
  shorthand : ShorthandInputs13.Image rows
  group : GroupCaller13.Image rows
  charsetInputs : CharsetInputs13.Image rows
  atom : AtomDispatch13.Image rows
  enumCallers : EnumCallers13.Image rows
  boundary : ParserBoundary13.Image rows
  reportOutcome : ReportOutcome13.Image rows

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
          let anchors ← AnchorBridge12.load rows
          return ⟨h, program, hc, b, bound, classes, parser, enums, anchors,
            ← SpanOperands13.load rows, ← ParserControls13.load rows, ← WitnessDispatch13.load rows, ← CharsetAny13.load rows,
            ← ParserSequence13.load rows, ← ParserLoop13.load rows, ← ParserEntry13.load rows, ← DotCaller13.load rows, ← EscapeCursor13.load rows,
            ← EscapeValue13.load rows, ← ShorthandInputs13.load rows, ← GroupCaller13.load rows, ← CharsetInputs13.load rows, ← AtomDispatch13.load rows, ← EnumCallers13.load rows, ← ParserBoundary13.load rows, ← ReportOutcome13.load rows⟩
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

/-- The dot-set result consumes the same bound subtraction code, not an
independently supplied complement result. -/
theorem Image.dot_exact (im : Image rows) (mode : Alphabet) (newline : Bool) (k : Nat) :
    CharsetAny13.run (CharsetAny13.linkedCalls im.charset) im.dot.code.val mode newline (9+k) 0 {} =
      some (RustCharsetAlphabet.dotIntervals mode newline) :=
  im.dot.linked im.charset mode newline k

end RegexRel.SourceMatch.Trust.SemanticAdmission12
