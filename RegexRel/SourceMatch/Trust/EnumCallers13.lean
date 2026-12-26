module

public import RegexRel.SourceMatch.Trust.EnumBridge12
public import RegexRel.SourceMatch.Trust.EscapeValue13

/-! Connect the four derived equality decoders to their selected caller
field, promoted enum, returned bit and actual continuation. The enum tags
originate in the independent Debug readers. This is the caller projection,
not a proof of physical Rust enum layout or the effects of each continuation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.EnumCallers13

open PublicPin (Body pin9032 pin9137 pin14920 pin15145 pin15156 pin15354 pin57159 pin57271)
open CharsetGraph12 (bodyFor certify)
open MatchReportValidation (Verdict)
open MatchRelA4Unsupported (ErrorKind)

structure Call where
  name : String
  branch : RepeatGuard10.Switch
  deriving DecidableEq, Repr

def readPromotion (b : Body) (kind : String) : Option String := do
  let [block] := b.blocks | none
  let [line,ref] := block.statements | none
  guard (ref == "_0 = &_1;" && block.terminator == "return;")
  RepeatGuard10.enclosed line ("_1 = " ++ kind ++ "::") ";"

def readCall (caller reference promotion : Body) (call branch : Nat)
    (localName kind : String) (fixed : List Nat) : Option Call := do
  guard (caller.blocks.length == reference.blocks.length &&
    EscapeValue13.wiring caller reference (call::fixed))
  let block ← caller.blocks[branch]?
  guard block.statements.isEmpty
  return ⟨← readPromotion promotion kind,
    ← ParserControls13.readSwitch block.terminator ("switchInt(move " ++ localName ++ ") -> [")⟩

structure Code where
  orientation : Call
  orientationRoute : RepeatGuard10.Switch
  error : Call
  report : Call
  alphabet : Call
  deriving DecidableEq, Repr

def canonical : Code :=
  ⟨⟨"Auto",⟨[(0,3)],2⟩⟩,⟨[(0,5),(1,6),(2,5)],4⟩,
    ⟨"Unsupported",⟨[(0,8)],7⟩⟩,⟨"No",⟨[(0,16)],13⟩⟩,⟨"Ascii",⟨[(0,10)],2⟩⟩⟩

def templates : List Body := [pin9032,pin9137,pin14920,pin15145,pin15156,pin15354,pin57159,pin57271]

def read (bs : List Body) : Option Code := do
  let orientation ← bodyFor pin9032 bs
  let errorReference ← bodyFor pin14920 Fix04.PublicPin.pinBodies
  let route ← orientation.blocks[3]?
  guard (route.statements == ["_10 = discriminant(((*_1).1: analysis::Orientation));"])
  return ⟨← readCall orientation pin9032 (← bodyFor pin9137 bs) 0 1 "_6" "Orientation" [2,4,5,6,7,8,9,10,11,12,13,14,15],
    ← ParserControls13.readSwitch route.terminator "switchInt(move _10) -> [",
    ← readCall (← bodyFor pin14920 bs) errorReference (← bodyFor pin15145 bs) 4 6 "_12" "FrontendErrorKind" [0,1,2,3,7,8,9,10,11,34],
    ← readCall (← bodyFor pin15156 bs) pin15156 (← bodyFor pin15354 bs) 11 12 "_31" "Verdict" [9,10,13,14,15,16],
    ← readCall (← bodyFor pin57159 bs) pin57159 (← bodyFor pin57271 bs) 0 1 "_4" "Alphabet" [2,3,4,5,6,7,8,9,10,11,12]⟩

def decodeBodies (bs : List Body) : Option {p : Code // p = canonical} := certify canonical (read bs)
def admit (bs : List Body) : Bool := (decodeBodies bs).isSome

structure Image (rows : List String) where
  code : {p : Code // p = canonical}
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some code
  bound : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true

def load (rows : List String) : Option (Image rows) := do
  match h : decodeBodies Fix04.PublicPin.pinBodies with
  | none => none
  | some p => if hb : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true then
      some ⟨p,h,hb⟩ else none

def route (c : Call) (comparison : Option Bool) : Option Nat :=
  comparison.map fun result => c.branch.target (if result then 1 else 0)

def orientationRun {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enums : EnumBridge12.Image parser) (o : RegexConfig.Orientation) : Option (Bool × Nat) := do
  let dest ← route im.code.val.orientation
    (EnumBridge12.compare parser 0 enums.orientation.tags (EnumBridge12.orientationName o) im.code.val.orientation.name)
  guard (dest == 2 || dest == 3)
  let tag ← enums.orientation.tags.lookup (EnumBridge12.orientationName o)
  return (dest == 2, im.code.val.orientationRoute.target tag)

theorem orientation_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enums : EnumBridge12.Image parser) (o : RegexConfig.Orientation) :
    orientationRun im enums o = some (decide (o = .auto),if o = .reversed then 6 else 5) := by
  unfold orientationRun
  rw [im.code.property]
  change (do
    let dest ← route canonical.orientation
      (EnumBridge12.compare parser 0 enums.orientation.tags (EnumBridge12.orientationName o)
        (EnumBridge12.orientationName .auto))
    guard (dest == 2 || dest == 3)
    let tag ← enums.orientation.tags.lookup (EnumBridge12.orientationName o)
    return (dest == 2,canonical.orientationRoute.target tag)) = _
  rw [EnumBridge12.orientation_exact,EnumBridge12.orientation_tag_exact]
  cases o <;> rfl

def errorRun {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enums : EnumBridge12.Image parser) (e : ErrorKind) : Option Nat :=
  route im.code.val.error (EnumBridge12.compare parser 2 enums.errorKind.tags
    (EnumBridge12.errorName e) im.code.val.error.name)

theorem error_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enums : EnumBridge12.Image parser) (e : ErrorKind) :
    errorRun im enums e = some (if e = .unsupported then 7 else 8) := by
  unfold errorRun
  rw [im.code.property]
  change route canonical.error (EnumBridge12.compare parser 2 enums.errorKind.tags
    (EnumBridge12.errorName e) (EnumBridge12.errorName .unsupported)) = _
  rw [EnumBridge12.error_exact]
  cases e <;> rfl

def reportRun {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enums : EnumBridge12.Image parser) (v : Verdict) : Option Nat :=
  route im.code.val.report (EnumBridge12.compare parser 3 enums.verdict.tags
    (EnumBridge12.verdictName v) im.code.val.report.name)

theorem report_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enums : EnumBridge12.Image parser) (v : Verdict) :
    reportRun im enums v = some (if v = .no then 13 else 16) := by
  unfold reportRun
  rw [im.code.property]
  change route canonical.report (EnumBridge12.compare parser 3 enums.verdict.tags
    (EnumBridge12.verdictName v) (EnumBridge12.verdictName .no)) = _
  rw [EnumBridge12.verdict_exact]
  cases v <;> rfl

def alphabetRun {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enums : EnumBridge12.Image parser) (a : Alphabet) : Option Nat :=
  route im.code.val.alphabet (EnumBridge12.compare parser 1 enums.alphabet.tags
    (EnumBridge12.alphabetName a) im.code.val.alphabet.name)

theorem alphabet_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enums : EnumBridge12.Image parser) (a : Alphabet) :
    alphabetRun im enums a = some (if a = .ascii then 2 else 10) := by
  unfold alphabetRun
  rw [im.code.property]
  change route canonical.alphabet (EnumBridge12.compare parser 1 enums.alphabet.tags
    (EnumBridge12.alphabetName a) (EnumBridge12.alphabetName .ascii)) = _
  rw [EnumBridge12.alphabet_exact]
  cases a <;> rfl

end RegexRel.SourceMatch.Trust.EnumCallers13
