module

public import RegexRel.SourceMatch.Trust.ParserBranch12
public import RegexRel.SourceMatch.Trust.Atom

/-! Replace the handwritten decimal test at the old admitted escape table's
fallback with the comparison decoder. The other table arms use the existing
Atom.Escape program. This does not derive all of parse_escape from an
independent native execution semantics. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserBridge12

open RegexSourceLanguage (Diagnostic Escape)
open Atom.Escape (Program)
open ParserBranch12 (Image)

def plain (code : ParserBranch12.Code) (rules : Program) (inside : Bool) (ch : Char) :
    Except Diagnostic Escape :=
  if rules.plain.target ch = 36 then
    if code.digitDestination ch.toNat = 37 then .error .backreference else .error .unknownEscape
  else Atom.Escape.plain rules inside ch

theorem plain_exact (im : Image rows) (inside : Bool) (ch : Char) :
    plain im.code Atom.Escape.canonical inside ch =
      Atom.Escape.plain Atom.Escape.canonical inside ch := by
  by_cases selected : Atom.Escape.canonical.plain.target ch = 36
  · unfold plain
    rw [ite_eq_left selected, ParserBranch12.digit_exact, Atom.Escape.plain, selected]
    have lower : decide ('1' ≤ ch) = decide ('1'.toNat ≤ ch.toNat) := rfl
    have upper : decide (ch ≤ '9') = decide (ch.toNat ≤ '9'.toNat) := rfl
    rw [lower, upper]
    by_cases lo : 49 ≤ ch.toNat <;> by_cases hi : ch.toNat ≤ 57 <;>
      simp [Atom.Escape.test, Atom.Escape.canonical, Parser.branchTarget, lo, hi]
  · simp [plain, selected]

def dispatch (code : ParserBranch12.Code) (rules : Program) (inside : Bool) (ch : Char) :
    Except Diagnostic Escape :=
  match Atom.Escape.select rules ch with
  | some (call,negate) =>
    if Parser.branchTarget rules.setTest "1" = some 32 then
      .ok (.charSet (if negate then .complement call.logical else call.logical))
    else .error .unknownEscape
  | none => if Parser.branchTarget rules.setTest "0" = some 34 then
      plain code rules inside ch else .error .unknownEscape

theorem dispatch_exact (im : Image rows) (rules : Program) (admitted : rules = Atom.Escape.canonical)
    (inside : Bool) (ch : Char) :
    dispatch im.code rules inside ch = RegexSourceLanguage.escape inside ch := by
  subst rules
  rw [← Atom.Escape.dispatch_exact]
  cases selected : Atom.Escape.select Atom.Escape.canonical ch with
  | none => simp [dispatch, Atom.Escape.dispatch, selected, plain_exact]
  | some pair =>
    rcases pair with ⟨call, negate⟩
    simp [dispatch, Atom.Escape.dispatch, selected]

end RegexRel.SourceMatch.Trust.ParserBridge12
