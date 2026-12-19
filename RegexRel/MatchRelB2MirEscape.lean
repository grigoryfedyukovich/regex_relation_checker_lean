module

public import RegexRel.MatchRelB2MirCountRefine

@[expose] public section
namespace RegexRel.MatchRelB2MirEscape

open RegexSourceLanguage (Policy Diagnostic Escape)
open RustParserLeaves (Failure ReadLeaf)
open RustParserStream (Entry peek currentOffset sourceSpan)

structure EscapePlan where
  newlineSelector : Char
  backspaceSelector : Char

def standard : EscapePlan := ⟨'n', 'b'⟩

def EscapePlan.dispatch (q : EscapePlan) (insideClass : Bool) (c : Char) : Except Diagnostic Escape :=
  if c = q.newlineSelector then .ok (.literal '\n')
  else if c = q.backspaceSelector then
    if insideClass then .ok (.literal (Char.ofNat 8)) else .error .assertion
  else if c = 'n' ∨ c = 'b' then .error .unknownEscape
  else RegexSourceLanguage.escape insideClass c

/-- The native cursor already passed the slash when entering the escape call. -/
def EscapePlan.read (q : EscapePlan) (p : Policy) (insideClass : Bool) (input : String) (cursor : Nat) :
    Except Failure ReadLeaf :=
  match peek input cursor with
  | none => .error ⟨.trailingBackslash, sourceSpan input (cursor - 1) cursor⟩
  | some entry =>
    let span := sourceSpan input (cursor - 1) (cursor + 1)
    match q.dispatch insideClass entry.character with
    | .error reason => .error ⟨reason, span⟩
    | .ok (.literal c) => RustParserLeaves.literal p c span (cursor + 1)
    | .ok (.charSet set) => .ok ⟨.charSet set, span, cursor + 1⟩

theorem standard_dispatch (insideClass : Bool) (c : Char) :
    standard.dispatch insideClass c = RegexSourceLanguage.escape insideClass c := by
  by_cases newline : c = 'n'
  · subst c; rfl
  by_cases backspace : c = 'b'
  · subst c; rfl
  simp [EscapePlan.dispatch, standard, newline, backspace]

/-- The captured get/map/default returns the usual source byte coordinate
    whenever the preceding slash really was consumed by the caller. -/
theorem slash_offset (input : String) (cursor : Nat) (e : Entry)
    (prior : peek input (cursor - 1) = some e) :
    ((peek input (cursor - 1)).map Entry.offset).getD 0 = currentOffset input (cursor - 1) := by
  simp [currentOffset, prior]


end RegexRel.MatchRelB2MirEscape
