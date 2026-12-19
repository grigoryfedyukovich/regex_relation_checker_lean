module

public import RegexRel.MatchRelB2MirGrammarRefine
public import RegexRel.MatchRelB2MirLiteralRefine

@[expose] public section
namespace RegexRel.MatchRelB2MirAtom

open ParserSites
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)
open RustParserStream (sourceSpan)

structure AtomPlan where
  dotToken : Char
  specialGroupPrefix : Char

def standard : AtomPlan := ⟨'.', '?'⟩

def AtomPlan.group (a : AtomPlan) (input : String) (inner : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  if nextChar input (i + 1) = some a.specialGroupPrefix then
    .error (decline .groupPrefix (sourceSpan input i (i + 2))
      "lookaround, inline flags, and non-capturing group prefixes are not supported" .group)
  else inner (i + 1) >>= groupEnd input i

/-- The dot body receives both policy fields through the original Config
    reference. Bracket and escape leaves remain independently supplied by
    the existing executable leaf adapter. -/
def AtomPlan.run (a : AtomPlan) (policy : Policy) (input : String) (inner : Nat → Result Parsed)
    (i : Nat) : Result Parsed :=
  match nextChar input i with
  | none => .error (abortAt input i)
  | some '(' => a.group input inner i
  | some c =>
    let span := sourceSpan input i (i + 1)
    if c = a.dotToken then .ok ⟨RustParserRecursive.dotNode policy span, i + 1⟩
    else if c = '.' then
      if MatchRelB2MirLiteralCaptured.captured.rejects policy c then
        .error (decline .nonAlphabetLiteral span (MatchCLI.outside c) .unicode)
      else .ok ⟨.literal (RustDebugChar.ofChar c) span, i + 1⟩
    else leafAt policy input i c

theorem standard_group (input : String) (inner : Nat → Result Parsed) (i : Nat) :
    standard.group input inner i = groupAt input inner i := rfl

theorem dot_policy (policy : Policy) (span : RustAstAdapter.Span) :
    RustParserRecursive.dotNode policy span =
      .charSet ⟨RustCharsetAlphabet.dotIntervals policy.alphabet policy.dotMatchesNewline,
        (RustCharsetAlphabet.dot_contract policy.alphabet policy.dotMatchesNewline).2.1.wellFormed,
        (RustCharsetAlphabet.dot_contract policy.alphabet policy.dotMatchesNewline).2.1.separated⟩ span := rfl


end RegexRel.MatchRelB2MirAtom
