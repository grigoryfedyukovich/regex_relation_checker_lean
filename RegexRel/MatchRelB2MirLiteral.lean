module

public import RegexRel.MatchRelB2MirParse
public import RegexRel.MatchRelA2Lookup

@[expose] public section
namespace RegexRel.MatchRelB2MirLiteral

open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr Span)
open MatchRelB2MirParse (Error)

structure LiteralPlan where
  limitedAlphabet : Alphabet
  cutoff : Nat
  beforeChar : String
  afterChar : String
  hint : String

def standard : LiteralPlan := ⟨.ascii, 127, "non-ASCII literal ", " is outside the configured ASCII alphabet",
  "use --alphabet unicode to analyze this literal"⟩

def LiteralPlan.rejects (p : LiteralPlan) (policy : Policy) (c : Char) : Bool :=
  decide (policy.alphabet = p.limitedAlphabet) && decide (p.cutoff < c.toNat)

def LiteralPlan.run (p : LiteralPlan) (policy : Policy) (c : Char) (span : Span) : Except Error Expr :=
  if p.rejects policy c then
    .error ⟨.unsupported, p.beforeChar ++ MatchCLI.showChar c ++ p.afterChar, span, some p.hint⟩
  else .ok (.literal (RustDebugChar.ofChar c) span)

theorem scalar_cast_in_literal (c : Char) : c.toNat.toUInt32.toNat = c.toNat :=
  MatchRelA2Lookup.scalar_cast_exact (RustDebugChar.ofChar c)

theorem standard_accepts (p : Policy) (c : Char) :
    (!standard.rejects p c) = RegexSourceLanguage.acceptsChar p c := by
  cases showAlphabet : p.alphabet <;>
    simp [LiteralPlan.rejects, standard, RegexSourceLanguage.acceptsChar, showAlphabet,
      Alphabet.admits, RustDebugChar.ofChar]
  rw [← decide_not]
  exact decide_eq_decide.mpr (by omega)


end RegexRel.MatchRelB2MirLiteral
