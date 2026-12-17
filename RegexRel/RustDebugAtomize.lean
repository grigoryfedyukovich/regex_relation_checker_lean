module

public import RegexRel.RustDebugAtoms

@[expose] public section

/-!
# Typed lexical atoms for canonical source keys

This executable renderer follows the Stage 28 structural grammar but retains
valid scalar characters as typed lexical atoms. Every nested source span is
rendered as zero, exactly as in the canonical token key. The map-to-token
theorem checks the entire grammar, including options, interval vectors and
full nested Expr wrappers. No expression or vector is hidden in one atom.

This layer does not choose whitespace, a Unicode escape policy or string
ordering. Those choices can be composed with the proved atom-to-token map.
-/

namespace RegexRel.RustDebugAtomize

open RustAstAdapter
open RustDebugAtoms (toToken)

abbrev LexAtom := RustDebugAtoms.Atom

def optionAtoms : Option Nat → List LexAtom
  | none => [.word .None]
  | some n => [.word .Some, .punct .lParen, .number n, .punct .rParen]

@[simp] theorem optionAtoms_toTokens (value : Option Nat) :
    (optionAtoms value).map toToken = RustDebugTokens.encodeOption value := by
  cases value <;> rfl

def intervalAtoms (interval : Interval) : List LexAtom :=
  [.word .Interval, .punct .lBrace, .word .start, .punct .colon,
    .number interval.lo, .punct .comma, .word .endField, .punct .colon,
    .number interval.hi, .punct .rBrace]

@[simp] theorem intervalAtoms_toTokens (interval : Interval) :
    (intervalAtoms interval).map toToken = RustDebugTokens.encodeInterval interval := rfl

def intervalsTailAtoms : List Interval → List LexAtom
  | [] => [.punct .rBracket]
  | interval :: rest =>
      .punct .comma :: intervalAtoms interval ++ intervalsTailAtoms rest

@[simp] theorem intervalsTailAtoms_toTokens (intervals : List Interval) :
    (intervalsTailAtoms intervals).map toToken =
      RustDebugTokens.encodeIntervalsTail intervals := by
  induction intervals with
  | nil => rfl
  | cons interval intervals ih =>
      simp [intervalsTailAtoms, RustDebugTokens.encodeIntervalsTail, ih, toToken]

def intervalsAtoms : List Interval → List LexAtom
  | [] => [.punct .lBracket, .punct .rBracket]
  | interval :: rest =>
      .punct .lBracket :: intervalAtoms interval ++ intervalsTailAtoms rest

@[simp] theorem intervalsAtoms_toTokens (intervals : List Interval) :
    (intervalsAtoms intervals).map toToken = RustDebugTokens.encodeIntervals intervals := by
  cases intervals <;> simp [intervalsAtoms, RustDebugTokens.encodeIntervals, toToken]

def setAtoms (intervals : List Interval) : List LexAtom :=
  [.word .CharSet, .punct .lBrace, .word .intervals, .punct .colon] ++
    intervalsAtoms intervals ++ [.punct .rBrace]

@[simp] theorem setAtoms_toTokens (intervals : List Interval) :
    (setAtoms intervals).map toToken = RustDebugTokens.encodeSet intervals := by
  simp [setAtoms, RustDebugTokens.encodeSet, toToken]

def zeroSpanAtoms : List LexAtom :=
  [.word .Span, .punct .lBrace, .word .start, .punct .colon, .number 0,
    .punct .comma, .word .endField, .punct .colon, .number 0, .punct .rBrace]

@[simp] theorem zeroSpanAtoms_toTokens :
    zeroSpanAtoms.map toToken = RustDebugTokens.zeroSpanTokens := rfl

def exprPrefixAtoms : List LexAtom :=
  [.word .Expr, .punct .lBrace, .word .kind, .punct .colon]

@[simp] theorem exprPrefixAtoms_toTokens :
    exprPrefixAtoms.map toToken = RustDebugTokens.exprPrefix := rfl

def exprTailAtoms : List LexAtom :=
  [.punct .comma, .word .span, .punct .colon] ++
    zeroSpanAtoms ++ [.punct .rBrace]

@[simp] theorem exprTailAtoms_toTokens :
    exprTailAtoms.map toToken = RustDebugTokens.exprTail := by
  simp [exprTailAtoms, RustDebugTokens.exprTail, toToken]

mutual
  /-- A bare source kind at the root; nested children carry their Expr wrappers. -/
  def atoms : Expr → List LexAtom
    | .empty _ => [.word .Empty]
    | .literal value _ => [.word .Literal, .punct .lParen, .character value, .punct .rParen]
    | .charSet set _ =>
        [.word .CharSet, .punct .lParen] ++ setAtoms set.val ++ [.punct .rParen]
    | .concat parts _ =>
        [.word .Concat, .punct .lParen, .punct .lBracket] ++ atomsMembers parts ++ [.punct .rParen]
    | .alt branches _ =>
        [.word .Alt, .punct .lParen, .punct .lBracket] ++ atomsMembers branches ++ [.punct .rParen]
    | .repeat body lo hi _ =>
        [.word .Repeat, .punct .lBrace, .word .expr, .punct .colon] ++
        exprPrefixAtoms ++ atoms body ++ exprTailAtoms ++
        [.punct .comma, .word .min, .punct .colon, .number lo,
          .punct .comma, .word .max, .punct .colon] ++
        optionAtoms hi ++ [.punct .rBrace]
    | .anchorStart _ => [.word .AnchorStart]
    | .anchorEnd _ => [.word .AnchorEnd]
  termination_by r => sizeOf r
  decreasing_by all_goals simp_wf; all_goals omega

  /-- A child vector, with full zero-span children and its closing bracket. -/
  def atomsMembers : List Expr → List LexAtom
    | [] => [.punct .rBracket]
    | r :: rs => exprPrefixAtoms ++ atoms r ++ exprTailAtoms ++
        match rs with
        | [] => [.punct .rBracket]
        | next :: rest => .punct .comma :: atomsMembers (next :: rest)
  termination_by rs => sizeOf rs
  decreasing_by all_goals simp_wf; all_goals omega
end

def exprAtoms (r : Expr) : List LexAtom :=
  exprPrefixAtoms ++ atoms r ++ exprTailAtoms

theorem atomsMembers_cons (r : Expr) (rs : List Expr) :
    atomsMembers (r :: rs) = exprAtoms r ++
      (match rs with | [] => [.punct .rBracket] | _ :: _ => .punct .comma :: atomsMembers rs) := by
  cases rs <;> simp only [atomsMembers, exprAtoms, List.append_assoc]

/-- The typed atom grammar erases exactly to the already proved structural grammar. -/
@[simp] theorem atoms_toTokens (r : Expr) :
    (atoms r).map toToken = RustDebugKey.render r := by
  change (atoms r).map toToken = RustDebugKey.encode (RustDebugKey.ofExpr r)
  induction r using Expr.rec
      (motive_2 := fun rs => (atomsMembers rs).map toToken =
        RustDebugKey.encodeMembers (rs.map RustDebugKey.ofExpr)) with
  | empty span | literal value span | charSet set span | anchorStart span | anchorEnd span =>
      simp [atoms, RustDebugKey.ofExpr, RustDebugKey.encode, toToken]
  | concat parts span ih | alt parts span ih =>
      simp [atoms, RustDebugKey.ofExpr, RustDebugKey.encode, toToken, ih]
  | «repeat» body lo hi span ih =>
      simp [atoms, RustDebugKey.ofExpr, RustDebugKey.encode, toToken, ih]
  | nil => simp [atomsMembers, RustDebugKey.encodeMembers, toToken]
  | cons head tail ihHead ihTail =>
      rw [atomsMembers_cons, List.map_cons, RustDebugKey.encodeMembers_cons]
      cases tail <;>
        simp only [exprAtoms, RustDebugKey.encodeExpr, List.map_append,
          List.map_cons, List.map_nil, exprPrefixAtoms_toTokens,
          exprTailAtoms_toTokens, toToken, ihHead, ihTail]

@[simp] theorem exprAtoms_toTokens (r : Expr) :
    (exprAtoms r).map toToken = RustDebugKey.encodeExpr (RustDebugKey.ofExpr r) := by
  simp [exprAtoms, RustDebugKey.encodeExpr, RustDebugKey.render]

theorem atoms_map_injective : Function.Injective (List.map toToken) :=
  List.map_injective_iff.mpr RustDebugAtoms.toToken_injective

@[simp] theorem atoms_key (r : Expr) :
    atoms (RustSourceKey.key r) = atoms r := by
  apply atoms_map_injective
  simp

theorem atoms_eq_iff_key_eq (left right : Expr) :
    atoms left = atoms right ↔ RustSourceKey.key left = RustSourceKey.key right := by
  constructor
  · intro h
    apply (RustDebugRestore.render_eq_iff_key_eq left right).mp
    simpa only [atoms_toTokens] using congrArg (List.map toToken) h
  · intro h
    simpa only [atoms_key] using congrArg atoms h

/-- Decoding the atom projection recovers the canonical typed source key. -/
@[simp] theorem decode_atoms (r : Expr) :
    RustDebugRestore.decode ((atoms r).map toToken) = some (RustSourceKey.key r) := by
  simp

theorem atoms_eq_erase {left right : Expr} (h : atoms left = atoms right) :
    left.erase = right.erase :=
  RustSourceKey.key_eq_erase ((atoms_eq_iff_key_eq left right).mp h)

theorem atoms_eq_denote {left right : Expr} (h : atoms left = atoms right) :
    left.denote = right.denote :=
  RustSourceKey.key_eq_denote ((atoms_eq_iff_key_eq left right).mp h)

end RegexRel.RustDebugAtomize
