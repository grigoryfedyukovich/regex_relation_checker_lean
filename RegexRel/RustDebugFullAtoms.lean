module

public import RegexRel.RustDebugAtomize

@[expose] public section

/-!
# Ordinary Debug atoms with every original span

The normalizer compares full `Expr` values, unlike the separate structural-key
helper. This grammar retains the current span in the outer wrapper and each
descendant span in its own wrapper. Primitive atoms and the option, interval,
and character-class grammars are shared with the proved canonical codec.
-/

namespace RegexRel.RustDebugFullAtoms

open RustAstAdapter

abbrev LexAtom := RustDebugAtoms.Atom

def spanAtoms (span : Span) : List LexAtom :=
  [.word .Span, .punct .lBrace, .word .start, .punct .colon,
    .number span.start, .punct .comma, .word .endField, .punct .colon,
    .number span.stop, .punct .rBrace]

def exprPrefixAtoms : List LexAtom := RustDebugAtomize.exprPrefixAtoms

def exprTailAtoms (span : Span) : List LexAtom :=
  [.punct .comma, .word .span, .punct .colon] ++
    spanAtoms span ++ [.punct .rBrace]

mutual
  /-- Bare `ExprKind` output: the current node's span is outside this value. -/
  def atoms : Expr → List LexAtom
    | .empty _ => [.word .Empty]
    | .literal value _ =>
        [.word .Literal, .punct .lParen, .character value, .punct .rParen]
    | .charSet set _ =>
        [.word .CharSet, .punct .lParen] ++
          RustDebugAtomize.setAtoms set.val ++ [.punct .rParen]
    | .concat parts _ =>
        [.word .Concat, .punct .lParen, .punct .lBracket] ++
          atomsMembers parts ++ [.punct .rParen]
    | .alt branches _ =>
        [.word .Alt, .punct .lParen, .punct .lBracket] ++
          atomsMembers branches ++ [.punct .rParen]
    | .repeat body lo hi _ =>
        [.word .Repeat, .punct .lBrace, .word .expr, .punct .colon] ++
        exprPrefixAtoms ++ atoms body ++ exprTailAtoms body.span ++
        [.punct .comma, .word .min, .punct .colon, .number lo,
          .punct .comma, .word .max, .punct .colon] ++
        RustDebugAtomize.optionAtoms hi ++ [.punct .rBrace]
    | .anchorStart _ => [.word .AnchorStart]
    | .anchorEnd _ => [.word .AnchorEnd]
  termination_by r => sizeOf r
  decreasing_by all_goals simp_wf; all_goals omega

  /-- Child-vector payload with full span-bearing children and final bracket. -/
  def atomsMembers : List Expr → List LexAtom
    | [] => [.punct .rBracket]
    | r :: rs => exprPrefixAtoms ++ atoms r ++ exprTailAtoms r.span ++
        match rs with
        | [] => [.punct .rBracket]
        | next :: rest => .punct .comma :: atomsMembers (next :: rest)
  termination_by rs => sizeOf rs
  decreasing_by all_goals simp_wf; all_goals omega
end

def exprAtoms (r : Expr) : List LexAtom :=
  exprPrefixAtoms ++ atoms r ++ exprTailAtoms r.span

theorem atomsMembers_cons (r : Expr) (rs : List Expr) :
    atomsMembers (r :: rs) = exprAtoms r ++
      (match rs with | [] => [.punct .rBracket] | _ :: _ => .punct .comma :: atomsMembers rs) := by
  cases rs <;> simp only [atomsMembers, exprAtoms, List.append_assoc]

theorem atoms_withSpan (r : Expr) (span : Span) :
    atoms (r.withSpan span) = atoms r := by
  cases r <;> simp only [Expr.withSpan, atoms]

@[simp] theorem spanAtoms_zero : spanAtoms zeroSpan = RustDebugAtomize.zeroSpanAtoms := rfl

@[simp] theorem exprTailAtoms_zero :
    exprTailAtoms zeroSpan = RustDebugAtomize.exprTailAtoms := rfl

theorem atoms_key (r : Expr) :
    atoms (RustSourceKey.key r) = RustDebugAtomize.atoms r := by
  unfold RustSourceKey.key
  induction r using Expr.rec
      (motive_2 := fun rs => atomsMembers (rs.map RustSourceKey.zeroSpans) =
        RustDebugAtomize.atomsMembers rs) with
  | empty span | literal value span | charSet set span | anchorStart span | anchorEnd span =>
      simp only [RustSourceKey.zeroSpans, atoms, RustDebugAtomize.atoms]
  | concat parts span ih | alt parts span ih =>
      simp only [RustSourceKey.zeroSpans, atoms, RustDebugAtomize.atoms, ih]
  | «repeat» body lo hi span ih =>
      simp only [RustSourceKey.zeroSpans, atoms, RustDebugAtomize.atoms, ih,
        RustSourceKey.span_zeroSpans, exprTailAtoms_zero, exprPrefixAtoms]
  | nil => simp only [List.map_nil, atomsMembers, RustDebugAtomize.atomsMembers]
  | cons head tail ihHead ihTail =>
      rw [List.map_cons, atomsMembers_cons, RustDebugAtomize.atomsMembers_cons]
      cases tail with
      | nil =>
          simp only [exprAtoms, RustDebugAtomize.exprAtoms, exprPrefixAtoms, ihHead,
            RustSourceKey.span_zeroSpans, exprTailAtoms_zero, List.map_nil]
      | cons next rest =>
          simp only [List.map_cons] at ihTail
          simp only [exprAtoms, RustDebugAtomize.exprAtoms, exprPrefixAtoms, ihHead,
            RustSourceKey.span_zeroSpans, exprTailAtoms_zero, List.map_cons, ihTail]

end RegexRel.RustDebugFullAtoms
