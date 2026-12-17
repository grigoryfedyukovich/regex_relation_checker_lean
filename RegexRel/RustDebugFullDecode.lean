module

public import RegexRel.RustDebugFullAtoms
public import RegexRel.RustDebugText

@[expose] public section

/-!
# Checked recovery of full span-bearing Debug expressions

This parser checks the ordinary Debug grammar, character validity, and the
adapter's interval invariant. A bare kind recovers every descendant span and
uses zero only for the absent current span. A full Expr wrapper supplies that
last span, so full-expression decoding recovers the original tree exactly.
-/

namespace RegexRel.RustDebugFullDecode

open RustAstAdapter RustDebugTokens

@[simp] theorem withSpan_withSpan (r : Expr) (first second : Span) :
    (r.withSpan first).withSpan second = r.withSpan second := by
  cases r <;> rfl

@[simp] theorem withSpan_span (r : Expr) : r.withSpan r.span = r := by
  cases r <;> rfl

@[simp] theorem span_withSpan (r : Expr) (span : Span) :
    (r.withSpan span).span = span := by
  cases r <;> rfl

def spanTokens (span : Span) : List Token :=
  [.word .Span, .punct .lBrace, .word .start, .punct .colon,
    .number span.start, .punct .comma, .word .endField, .punct .colon,
    .number span.stop, .punct .rBrace]

def exprTail (span : Span) : List Token :=
  [.punct .comma, .word .span, .punct .colon] ++
    spanTokens span ++ [.punct .rBrace]

def readSpan : List Token → Option (Span × List Token)
  | .word .Span :: .punct .lBrace :: .word .start :: .punct .colon ::
      .number start :: .punct .comma :: .word .endField :: .punct .colon ::
      .number stop :: .punct .rBrace :: suffix => some (⟨start, stop⟩, suffix)
  | _ => none

@[simp] theorem readSpan_spanTokens (span : Span) (suffix : List Token) :
    readSpan (spanTokens span ++ suffix) = some (span, suffix) := by
  cases span
  rfl

def readExprTail (input : List Token) : Option (Span × List Token) := do
  let input ← readPrefix [.punct .comma, .word .span, .punct .colon] input
  let (span, input) ← readSpan input
  let input ← readPrefix [.punct .rBrace] input
  pure (span, input)

@[simp] theorem readExprTail_exprTail (span : Span) (suffix : List Token) :
    readExprTail (exprTail span ++ suffix) = some (span, suffix) := by
  simp [readExprTail, exprTail, List.append_assoc, readPrefix]

mutual
  def encode : Expr → List Token
    | .empty _ => [.word .Empty]
    | .literal value _ =>
        [.word .Literal, .punct .lParen, .character value.val, .punct .rParen]
    | .charSet set _ =>
        [.word .CharSet, .punct .lParen] ++ encodeSet set.val ++ [.punct .rParen]
    | .concat parts _ =>
        [.word .Concat, .punct .lParen, .punct .lBracket] ++
          encodeMembers parts ++ [.punct .rParen]
    | .alt branches _ =>
        [.word .Alt, .punct .lParen, .punct .lBracket] ++
          encodeMembers branches ++ [.punct .rParen]
    | .repeat body lo hi _ =>
        [.word .Repeat, .punct .lBrace, .word .expr, .punct .colon] ++
        exprPrefix ++ encode body ++ exprTail body.span ++
        [.punct .comma, .word .min, .punct .colon, .number lo,
          .punct .comma, .word .max, .punct .colon] ++
        encodeOption hi ++ [.punct .rBrace]
    | .anchorStart _ => [.word .AnchorStart]
    | .anchorEnd _ => [.word .AnchorEnd]
  termination_by r => sizeOf r
  decreasing_by all_goals simp_wf; all_goals omega

  def encodeMembers : List Expr → List Token
    | [] => [.punct .rBracket]
    | r :: rs => exprPrefix ++ encode r ++ exprTail r.span ++
        match rs with
        | [] => [.punct .rBracket]
        | next :: rest => .punct .comma :: encodeMembers (next :: rest)
  termination_by rs => sizeOf rs
  decreasing_by all_goals simp_wf; all_goals omega
end

def encodeExpr (r : Expr) : List Token := exprPrefix ++ encode r ++ exprTail r.span

theorem encodeMembers_cons (r : Expr) (rs : List Expr) :
    encodeMembers (r :: rs) = encodeExpr r ++
      (match rs with | [] => [.punct .rBracket] | _ :: _ => .punct .comma :: encodeMembers rs) := by
  cases rs <;> simp only [encodeMembers, encodeExpr, List.append_assoc]

theorem encode_withSpan (r : Expr) (span : Span) :
    encode (r.withSpan span) = encode r := by
  cases r <;> simp only [Expr.withSpan, encode]

@[simp] theorem spanAtoms_toTokens (span : Span) :
    (RustDebugFullAtoms.spanAtoms span).map RustDebugAtoms.toToken = spanTokens span := rfl

@[simp] theorem exprPrefixAtoms_toTokens :
    RustDebugFullAtoms.exprPrefixAtoms.map RustDebugAtoms.toToken = exprPrefix := rfl

@[simp] theorem exprTailAtoms_toTokens (span : Span) :
    (RustDebugFullAtoms.exprTailAtoms span).map RustDebugAtoms.toToken = exprTail span := by
  simp [RustDebugFullAtoms.exprTailAtoms, exprTail, RustDebugAtoms.toToken]

@[simp] theorem atoms_toTokens (r : Expr) :
    (RustDebugFullAtoms.atoms r).map RustDebugAtoms.toToken = encode r := by
  induction r using Expr.rec
      (motive_2 := fun rs => (RustDebugFullAtoms.atomsMembers rs).map RustDebugAtoms.toToken =
        encodeMembers rs) with
  | empty span | literal value span | charSet set span | anchorStart span | anchorEnd span =>
      simp [RustDebugFullAtoms.atoms, encode, RustDebugAtoms.toToken]
  | concat parts span ih | alt parts span ih =>
      simp [RustDebugFullAtoms.atoms, encode, RustDebugAtoms.toToken, ih]
  | «repeat» body lo hi span ih =>
      simp [RustDebugFullAtoms.atoms, encode, RustDebugAtoms.toToken, ih]
  | nil => simp [RustDebugFullAtoms.atomsMembers, encodeMembers, RustDebugAtoms.toToken]
  | cons head tail ihHead ihTail =>
      rw [RustDebugFullAtoms.atomsMembers_cons, encodeMembers_cons]
      cases tail <;>
        simp only [RustDebugFullAtoms.exprAtoms, encodeExpr, List.map_append,
          List.map_cons, List.map_nil, exprPrefixAtoms_toTokens,
          exprTailAtoms_toTokens, RustDebugAtoms.toToken, ihHead, ihTail]

@[simp] theorem exprAtoms_toTokens (r : Expr) :
    (RustDebugFullAtoms.exprAtoms r).map RustDebugAtoms.toToken = encodeExpr r := by
  simp [RustDebugFullAtoms.exprAtoms, encodeExpr]

/-- A kind parser is supplied independently; the full wrapper contributes
the original current span after all child spans have already been recovered. -/
def parseExprWith (parse : List Token → Option (Expr × List Token))
    (input : List Token) : Option (Expr × List Token) := do
  let input ← readPrefix exprPrefix input
  let (r, input) ← parse input
  let (span, input) ← readExprTail input
  pure (r.withSpan span, input)

theorem parseExprWith_encodeExpr (parse : List Token → Option (Expr × List Token))
    (r : Expr)
    (h : ∀ suffix, parse (encode r ++ suffix) = some (r.withSpan zeroSpan, suffix))
    (suffix : List Token) :
    parseExprWith parse (encodeExpr r ++ suffix) = some (r, suffix) := by
  simp [parseExprWith, encodeExpr, List.append_assoc, readPrefix_append, h]

mutual
  /-- Fuel bounds recursive kind/vector descent. Scalar and set validity are
  checked before construction of the typed adapter value. -/
  def parseKind : Nat → List Token → Option (Expr × List Token)
    | 0, _ => none
    | _ + 1, .word .Empty :: suffix => some (.empty zeroSpan, suffix)
    | _ + 1, .word .Literal :: .punct .lParen :: .character value :: .punct .rParen :: suffix => do
        let value ← RustDebugRestore.scalar? value
        pure (.literal value zeroSpan, suffix)
    | _ + 1, .word .CharSet :: .punct .lParen :: input => do
        let (intervals, input) ← decodeSet input
        let set ← RustDebugRestore.set? intervals
        let input ← readPrefix [.punct .rParen] input
        pure (.charSet set zeroSpan, input)
    | fuel + 1, .word .Concat :: .punct .lParen :: .punct .lBracket :: input => do
        let (parts, input) ← parseMembers fuel input
        let input ← readPrefix [.punct .rParen] input
        pure (.concat parts zeroSpan, input)
    | fuel + 1, .word .Alt :: .punct .lParen :: .punct .lBracket :: input => do
        let (parts, input) ← parseMembers fuel input
        let input ← readPrefix [.punct .rParen] input
        pure (.alt parts zeroSpan, input)
    | fuel + 1, .word .Repeat :: .punct .lBrace :: .word .expr :: .punct .colon :: input => do
        let (body, input) ← parseExprWith (parseKind fuel) input
        let input ← readPrefix [.punct .comma, .word .min, .punct .colon] input
        let (lo, input) ← RustDebugKey.readNumber input
        let input ← readPrefix [.punct .comma, .word .max, .punct .colon] input
        let (hi, input) ← decodeOption input
        let input ← readPrefix [.punct .rBrace] input
        pure (.repeat body lo hi zeroSpan, input)
    | _ + 1, .word .AnchorStart :: suffix => some (.anchorStart zeroSpan, suffix)
    | _ + 1, .word .AnchorEnd :: suffix => some (.anchorEnd zeroSpan, suffix)
    | _ + 1, _ => none
  termination_by fuel _ => fuel

  /-- Ordinary vectors have no trailing comma. Each child parser reads a full
  Expr wrapper, including the actual child span. -/
  def parseMembers : Nat → List Token → Option (List Expr × List Token)
    | 0, _ => none
    | _ + 1, .punct .rBracket :: suffix => some ([], suffix)
    | fuel + 1, input => do
        let (head, input) ← parseExprWith (parseKind fuel) input
        match input with
        | .punct .rBracket :: suffix => pure ([head], suffix)
        | .punct .comma :: input => do
            let (tail, suffix) ← parseMembers fuel input
            match tail with
            | [] => none
            | _ :: _ => pure (head :: tail, suffix)
        | _ => none
  termination_by fuel _ => fuel
end

theorem encode_repeat (body : Expr) (lo : Nat) (hi : Option Nat) (span : Span) :
    encode (.repeat body lo hi span) =
      [.word .Repeat, .punct .lBrace, .word .expr, .punct .colon] ++
      encodeExpr body ++
      [.punct .comma, .word .min, .punct .colon, .number lo,
        .punct .comma, .word .max, .punct .colon] ++
      encodeOption hi ++ [.punct .rBrace] := by
  simp only [encode, encodeExpr, List.append_assoc]

theorem parseMembers_framed (fuel : Nat) (r : Expr) (suffix : List Token) :
    parseMembers (fuel + 1) (encodeExpr r ++ suffix) = (do
      let (head, input) ← parseExprWith (parseKind fuel) (encodeExpr r ++ suffix)
      match input with
      | .punct .rBracket :: suffix => pure ([head], suffix)
      | .punct .comma :: input => do
          let (tail, suffix) ← parseMembers fuel input
          match tail with
          | [] => none
          | _ :: _ => pure (head :: tail, suffix)
      | _ => none) := by
  simp only [encodeExpr, exprPrefix, List.append_assoc, List.cons_append,
    List.nil_append, parseMembers]

/-- Every valid kind is recovered with all descendant spans, leaving any
suffix intact. Only the absent current span is replaced by zero. -/
theorem parseKind_encode (r : Expr) :
    ∀ fuel, (encode r).length ≤ fuel → ∀ suffix,
      parseKind fuel (encode r ++ suffix) = some (r.withSpan zeroSpan, suffix) := by
  induction r using Expr.rec
      (motive_2 := fun rs => ∀ fuel, (encodeMembers rs).length ≤ fuel → ∀ suffix,
        parseMembers fuel (encodeMembers rs ++ suffix) = some (rs, suffix)) with
  | empty span | anchorStart span | anchorEnd span =>
      intro fuel h suffix
      cases fuel with
      | zero => simp [encode] at h
      | succ fuel => simp [encode, parseKind, Expr.withSpan]
  | literal value span =>
      intro fuel h suffix
      cases fuel with
      | zero => simp [encode] at h
      | succ fuel => simp [encode, parseKind, Expr.withSpan]
  | charSet set span =>
      intro fuel h suffix
      cases fuel with
      | zero =>
          simp only [encode, List.length_append, List.length_cons, List.length_nil] at h
          omega
      | succ fuel =>
          simp [encode, parseKind, List.append_assoc, decodeSet_encodeSet, readPrefix,
            Expr.withSpan]
  | concat parts span ih | alt parts span ih =>
      intro fuel h suffix
      cases fuel with
      | zero =>
          simp only [encode, List.length_append, List.length_cons, List.length_nil] at h
          omega
      | succ fuel =>
          have hparts : (encodeMembers parts).length ≤ fuel := by
            simp only [encode, List.length_append, List.length_cons, List.length_nil] at h
            omega
          simp [encode, parseKind, List.append_assoc, ih fuel hparts, readPrefix, Expr.withSpan]
  | «repeat» body lo hi span ih =>
      intro fuel h suffix
      cases fuel with
      | zero =>
          simp only [encode, List.length_append, List.length_cons, List.length_nil] at h
          omega
      | succ fuel =>
          have hbody : (encode body).length ≤ fuel := by
            simp only [encode, List.length_append, List.length_cons, List.length_nil] at h
            omega
          have hframe := parseExprWith_encodeExpr (parseKind fuel) body (ih fuel hbody)
          simp only [encode_repeat, List.append_assoc, List.cons_append, List.nil_append]
          simp [parseKind, hframe, readPrefix, RustDebugKey.readNumber,
            decodeOption_encodeOption, Expr.withSpan]
  | nil =>
      rename_i fuel h suffix
      cases fuel with
      | zero => simp [encodeMembers] at h
      | succ fuel => simp [encodeMembers, parseMembers]
  | cons head tail ihHead ihTail =>
      rename_i fuel h suffix
      cases fuel with
      | zero =>
          rw [encodeMembers_cons] at h
          simp only [encodeExpr, exprPrefix, List.length_append,
            List.length_cons, List.length_nil] at h
          omega
      | succ fuel =>
          rw [encodeMembers_cons] at h
          simp only [encodeExpr, exprPrefix, List.length_append,
            List.length_cons, List.length_nil] at h
          have hhead : (encode head).length ≤ fuel := by omega
          have hframe := parseExprWith_encodeExpr (parseKind fuel) head (ihHead fuel hhead)
          cases tail with
          | nil =>
              rw [encodeMembers_cons]
              simp only [List.append_assoc]
              rw [parseMembers_framed, hframe]
              rfl
          | cons next rest =>
              have htail : (encodeMembers (next :: rest)).length ≤ fuel := by
                simp only [List.length_cons] at h
                omega
              rw [encodeMembers_cons]
              simp only [List.append_assoc]
              rw [parseMembers_framed, hframe]
              change (do
                let (tail', suffix') ← parseMembers fuel (encodeMembers (next :: rest) ++ suffix)
                match tail' with
                | [] => none
                | _ :: _ => pure (head :: tail', suffix')) =
                some (head :: next :: rest, suffix)
              rw [ihTail fuel htail]
              rfl

def decodeKind (input : List Token) : Option Expr := do
  let (r, suffix) ← parseKind input.length input
  if suffix.isEmpty then pure r else none

theorem decodeKind_encode_append (r : Expr) (suffix : List Token) :
    decodeKind (encode r ++ suffix) =
      if suffix.isEmpty then some (r.withSpan zeroSpan) else none := by
  unfold decodeKind
  have hbound : (encode r).length ≤ (encode r ++ suffix).length := by
    simp only [List.length_append]
    omega
  rw [parseKind_encode r _ hbound]
  rfl

@[simp] theorem decodeKind_encode (r : Expr) :
    decodeKind (encode r) = some (r.withSpan zeroSpan) := by
  simpa using decodeKind_encode_append r []

theorem decodeKind_encode_nonempty_suffix (r : Expr) (suffix : List Token)
    (h : suffix ≠ []) : decodeKind (encode r ++ suffix) = none := by
  rw [decodeKind_encode_append]
  cases suffix with
  | nil => exact False.elim (h rfl)
  | cons _ _ => rfl

def decodeExpr (input : List Token) : Option Expr := do
  let (r, suffix) ← parseExprWith (parseKind input.length) input
  if suffix.isEmpty then pure r else none

theorem decodeExpr_encodeExpr_append (r : Expr) (suffix : List Token) :
    decodeExpr (encodeExpr r ++ suffix) = if suffix.isEmpty then some r else none := by
  unfold decodeExpr
  have hbound : (encode r).length ≤ (encodeExpr r ++ suffix).length := by
    simp only [encodeExpr, List.length_append]
    omega
  rw [parseExprWith_encodeExpr _ r (parseKind_encode r _ hbound)]
  rfl

@[simp] theorem decodeExpr_encodeExpr (r : Expr) :
    decodeExpr (encodeExpr r) = some r := by
  simpa using decodeExpr_encodeExpr_append r []

theorem decodeExpr_encodeExpr_nonempty_suffix (r : Expr) (suffix : List Token)
    (h : suffix ≠ []) : decodeExpr (encodeExpr r ++ suffix) = none := by
  rw [decodeExpr_encodeExpr_append]
  cases suffix with
  | nil => exact False.elim (h rfl)
  | cons _ _ => rfl

theorem encodeExpr_injective : Function.Injective encodeExpr := by
  intro left right h
  have hdecode := congrArg decodeExpr h
  simpa only [decodeExpr_encodeExpr, Option.some.injEq] using hdecode

theorem encode_eq_iff_withSpan_eq (left right : Expr) :
    encode left = encode right ↔ left.withSpan zeroSpan = right.withSpan zeroSpan := by
  constructor
  · intro h
    have hdecode := congrArg decodeKind h
    simpa only [decodeKind_encode, Option.some.injEq] using hdecode
  · intro h
    simpa only [encode_withSpan] using congrArg encode h

theorem exprAtoms_injective : Function.Injective RustDebugFullAtoms.exprAtoms := by
  intro left right h
  apply encodeExpr_injective
  simpa only [exprAtoms_toTokens] using congrArg (List.map RustDebugAtoms.toToken) h

theorem exprAtoms_eq_iff (left right : Expr) :
    RustDebugFullAtoms.exprAtoms left = RustDebugFullAtoms.exprAtoms right ↔ left = right :=
  ⟨fun h => exprAtoms_injective h, congrArg RustDebugFullAtoms.exprAtoms⟩

theorem atoms_eq_iff_withSpan_eq (left right : Expr) :
    RustDebugFullAtoms.atoms left = RustDebugFullAtoms.atoms right ↔
      left.withSpan zeroSpan = right.withSpan zeroSpan := by
  constructor
  · intro h
    apply (encode_eq_iff_withSpan_eq left right).mp
    simpa only [atoms_toTokens] using congrArg (List.map RustDebugAtoms.toToken) h
  · intro h
    simpa only [RustDebugFullAtoms.atoms_withSpan] using congrArg RustDebugFullAtoms.atoms h

def decodeAtoms (input : List RustDebugAtoms.Atom) : Option Expr :=
  decodeExpr (input.map RustDebugAtoms.toToken)

def decodeKindAtoms (input : List RustDebugAtoms.Atom) : Option Expr :=
  decodeKind (input.map RustDebugAtoms.toToken)

@[simp] theorem decodeAtoms_exprAtoms (r : Expr) :
    decodeAtoms (RustDebugFullAtoms.exprAtoms r) = some r := by
  simp [decodeAtoms]

@[simp] theorem decodeKindAtoms_atoms (r : Expr) :
    decodeKindAtoms (RustDebugFullAtoms.atoms r) = some (r.withSpan zeroSpan) := by
  simp [decodeKindAtoms]

def decodeText (input : String) : Option Expr := (RustDebugText.lexAtoms input).bind decodeAtoms

def decodeKindText (input : String) : Option Expr :=
  (RustDebugText.lexAtoms input).bind decodeKindAtoms

@[simp] theorem decodeText_renderAtoms (policy : Scalar → Bool) (r : Expr) :
    decodeText (RustDebugText.renderAtoms policy (RustDebugFullAtoms.exprAtoms r)) = some r := by
  simp [decodeText]

@[simp] theorem decodeKindText_renderAtoms (policy : Scalar → Bool) (r : Expr) :
    decodeKindText (RustDebugText.renderAtoms policy (RustDebugFullAtoms.atoms r)) =
      some (r.withSpan zeroSpan) := by
  simp [decodeKindText]

end RegexRel.RustDebugFullDecode
