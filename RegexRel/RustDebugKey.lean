module

public import RegexRel.RustDebugTokens
public import RegexRel.RustSourceKey

@[expose] public section

/-!
# Canonical source keys in the ordinary Debug token grammar

The root is an `ExprKind`; child expressions include their `Expr` and zero
`Span` wrappers. No token contains an expression or a complete interval vector.
This structural-token codec does not assume Rust string lexing or byte order.
Source validity is checked separately when raw keys are restored to the AST.
-/

namespace RegexRel.RustDebugKey

open RustAstAdapter RustSourceKey RustDebugTokens

/-- An independent payload grammar, with spans and subtype proof data erased. -/
inductive RawKey where
  | empty
  | literal (value : Nat)
  | charSet (intervals : List Interval)
  | concat (parts : List RawKey)
  | alt (branches : List RawKey)
  | repeat (body : RawKey) (min : Nat) (max : Option Nat)
  | anchorStart
  | anchorEnd
  deriving Repr

def ofExpr : Expr → RawKey
  | .empty _ => .empty
  | .literal value _ => .literal value.val
  | .charSet set _ => .charSet set.val
  | .concat parts _ => .concat (parts.map ofExpr)
  | .alt branches _ => .alt (branches.map ofExpr)
  | .repeat body lo hi _ => .repeat (ofExpr body) lo hi
  | .anchorStart _ => .anchorStart
  | .anchorEnd _ => .anchorEnd

@[simp] theorem ofExpr_key (r : Expr) : ofExpr (key r) = ofExpr r := by
  unfold key
  induction r using Expr.rec
      (motive_2 := fun rs => rs.map (fun r => ofExpr (zeroSpans r)) = rs.map ofExpr) with
  | empty s | literal value s | charSet set s | anchorStart s | anchorEnd s =>
      simp only [zeroSpans, ofExpr]
  | concat rs s ih | alt rs s ih =>
      simp only [zeroSpans, ofExpr, List.map_map, Function.comp_def, ih]
  | «repeat» body lo hi s ih => simp only [zeroSpans, ofExpr, ih]
  | nil => rfl
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

mutual
  /-- Constructor and field ordering after lexical atoms have been read. -/
  def encode : RawKey → List Token
    | .empty => [.word .Empty]
    | .literal value => [.word .Literal, .punct .lParen, .character value, .punct .rParen]
    | .charSet intervals =>
        [.word .CharSet, .punct .lParen] ++ encodeSet intervals ++ [.punct .rParen]
    | .concat parts =>
        [.word .Concat, .punct .lParen, .punct .lBracket] ++ encodeMembers parts ++ [.punct .rParen]
    | .alt branches =>
        [.word .Alt, .punct .lParen, .punct .lBracket] ++ encodeMembers branches ++ [.punct .rParen]
    | .repeat body lo hi =>
        [.word .Repeat, .punct .lBrace, .word .expr, .punct .colon] ++
        exprPrefix ++ encode body ++ exprTail ++
        [.punct .comma, .word .min, .punct .colon, .number lo,
          .punct .comma, .word .max, .punct .colon] ++
        encodeOption hi ++ [.punct .rBrace]
    | .anchorStart => [.word .AnchorStart]
    | .anchorEnd => [.word .AnchorEnd]
  termination_by r => sizeOf r
  decreasing_by all_goals simp_wf; all_goals omega

  /-- Vector payload including its closing bracket and full zero-span children. -/
  def encodeMembers : List RawKey → List Token
    | [] => [.punct .rBracket]
    | r :: rs => exprPrefix ++ encode r ++ exprTail ++
        match rs with
        | [] => [.punct .rBracket]
        | next :: rest => .punct .comma :: encodeMembers (next :: rest)
  termination_by rs => sizeOf rs
  decreasing_by all_goals simp_wf; all_goals omega
end

def encodeExpr (r : RawKey) : List Token := exprPrefix ++ encode r ++ exprTail

theorem encodeMembers_cons (r : RawKey) (rs : List RawKey) :
    encodeMembers (r :: rs) = encodeExpr r ++
      (match rs with | [] => [.punct .rBracket] | _ :: _ => .punct .comma :: encodeMembers rs) := by
  cases rs <;> simp only [encodeMembers, encodeExpr, List.append_assoc]

/-- Parse a nested full expression using the supplied constructor parser. -/
def parseExprWith (parse : List Token → Option (RawKey × List Token))
    (input : List Token) : Option (RawKey × List Token) := do
  let input ← readPrefix exprPrefix input
  let (r, input) ← parse input
  let input ← readPrefix exprTail input
  pure (r, input)

theorem parseExprWith_encodeExpr (parse : List Token → Option (RawKey × List Token))
    (r : RawKey)
    (h : ∀ suffix, parse (encode r ++ suffix) = some (r, suffix))
    (suffix : List Token) :
    parseExprWith parse (encodeExpr r ++ suffix) = some (r, suffix) := by
  simp [parseExprWith, encodeExpr, List.append_assoc, readPrefix_append, h]

def readNumber : List Token → Option (Nat × List Token)
  | .number value :: suffix => some (value, suffix)
  | _ => none

mutual
  /-- Fuel bounds recursive constructor/vector descent. Atomic fields and
  interval vectors use the separate primitive parsers. -/
  def parseKind : Nat → List Token → Option (RawKey × List Token)
    | 0, _ => none
    | _ + 1, .word .Empty :: suffix => some (.empty, suffix)
    | _ + 1, .word .Literal :: .punct .lParen :: .character value :: .punct .rParen :: suffix =>
        some (.literal value, suffix)
    | _ + 1, .word .CharSet :: .punct .lParen :: input => do
        let (intervals, input) ← decodeSet input
        let input ← readPrefix [.punct .rParen] input
        pure (.charSet intervals, input)
    | fuel + 1, .word .Concat :: .punct .lParen :: .punct .lBracket :: input => do
        let (parts, input) ← parseMembers fuel input
        let input ← readPrefix [.punct .rParen] input
        pure (.concat parts, input)
    | fuel + 1, .word .Alt :: .punct .lParen :: .punct .lBracket :: input => do
        let (parts, input) ← parseMembers fuel input
        let input ← readPrefix [.punct .rParen] input
        pure (.alt parts, input)
    | fuel + 1, .word .Repeat :: .punct .lBrace :: .word .expr :: .punct .colon :: input => do
        let (body, input) ← parseExprWith (parseKind fuel) input
        let input ← readPrefix [.punct .comma, .word .min, .punct .colon] input
        let (lo, input) ← readNumber input
        let input ← readPrefix [.punct .comma, .word .max, .punct .colon] input
        let (hi, input) ← decodeOption input
        let input ← readPrefix [.punct .rBrace] input
        pure (.repeat body lo hi, input)
    | _ + 1, .word .AnchorStart :: suffix => some (.anchorStart, suffix)
    | _ + 1, .word .AnchorEnd :: suffix => some (.anchorEnd, suffix)
    | _ + 1, _ => none
  termination_by fuel _ => fuel

  /-- Ordinary Debug vectors have commas between entries and no trailing
  comma. A comma followed by an empty vector tail is explicitly rejected. -/
  def parseMembers : Nat → List Token → Option (List RawKey × List Token)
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

theorem encode_repeat (body : RawKey) (lo : Nat) (hi : Option Nat) :
    encode (.repeat body lo hi) =
      [.word .Repeat, .punct .lBrace, .word .expr, .punct .colon] ++
      encodeExpr body ++
      [.punct .comma, .word .min, .punct .colon, .number lo,
        .punct .comma, .word .max, .punct .colon] ++
      encodeOption hi ++ [.punct .rBrace] := by
  simp only [encode, encodeExpr, List.append_assoc]

theorem parseMembers_framed (fuel : Nat) (r : RawKey) (suffix : List Token) :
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

/-- The parser recovers every constructor and leaves an arbitrary suffix
untouched. The token count is a uniform bound on recursive descent. -/
theorem parseKind_encode (r : RawKey) :
    ∀ fuel, (encode r).length ≤ fuel → ∀ suffix,
      parseKind fuel (encode r ++ suffix) = some (r, suffix) := by
  induction r using RawKey.rec
      (motive_2 := fun rs => ∀ fuel, (encodeMembers rs).length ≤ fuel → ∀ suffix,
        parseMembers fuel (encodeMembers rs ++ suffix) = some (rs, suffix)) with
  | empty | anchorStart | anchorEnd =>
      intro fuel h suffix
      cases fuel with
      | zero => simp [encode] at h
      | succ fuel => simp [encode, parseKind]
  | literal value =>
      intro fuel h suffix
      cases fuel with
      | zero => simp [encode] at h
      | succ fuel => simp [encode, parseKind]
  | charSet intervals =>
      intro fuel h suffix
      cases fuel with
      | zero =>
          simp only [encode, List.length_append, List.length_cons, List.length_nil] at h
          omega
      | succ fuel =>
          simp [encode, parseKind, List.append_assoc, decodeSet_encodeSet, readPrefix]
  | concat parts ih | alt parts ih =>
      intro fuel h suffix
      cases fuel with
      | zero =>
          simp only [encode, List.length_append, List.length_cons, List.length_nil] at h
          omega
      | succ fuel =>
          have hparts : (encodeMembers parts).length ≤ fuel := by
            simp only [encode, List.length_append, List.length_cons, List.length_nil] at h
            omega
          simp [encode, parseKind, List.append_assoc, ih fuel hparts, readPrefix]
  | «repeat» body lo hi ih =>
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
          simp [parseKind, hframe, readPrefix, readNumber, decodeOption_encodeOption]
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

/-- Decode a whole bare-kind key, rejecting any remaining tokens. The input
length supplies enough fuel for every encoded key. Primitive domain checks
are intentionally separate from this raw structural parser. -/
def decodeRaw (input : List Token) : Option RawKey := do
  let (r, suffix) ← parseKind input.length input
  if suffix.isEmpty then pure r else none

theorem decodeRaw_encode_append (r : RawKey) (suffix : List Token) :
    decodeRaw (encode r ++ suffix) = if suffix.isEmpty then some r else none := by
  unfold decodeRaw
  have hbound : (encode r).length ≤ (encode r ++ suffix).length := by
    simp only [List.length_append]
    omega
  rw [parseKind_encode r _ hbound]
  rfl

@[simp] theorem decodeRaw_encode (r : RawKey) : decodeRaw (encode r) = some r := by
  simpa using decodeRaw_encode_append r []

/-- Whole-key decoding rejects every nonempty suffix after a complete key. -/
theorem decodeRaw_encode_nonempty_suffix (r : RawKey) (suffix : List Token)
    (h : suffix ≠ []) : decodeRaw (encode r ++ suffix) = none := by
  rw [decodeRaw_encode_append]
  cases suffix with
  | nil => exact False.elim (h rfl)
  | cons _ _ => rfl

theorem encode_injective : Function.Injective encode := by
  intro left right h
  have := congrArg decodeRaw h
  simpa only [decodeRaw_encode, Option.some.injEq] using this

theorem encode_eq_iff (left right : RawKey) : encode left = encode right ↔ left = right :=
  ⟨fun h => encode_injective h, congrArg encode⟩

/-- Canonical source rendering into the explicit Debug structural token
grammar. Character quoting, decimal digits and UTF-8 strings are not tokens. -/
def render (r : Expr) : List Token := encode (ofExpr r)

@[simp] theorem render_key (r : Expr) : render (key r) = render r := by
  simp only [render, ofExpr_key]

@[simp] theorem decodeRaw_render (r : Expr) : decodeRaw (render r) = some (ofExpr r) :=
  decodeRaw_encode _

end RegexRel.RustDebugKey
