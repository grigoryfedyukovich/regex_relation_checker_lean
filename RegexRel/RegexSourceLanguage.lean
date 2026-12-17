module

public import RegexRel.RustAstAdapter
public import RegexRel.RustDebugChar

@[expose] public section

namespace RegexRel.RegexSourceLanguage

structure Policy where
  alphabet : Alphabet
  dotMatchesNewline : Bool
  maxRepeat : Nat
  wordMax : Nat

inductive ErrorCategory where
  | syntax | unsupported
  deriving DecidableEq

inductive Diagnostic where
  | missingAtom | unmatchedGroup | unterminatedClass | trailingBackslash
  | malformedCount | countOverflow | reversedCount | repeatedQuantifier | reversedRange
  | groupPrefix | lazyOrPossessive | backreference | assertion | unknownEscape
  | nonAlphabetLiteral | nonLiteralRange | repeatLimit | anchorPosition
  deriving DecidableEq

def Diagnostic.category : Diagnostic → ErrorCategory
  | .missingAtom | .unmatchedGroup | .unterminatedClass | .trailingBackslash
  | .malformedCount | .countOverflow | .reversedCount | .repeatedQuantifier | .reversedRange => .syntax
  | .groupPrefix | .lazyOrPossessive | .backreference | .assertion | .unknownEscape
  | .nonAlphabetLiteral | .nonLiteralRange | .repeatLimit | .anchorPosition => .unsupported

inductive Escape where
  | literal (value : Char)
  | charSet (set : CharClass)

def escapedPunctuation : List Char :=
  ['\\', '.', '+', '*', '?', '(', ')', '[', ']', '{', '}', '|', '^', '$', '-', '/']

def escape (inClass : Bool) (code : Char) : Except Diagnostic Escape :=
  match code with
  | 'd' => .ok (.charSet digit)
  | 'D' => .ok (.charSet (.complement digit))
  | 'w' => .ok (.charSet wordClass)
  | 'W' => .ok (.charSet (.complement wordClass))
  | 's' => .ok (.charSet spaceClass)
  | 'S' => .ok (.charSet (.complement spaceClass))
  | 'n' => .ok (.literal '\n')
  | 'r' => .ok (.literal '\r')
  | 't' => .ok (.literal '\t')
  | '0' => .ok (.literal (Char.ofNat 0))
  | 'b' => if inClass then .ok (.literal (Char.ofNat 8)) else .error .assertion
  | other =>
    if escapedPunctuation.contains other then .ok (.literal other)
    else if '1' ≤ other ∧ other ≤ '9' then .error .backreference
    else if !inClass && ['A', 'z', 'Z', 'G'].contains other then .error .assertion
    else .error .unknownEscape

def acceptsChar (policy : Policy) (value : Char) : Bool :=
  policy.alphabet.admits (RustDebugChar.ofChar value)

def ordinary (value : Char) : Bool :=
  !['(', ')', '[', '.', '\\', '^', '$', '*', '+', '?', '{', '|'].contains value

inductive ClassToken where
  | raw (value : Char)
  | escaped (code : Char)

def ClassToken.spelling : ClassToken → List Char
  | .raw value => [value]
  | .escaped code => ['\\', code]

def ClassToken.meaning (policy : Policy) (first : Bool) : ClassToken → Except Diagnostic Escape
  | .raw value =>
    if value = '\\' then .error .trailingBackslash
    else if value = ']' ∧ first = false then .error .unterminatedClass
    else if acceptsChar policy value then .ok (.literal value)
    else .error .nonAlphabetLiteral
  | .escaped code => do
    let meaning ← escape true code
    match meaning with
    | .charSet set => pure (.charSet set)
    | .literal value =>
      if acceptsChar policy value then pure (.literal value) else .error .nonAlphabetLiteral

inductive ClassItem where
  | unit (token : ClassToken)
  | range (lo hi : ClassToken)

def ClassItem.spelling : ClassItem → List Char
  | .unit token => token.spelling
  | .range lo hi => lo.spelling ++ ['-'] ++ hi.spelling

def ClassItem.meaning (policy : Policy) (first : Bool) : ClassItem → Except Diagnostic CharClass
  | .unit token => do
    match ← token.meaning policy first with
    | .literal value => pure (literal value.toNat)
    | .charSet set => pure set
  | .range lo hi => do
    let lower ← lo.meaning policy first
    let upper ← hi.meaning policy false
    match lower, upper with
    | .literal a, .literal b =>
      if a ≤ b then pure (.interval ⟨a.toNat, b.toNat⟩) else .error .reversedRange
    | _, _ => .error .nonLiteralRange

def startsRange : List Char → Bool
  | '-' :: next :: _ => next != ']'
  | _ => false

/-- The next two source characters determine whether a standalone token is
actually followed by a range. A final literal hyphen remains a class item. -/
def classItems (policy : Policy) (first : Bool) : List ClassItem → Except Diagnostic CharClass
  | [] => pure (.interval ⟨1, 0⟩)
  | item :: rest => do
    if (match item with | .unit _ => startsRange (rest.flatMap ClassItem.spelling ++ [']']) | .range .. => false)
    then throw .nonLiteralRange
    let head ← item.meaning policy first
    let tail ← classItems policy false rest
    pure (.union head tail)

def bracket (policy : Policy) (negated : Bool) (items : List ClassItem) : Except Diagnostic CharClass :=
  if items.isEmpty then .error .unterminatedClass
  else if !negated && (items.flatMap ClassItem.spelling).head? == some '^' then .error .unterminatedClass
  else (classItems policy true items).map (fun set => if negated then .complement set else set)

def decimal (policy : Policy) (digits : List Char) : Except Diagnostic Nat :=
  if digits.isEmpty || !(digits.all (fun ch => '0' ≤ ch && ch ≤ '9')) then .error .malformedCount
  else
    let number := digits.foldl (fun prior d => 10 * prior + (d.toNat - '0'.toNat)) 0
    if number ≤ policy.wordMax then .ok number else .error .countOverflow

inductive Quantifier where
  | star | plus | optional
  | exact (count : List Char)
  | atLeast (count : List Char)
  | between (lower upper : List Char)

def Quantifier.spelling : Quantifier → List Char
  | .star => ['*']
  | .plus => ['+']
  | .optional => ['?']
  | .exact digits => '{' :: digits ++ ['}']
  | .atLeast digits => '{' :: digits ++ [',', '}']
  | .between lower upper => '{' :: lower ++ [','] ++ upper ++ ['}']

def enforceRepeat (policy : Policy) (lower : Nat) (upper : Option Nat) : Except Diagnostic (Nat × Option Nat) :=
  match upper with
  | none =>
    if lower ≤ policy.maxRepeat then .ok (lower, none) else .error .repeatLimit
  | some hi =>
    if hi < lower then .error .reversedCount
    else if hi ≤ policy.maxRepeat then .ok (lower, some hi)
    else .error .repeatLimit

def Quantifier.bounds (policy : Policy) : Quantifier → Except Diagnostic (Nat × Option Nat)
  | .star => .ok (0, none)
  | .plus => .ok (1, none)
  | .optional => .ok (0, some 1)
  | .exact digits => do
    let n ← decimal policy digits
    enforceRepeat policy n (some n)
  | .atLeast digits => do
    let n ← decimal policy digits
    enforceRepeat policy n none
  | .between lower upper => do
    let lo ← decimal policy lower
    let hi ← decimal policy upper
    enforceRepeat policy lo (some hi)

/-- Concrete grammar candidates. A singleton concatenation or alternation
is represented directly by its child, and empty concatenation is epsilon. -/
inductive Form where
  | raw (value : Char)
  | escaped (code : Char)
  | dot
  | bracket (negated : Bool) (items : List ClassItem)
  | startAnchor | endAnchor
  | group (body : Form)
  | repeat (body : Form) (quantifier : Quantifier)
  | concat (parts : List Form)
  | alt (branches : List Form)

def Form.atom : Form → Bool
  | .repeat .. | .concat .. | .alt .. => false
  | _ => true

def Form.piece : Form → Bool
  | .concat .. | .alt .. => false
  | _ => true

def Form.branch : Form → Bool
  | .alt .. => false
  | _ => true

def Form.spelling : Form → List Char
  | .raw value => [value]
  | .escaped code => ['\\', code]
  | .dot => ['.']
  | .bracket negated items => '[' :: (if negated then ['^'] else []) ++ items.flatMap ClassItem.spelling ++ [']']
  | .startAnchor => ['^']
  | .endAnchor => ['$']
  | .group body => '(' :: body.spelling ++ [')']
  | .repeat body q => body.spelling ++ q.spelling
  | .concat parts => parts.flatMap Form.spelling
  | .alt branches => List.intercalate ['|'] (branches.map Form.spelling)

/-- Only the anchor-relevant part of the parsed shape. Plain grouping
rewrites the span and preserves this shape, including a whole-expression
group around a concatenation containing anchors. -/
inductive Boundary where
  | plain | start | finish
  | concat (parts : List Boundary)
  | nested (hasAnchor : Bool)

mutual
  def Boundary.hasAnchor : Boundary → Bool
    | .plain => false
    | .start | .finish => true
    | .nested found => found
    | .concat parts => Boundary.hasAnchorList parts
  termination_by part => sizeOf part
  decreasing_by simp_wf

  def Boundary.hasAnchorList : List Boundary → Bool
    | [] => false
    | first :: rest => first.hasAnchor || Boundary.hasAnchorList rest
  termination_by parts => sizeOf parts
  decreasing_by all_goals simp_wf; all_goals omega
end

def Boundary.atRoot : Boundary → Bool
  | .plain | .start | .finish => true
  | .nested found => !found
  | .concat parts =>
    parts.zipIdx.all fun (part, index) =>
      match part with
      | .start => index == 0
      | .finish => index + 1 == parts.length
      | _ => !part.hasAnchor

mutual
  def Form.boundary : Form → Boundary
    | .startAnchor => .start
    | .endAnchor => .finish
    | .group body => body.boundary
    | .repeat body _ => .nested body.boundary.hasAnchor
    | .concat parts => .concat (Form.boundaries parts)
    | .alt branches => .nested (Boundary.hasAnchorList (Form.boundaries branches))
    | _ => .plain
  termination_by form => sizeOf form
  decreasing_by all_goals simp_wf; all_goals omega

  def Form.boundaries : List Form → List Boundary
    | [] => []
    | first :: rest => first.boundary :: Form.boundaries rest
  termination_by forms => sizeOf forms
  decreasing_by all_goals simp_wf; all_goals omega
end

def resolveEscape (policy : Policy) (view : Escape) : Except Diagnostic CharClass :=
  match view with
  | .literal value =>
    if acceptsChar policy value then .ok (literal value.toNat) else .error .nonAlphabetLiteral
  | .charSet set => .ok set

mutual
  /-- Resolve character semantics from a grammar derivation, independently
  of an input cursor or any backend result. -/
  def interpret (policy : Policy) : Form → Except Diagnostic (PublicAst CharClass)
    | .raw value =>
      if !ordinary value then .error .missingAtom
      else (resolveEscape policy (.literal value)).map PublicAst.atom
    | .escaped code => do
      let item ← escape false code
      (resolveEscape policy item).map PublicAst.atom
    | .dot => .ok (.atom (dot policy.dotMatchesNewline))
    | .bracket negated items => (bracket policy negated items).map PublicAst.atom
    | .startAnchor | .endAnchor => .ok .empty
    | .group body => interpret policy body
    | .repeat body quantifier => do
      if !body.atom then throw .missingAtom
      let resolved ← interpret policy body
      let bounds ← quantifier.bounds policy
      pure (.repeat resolved bounds.1 bounds.2)
    | .concat parts => do
      if parts.length == 1 || !(parts.all Form.piece) then throw .missingAtom
      pure (.concat (← interpretList policy parts))
    | .alt branches => do
      if branches.length < 2 || !(branches.all Form.branch) then throw .missingAtom
      pure (.alt (← interpretList policy branches))
  termination_by form => sizeOf form
  decreasing_by all_goals simp_wf; all_goals omega

  def interpretList (policy : Policy) : List Form → Except Diagnostic (List (PublicAst CharClass))
    | [] => pure []
    | first :: rest => do
      let head ← interpret policy first
      let tail ← interpretList policy rest
      pure (head :: tail)
  termination_by forms => sizeOf forms
  decreasing_by all_goals simp_wf; all_goals omega
end

def SyntaxAdmission (policy : Policy) (form : Form) : Prop :=
  form.boundary.atRoot = true ∧ ∃ resolved, interpret policy form = .ok resolved

def TextAdmission (policy : Policy) (text : List Char) : Prop :=
  ∃ form, form.spelling = text ∧ SyntaxAdmission policy form

def PatternLanguage (policy : Policy) (text : List Char) : Language Scalar :=
  {word | ∃ form resolved, form.spelling = text ∧ form.boundary.atRoot = true ∧
      interpret policy form = .ok resolved ∧ word ∈ resolved.denote (CharClass.test policy.alphabet)}

def checkForm (policy : Policy) (form : Form) : Except Diagnostic (PublicAst CharClass) := do
  let parsed ← interpret policy form
  if form.boundary.atRoot then pure parsed else throw .anchorPosition

theorem denotation_and_admission (policy : Policy) (form : Form) :
    ((∃ ast, checkForm policy form = .ok ast) ↔ SyntaxAdmission policy form) ∧
    ∀ ast, checkForm policy form = .ok ast →
      (PublicAst.normalize ast).denote (CharClass.test policy.alphabet) =
        ast.denote (CharClass.test policy.alphabet) := by
  refine ⟨?_, fun ast _ => PublicAst.normalize_correct _ ast⟩
  unfold SyntaxAdmission checkForm
  cases interpret policy form <;> cases form.boundary.atRoot <;>
    simp [bind, pure, throw, Except.bind, Except.pure]

namespace Controls

def ascii : Policy := ⟨.ascii, false, 1000, 2 ^ 32 - 1⟩
def bracketCaret : Form := .bracket false [.unit (.escaped '^')]

theorem alphabet_and_escape_controls :
    (escape true 'b').isOk = true ∧ (escape false 'b').isOk = false ∧
    (checkForm ascii (.raw 'é')).isOk = false ∧
    (checkForm ascii (.raw '}')).isOk = true := by decide +kernel

theorem accepts_empty_alternation_branch :
    (checkForm ascii (.alt [.concat [], .raw 'x'])).isOk = true := by decide +kernel

theorem boundary_controls :
    (checkForm ascii (.group (.concat [.startAnchor, .raw 'x', .endAnchor]))).isOk = true ∧
    (checkForm ascii (.concat [.group (.concat [.startAnchor, .raw 'x']), .raw 'y'])).isOk = false ∧
    (checkForm ascii (.alt [.startAnchor, .raw 'x'])).isOk = false := by decide +kernel

theorem repetition_controls :
    (Quantifier.bounds ascii (.between ['0', '2'] ['5'])).isOk = true ∧
    (Quantifier.bounds ascii (.between ['2'] ['1'])).isOk = false ∧
    (Quantifier.bounds ascii (.atLeast ['1', '0', '0', '1'])).isOk = false := by decide +kernel

end Controls

end RegexRel.RegexSourceLanguage
