module

public import RegexRel.MatchRelA4MatchesImage
public import RegexRel.SourceMatch.PublicPinBodies

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open MatchRelA4Matches (Operand Rvalue Callee Terminator Block)

inductive LocalType where
  | boolean | receiver | subject | vector | iterator | optionChar | char
  | tag | vectorRef | slice | iteratorMut
  deriving DecidableEq, Repr

def LocalType.spelling : LocalType → String
  | .boolean => "bool"
  | .receiver => "&Nfa"
  | .subject => "&str"
  | .vector => "std::vec::Vec<usize>"
  | .iterator => "std::str::Chars<'_>"
  | .optionChar => "std::option::Option<char>"
  | .char => "char"
  | .tag => "isize"
  | .vectorRef => "&std::vec::Vec<usize>"
  | .slice => "&[usize]"
  | .iteratorMut => "&mut std::str::Chars<'_>"

def localTypes : List LocalType :=
  [.boolean, .receiver, .subject, .vector, .iterator, .optionChar, .char,
    .tag, .vectorRef, .slice, .iteratorMut]

def starts (text prefixText : String) : Bool :=
  text.toList.take prefixText.toList.length == prefixText.toList

def stripPrefix (prefixText text : String) : Option String :=
  if starts text prefixText then
    some (String.ofList (text.toList.drop prefixText.toList.length))
  else none

def stripSuffix (suffixText text : String) : Option String :=
  let keep := text.toList.length - suffixText.toList.length
  if text.toList.drop keep == suffixText.toList then
    some (String.ofList (text.toList.take keep))
  else none

def between (start stop text : String) : Option String := do
  stripSuffix stop (← stripPrefix start text)

def splitChars (separator : List Char) (width : Nat) :
    Nat → List Char → List Char → List String
  | 0, _, current => [String.ofList current.reverse]
  | _ + 1, [], current => [String.ofList current.reverse]
  | remaining + 1, ch :: rest, current =>
    if (ch :: rest).take width == separator then
      String.ofList current.reverse ::
        splitChars separator width remaining ((ch :: rest).drop width) []
    else splitChars separator width remaining rest (ch :: current)

def splitTokens (text separator : String) : List String :=
  splitChars separator.toList separator.toList.length text.toList.length text.toList []

def splitPair (separator text : String) : Option (String × String) :=
  match splitTokens text separator with
  | [a, b] => some (a, b)
  | _ => none

/-- Printed indices are canonical decimal naturals. -/
def natural (text : String) : Option Nat := do
  let digits := text.toList
  match digits with
  | [] | '0' :: _ :: _ => none
  | _ => digits.foldlM (fun n ch =>
      if '0' ≤ ch && ch ≤ '9' then some (10 * n + (ch.toNat - 48)) else none) 0

def localIndex (text : String) : Option Nat := do natural (← stripPrefix "_" text)
def label (text : String) : Option Nat := do natural (← stripPrefix "bb" text)

def decodeType (text : String) : Option LocalType :=
  localTypes.find? fun ty => ty.spelling == text

def decodeOperand (text : String) : Option Operand :=
  (do return .copy (← localIndex (← stripPrefix "copy " text))) <|>
  (do return .move (← localIndex (← stripPrefix "move " text)))

def decodeRvalue (text : String) : Option Rvalue :=
  (decodeOperand text).map .operand <|>
  (do return .borrow (← localIndex (← stripPrefix "&mut " text)) true) <|>
  (do return .borrow (← localIndex (← stripPrefix "&" text)) false) <|>
  (do return .discriminant (← localIndex (← between "discriminant(" ")" text))) <|>
  (do
    let (reg, field) ← splitPair " as Some)." (← between "copy ((" ": char)" text)
    return .optionPayload (← localIndex reg) (← natural field)) <|>
  (if text == "const false" then some (.bool false)
   else if text == "const true" then some (.bool true)
   else none)

def decodeAssignment (text : String) : Option (Nat × Rvalue) := do
  let (destination, expression) ← splitPair " = " (← stripSuffix ";" text)
  return (← localIndex destination, ← decodeRvalue expression)

def calleeNames : List (String × Callee) :=
  [("Nfa::start_subset", .start),
   ("core::str::<impl str>::chars", .chars),
   ("<Chars<'_> as IntoIterator>::into_iter", .intoIter),
   ("<Chars<'_> as Iterator>::next", .nextChar),
   ("<Vec<usize> as Deref>::deref", .derefVec),
   ("Nfa::step", .advance),
   ("Vec::<usize>::is_empty", .isEmpty),
   ("Nfa::is_accepting", .accept)]

def decodeSuccessor (text : String) : Option Nat := do
  label (← between "[return: " ", unwind unreachable];" text)

def decodeDrop (text : String) : Option Terminator := do
  let (reg, tail) ← splitPair ") -> " (← stripPrefix "drop(" text)
  return .drop (← localIndex reg) (← decodeSuccessor tail)

def decodeCall (text : String) : Option Terminator := do
  let (out, body) ← splitPair " = " text
  let (operation, tail) ← splitPair ") -> " body
  let (name, args) ← splitPair "(" operation
  let target ← calleeNames.lookup name
  let operands ← if args.isEmpty then some [] else (splitTokens args ", ").mapM decodeOperand
  return .call (← localIndex out) target operands (← decodeSuccessor tail)

def decodeArm (text : String) : Option (Nat × Nat) := do
  let (tag, pc) ← splitPair ": " text
  return (← natural tag, ← label pc)

def decodeBranch (text : String) : Option Terminator := do
  let (op, table) ← splitPair ") -> [" (← between "switchInt(" "];" text)
  let arms := splitTokens table ", "
  let fallback ← label (← stripPrefix "otherwise: " (← arms.getLast?))
  let cases ← arms.dropLast.mapM decodeArm
  return .branch (← decodeOperand op) cases fallback

def decodeTerminator (text : String) : Option Terminator :=
  (if text == "return;" then some .ret else
    if text == "unreachable;" then some .unreachable else none) <|>
  (do return .jump (← label (← between "goto -> " ";" text))) <|>
  decodeDrop text <|> decodeBranch text <|> decodeCall text

def decodeBlock (b : PublicPin.Block) : Option Block := do
  return ⟨← b.statements.mapM decodeAssignment, ← decodeTerminator b.terminator⟩

/-- Preamble scopes and debug records describe the indentation of a local
declaration. Their exact text is also checked at the pinned boundary. -/
def decodeDeclaration (line : String) : Option (Option (Nat × LocalType)) := do
  let text := String.ofList (line.toList.dropWhile (· == ' '))
  if text.isEmpty || text == "}" || starts text "scope " || starts text "debug " then
    return none
  let declaration ← stripPrefix "let " text
  let declaration := (stripPrefix "mut " declaration).getD declaration
  let (reg, ty) ← splitPair ": " (← stripSuffix ";" declaration)
  return some (← localIndex reg, ← decodeType ty)

def decodeLocals (preambleRows : List String) : Option (List (Nat × LocalType)) := do
  let declarations ← preambleRows.mapM decodeDeclaration
  return (1, .receiver) :: (2, .subject) :: declarations.filterMap id

theorem decode_matches_program :
    PublicPin.pin51832.blocks.mapM decodeBlock = some MatchRelA4Matches.pinnedMatches := by
  decide +kernel

end RegexRel.SourceMatch.Trust
