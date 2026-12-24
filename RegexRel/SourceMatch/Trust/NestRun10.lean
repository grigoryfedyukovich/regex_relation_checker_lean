module

public import RegexRel.MatchRelA4Unsupported
public import RegexRel.SourceMatch.Trust.NestCode10

/-! Evaluation of the lowered scan. The iterator boundary supplies a scalar
and its UTF-8 byte index. Normal-return arithmetic uses natural numbers,
with Rust's representable string indices and the admitted depth limit at
the compiler and standard-library boundary. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestRun10

open MatchRelA4Unsupported (FrontendError)
open NestMir10 (bit)
open NestCode10

structure Cursor where
  rest : List Char
  nextOffset : Nat
  position : Position
  escaped : Bool
  depth : Nat
  deriving Inhabited

structure Regs where
  cursor : Cursor
  item : Option (Nat × Char) := none
  offset : Nat := 0
  ch : Char := ' '
  chosen : Position := .outside
  display : Nat := 0
  formatPrefix : String := ""
  formatted : String := ""
  message : String := ""
  endOffset : Nat := 0
  span : MatchCLI.Location := ⟨0, 0⟩
  error : Option FrontendError := none
  result : Option (Except FrontendError Unit) := none
  addedDepth : Nat := 0
  subtractedDepth : Nat := 0

inductive Edge where
  | jump (next : Nat) (regs : Regs)
  | done (result : Except FrontendError Unit)

def execute (limit promoted : Nat) (r : Regs) : Op → Option Edge
  | .initialize next =>
    some (.jump next {cursor := ⟨r.cursor.rest, 0, .outside, false, 0⟩})
  | .intoIter next | .installIter next => some (.jump next r)
  | .poll next =>
    match r.cursor.rest with
    | [] => some (.jump next {r with item := none})
    | ch :: rest =>
      let offset := r.cursor.nextOffset
      let cursor := {r.cursor with rest, nextOffset := offset + ch.utf8Size}
      some (.jump next {r with cursor, item := some (offset, ch)})
  | .item arms => some (.jump (arms.dest (bit r.item.isSome)) r)
  | .unreachable => none
  | .readScalar arms => do
    let (offset, ch) ← r.item
    return .jump (arms.dest (bit r.cursor.escaped)) {r with offset, ch}
  | .ok next => some (.jump next {r with result := some (.ok ())})
  | .setEscaped value next =>
    some (.jump next {r with cursor := {r.cursor with escaped := value}})
  | .classify slash arms =>
    some (.jump (arms.dest r.cursor.position.discriminant)
      {r with cursor := {r.cursor with escaped := r.ch == slash}})
  | .choose position next => some (.jump next {r with chosen := position})
  | .compareChar ch arms => some (.jump (arms.dest (bit (r.ch == ch))) r)
  | .compareDepth arms => some (.jump (arms.dest (bit (r.cursor.depth == limit))) r)
  | .display next => some (.jump next {r with display := promoted})
  | .arguments formatPrefix next => some (.jump next {r with formatPrefix})
  | .format next => some (.jump next {r with formatted := r.formatPrefix ++ toString r.display})
  | .copyMessage next => some (.jump next {r with message := r.formatted})
  | .addOffset n next => some (.jump next {r with endOffset := r.offset + n})
  | .span next => some (.jump next {r with span := ⟨r.offset, r.endOffset⟩})
  | .unsupported next =>
    some (.jump next {r with error := some ⟨.unsupported, r.message, r.span, none⟩})
  | .hint message next => do
    let error ← r.error
    return .jump next {r with error := some {error with hint := some message}}
  | .err next => do
    let error ← r.error
    return .jump next {r with result := some (.error error)}
  | .addDepth n next => some (.jump next {r with addedDepth := r.cursor.depth + n})
  | .setAddedDepth next =>
    some (.jump next {r with cursor := {r.cursor with depth := r.addedDepth}})
  | .subtract n next => some (.jump next {r with subtractedDepth := r.cursor.depth - n})
  | .setSubtractedDepth next =>
    some (.jump next {r with cursor := {r.cursor with depth := r.subtractedDepth}})
  | .applyPosition next =>
    some (.jump next {r with cursor := {r.cursor with position := r.chosen}})
  | .ret => Edge.done <$> r.result

inductive Stop where
  | again (cursor : Cursor)
  | done (result : Except FrontendError Unit)

/-- Follow normal successors up to a return or the edge back to the poll.
Only the cursor is live across that edge. -/
def trace (code : List Op) (limit promoted : Nat) : Nat → Nat → Regs → Option Stop
  | 0, _, _ => none
  | fuel + 1, label, r =>
    match code[label]? with
    | none => none
    | some op =>
      match execute limit promoted r op with
      | none => none
      | some (.done result) => some (.done result)
      | some (.jump next nextRegs) =>
        if next == 3 then some (.again nextRegs.cursor)
        else trace code limit promoted fuel next nextRegs

/-- The refusal route from the poll to return visits seventeen blocks. -/
def pollFuel : Nat := 17

def loop (code : List Op) (limit promoted : Nat) :
    Nat → Cursor → Option (Except FrontendError Unit)
  | 0, _ => none
  | fuel + 1, cursor => do
    match ← trace code limit promoted pollFuel 3 {cursor} with
    | .done result => return result
    | .again next => loop code limit promoted fuel next

def run (code : List Op) (limit promoted : Nat) (text : String) :
    Option (Except FrontendError Unit) := do
  let chars := text.toList
  let some (.again cursor) := trace code limit promoted pollFuel 0
    {cursor := ⟨chars, 0, .outside, false, 0⟩} | none
  loop code limit promoted (chars.length + 1) cursor

end RegexRel.SourceMatch.Trust.NestRun10
