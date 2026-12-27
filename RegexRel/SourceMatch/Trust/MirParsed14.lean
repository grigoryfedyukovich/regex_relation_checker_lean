module

public import RegexRel.SourceMatch.Trust.MirClassItem14
public import RegexRel.SourceMatch.Trust.MirLeafDecode14

/-! Common result of a typed parser call: the same live mutable
receiver plus the actual parsed AST. A successful callback must
supply a returned receiver with the exact parser position, not a
separate arbitrary next cursor. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirParsed14

open MirBorrow14 (Cell Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open MirClassItem14 (finalCell)
open RustParserRecursive (Parsed)
open RegexSourceLanguage (Policy)
open ParserSites (Result)

structure ParsedResult where
  cell : Cell (Cursor Policy)
  parsed : Parsed

abbrev Service := Cell (Cursor Policy) → Ref → Option (Result ParsedResult)

def projected (c : Cell (Cursor Policy)) (s : Cursor Policy) (n : Nat)
    (result : Result Parsed) : Result ParsedResult :=
  result.map (fun x => ⟨finalCell c s n x.next,x⟩)

/-- Specification of an abstract recursive service at a particular
input/configuration. The only abstract output beyond the parser
result is the number of consumed fresh-loan slots. -/
def ServiceRefines (run : Service) (p : Policy) (input : String) (model : Nat → Result Parsed) : Prop :=
  ∀ (c : Cell (Cursor Policy)) (r : Ref) (s : Cursor Policy),
    read c r = some s → r.loan.kind = .exclusive → Related s →
    s.input.utf8ByteSize < 2^64 → s.input = input → s.config = p →
    ∃ n, run c r = some (projected c s n (model s.pos))

theorem projected_map (c : Cell (Cursor Policy)) (s : Cursor Policy) (n : Nat)
    (out : Result Parsed) :
    (projected c s n out).map (·.parsed) = out := by cases out <;> rfl

theorem returned_receiver (c : Cell (Cursor Policy)) (r : Ref) (s : Cursor Policy) (n : Nat)
    (out : Parsed) (live : read c r = some s) :
    read (finalCell c s n out.next) r = some {s with pos := out.next} ∧
      (finalCell c s n out.next).loans = c.loans ∧ (finalCell c s n out.next).owner = c.owner ∧
      (finalCell c s n out.next).epoch = c.epoch :=
  ⟨MirClassItem14.read_final c r s n out.next live,rfl,rfl,rfl⟩

end RegexRel.SourceMatch.Trust.MirParsed14
