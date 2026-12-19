module

public import RegexRel.MatchRelA3CharsetMergeRefine

@[expose] public section

namespace RegexRel.MatchRelA3Charset

/-- All serialized tuple endpoints are the results of the recorded
character-to-u32 casts. Checked interval construction precedes vector init. -/
structure ShorthandArray where
  cells : Nat
  endpoints : List (UInt32 × UInt32)

def ShorthandArray.layout (p : ShorthandArray) : BoxLayout :=
  ⟨4, UInt64.ofNat (8 * p.cells)⟩

def ShorthandArray.execute (p : ShorthandArray) (allocation : Option UInt64) :
    Except Fault (List Interval) := do
  let pointer ← match allocation with
    | none => .error .allocation
    | some location => .ok location
  let constructed ← p.endpoints.mapM fun (start, finish) => pinnedInterval.run start finish
  let _ ← p.layout.validate pointer
  return pinnedNormalize.run constructed

theorem shorthand_array_allocates_first (p : ShorthandArray) :
    p.execute none = .error .allocation := rfl

structure DigitProgram where
  start : Scalar
  finish : Scalar

def DigitProgram.execute (p : DigitProgram) (allocation : Option UInt64) :
    Except Fault (List Interval) :=
  pinnedRange.run pinnedInterval intervalBox pinnedNormalize.run allocation p.start p.finish

end RegexRel.MatchRelA3Charset
