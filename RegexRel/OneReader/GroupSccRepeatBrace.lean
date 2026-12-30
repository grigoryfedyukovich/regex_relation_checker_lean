import RegexRel.OneReader.GroupSccRepeatWorld
import RegexRel.OneReader.BraceModel
import RegexRel.OneReader.GroupSccFrames

/-! Rebase an actual checked braced-quantifier call into its private
parser/config frame; only the result and cursor leave the frame. The
outer parser retains its original input, entries and config reference. -/
namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

def decodeBraceEntry : Val → Option Entry
  | .node "" [.nat n,.char c] => some ⟨n,c⟩
  | _ => none

private theorem decodeBraceEntries (xs : List Entry) :
    xs.mapM (decodeBraceEntry ∘ Cursor.entry) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rcases a with ⟨n,c⟩; simp [List.mapM_cons,Cursor.entry,decodeBraceEntry,ih]

def checkedBraceCallback (img : Array String) (limit numberFuel bodyFuel : Nat)
    (owner : Val) : Option (Val × Val) := do
  let .node "Parser" [.str input,.node "slice" entries,.nat pos,config] := owner | none
  let decoded ← entries.mapM decodeBraceEntry
  guard (decoded = charIndices input)
  let (v,after) ← Brace.runBracesFuelled img input pos limit numberFuel bodyFuel
  let .node "Parser" [_,_,.nat next,_] := after | none
  return (v,Owner input next config)

theorem checkedBraceCallback_at {img : Array String} (gate : Brace.syntaxCheck img = true)
    (policy : Policy) (word : policy.wordMax = Decimal.maximum)
    (input : String) (pos : Nat) (config : Val) (e : Entry) (read : peek input pos = some e)
    (len : (charIndices input).length < Decimal.bound) (clen : input.toList.length < Decimal.bound)
    (bytes : input.utf8ByteSize < Decimal.bound) :
    ∃ nf bf, ∀ extra, checkedBraceCallback img policy.maxRepeat nf (bf+extra) (Owner input pos config) =
      some (Brace.siteValue input (ParserSites.braces policy input pos),
        Owner input (Brace.bracedSpec input pos policy.maxRepeat).2 config) := by
  obtain ⟨nf,bf,ran⟩ := Brace.linked_existing gate policy word input pos e read len clen bytes
  refine ⟨nf,bf,fun extra => ?_⟩
  simp [checkedBraceCallback,Owner,Cursor.parser,LinkedBodies.ParserState.encoded,
    ran extra,Brace.owner,decodeBraceEntries]

end RegexRel.OneReader.ParserGroup
