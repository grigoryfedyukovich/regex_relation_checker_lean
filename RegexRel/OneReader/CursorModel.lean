import RegexRel.OneReader.LinkedBodies
import RegexRel.RustParserStream

namespace RegexRel.OneReader.Cursor
open LinkedBodies
open RegexRel.RustParserStream

def entry (e : Entry) : Val := .node "" [.nat e.offset, .char e.character]
def result : Option Entry → Val
  | none => .node "None" []
  | some e => .node "Some" [entry e]
def parser (str : String) (pos : Nat) (config : Val) : ParserState :=
  ⟨.str str, (charIndices str).map entry, pos, config⟩

theorem peek_model (str pos config) :
    (parser str pos config).peek = result (peek str pos) := by
  simp only [ParserState.peek, parser, List.getElem?_map, peek]
  cases (charIndices str)[pos]? <;> rfl

theorem bump_model (str pos config) :
    (parser str pos config).bump = parser str (bump str pos).2 config := by
  simp only [ParserState.bump,parser,List.getElem?_map,bump,peek]
  cases (charIndices str)[pos]? <;> rfl

theorem peek_linked {img : Array String} (ok : check img = true) (str pos config) (s : Store)
    (held : s 6 = (parser str pos config).encoded)
    (len : (charIndices str).length < 2 ^ 64) (fits : pos < 2 ^ 64) :
    runPeek img s = some (result (peek str pos),s) := by
  rw [LinkedBodies.peek_exact ok _ _ held (by simpa [parser] using len) fits, peek_model]

theorem bump_linked {img : Array String} (ok : check img = true) (str pos config) (s : Store)
    (held : s 6 = (parser str pos config).encoded)
    (len : (charIndices str).length < 2 ^ 64) (fits : pos < 2 ^ 64) :
    runBump img s = some (result (bump str pos).1,
      s.set 6 (parser str (bump str pos).2 config).encoded) := by
  rw [LinkedBodies.bump_exact ok _ _ held (by simpa [parser] using len) fits, bump_model, peek_model]
  unfold bump
  cases peek str pos <;> rfl
end RegexRel.OneReader.Cursor
