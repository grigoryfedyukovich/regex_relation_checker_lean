import RegexRel.OneReader.CursorModel

/-! The iterator on the deployed parser constructor carries a byte
offset. A Vec collection advances it by UTF-8 widths. -/
namespace RegexRel.OneReader.ClosedRegistry.ParseFit
open RustParserStream

def collectName := "<CharIndices<'_> as Iterator>::collect::<Vec<(usize, char)>>"

def collectCharIndices (args : List Val) (s : Store) : Option (Val × Store) :=
  match args with
  | [.node "CharIndices" [.nat offset,.str text]] =>
    if offset + text.utf8ByteSize < 2^64 then
      some (.node "slice" ((charIndicesFrom offset text.toList).map Cursor.entry),s)
    else none
  | _ => none

theorem collect_fresh (text : String) (s : Store) (fits : text.utf8ByteSize < 2^64) :
    collectCharIndices [.node "CharIndices" [.nat 0,.str text]] s =
      some (.node "slice" ((charIndices text).map Cursor.entry),s) := by
  simp only [collectCharIndices,Nat.zero_add,ite_eq_left fits,charIndices]

theorem entry_at (text : String) (index : Nat) :
    ((charIndices text).map Cursor.entry)[index]? =
      text.toList[index]?.map (fun ch => Cursor.entry ⟨byteWidth (text.toList.take index),ch⟩) := by
  rw [List.getElem?_map]
  change (peek text index).map Cursor.entry = _
  rw [peek_exact,Option.map_map]
  rfl

theorem collect_two_byte (s : Store) :
    collectCharIndices [.node "CharIndices" [.nat 0,.str "éa"]] s =
      some (.node "slice" [.node "" [.nat 0,.char 'é'],.node "" [.nat 2,.char 'a']],s) := by
  rfl

end RegexRel.OneReader.ClosedRegistry.ParseFit
