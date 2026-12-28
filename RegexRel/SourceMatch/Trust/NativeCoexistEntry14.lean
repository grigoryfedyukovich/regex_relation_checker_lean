module

public import RegexRel.SourceMatch.Trust.NativeCoexistCursor14
public import RegexRel.SourceMatch.Trust.NativeReceiverInitRoot14

/-! Build the shared receiver and vector prefix conditions from the
public entry's constructive layout. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistCursor14

open NativeCoexist14 (Lower LayoutFits)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)

/-- The constructed layout fits the protected prefix independently of the
current cursor index. -/
theorem initial_fit (asciiTag unicodeTag : MirIntervalBytes14.Byte) (s : Cursor Policy)
    (stream : MirCursorModel14.Related s) :
    LayoutFits (NativeReceiverInit14.limit s.input) NativeReceiverInit14.base
      (NativeReceiverInit14.layout asciiTag unicodeTag) (NativeReceiverInit14.targets s.input) s := by
  have len : s.entries.length = (RustParserStream.charIndices s.input).length :=
    congrArg List.length stream
  constructor
  all_goals simp only [NativeReceiverInit14.layout,NativeReceiverInit14.targets,NativeReceiverInit14.limit,
    NativeReceiverInit14.base,NativeReceiverBytesLayout14.utf8_size]
  all_goals try (intro i before)
  all_goals omega

theorem root_lower (bytes : MirIntervalBytes14.Heap) (input : String) :
    Lower (NativeReceiverInit14.limit input) (NativeReceiverInitRoot14.arena bytes input).u.owners := by
  intro p r impossible
  simp [NativeReceiverInitRoot14.arena,NativeRootArena14.initial,NativeNormalize14.registered,
    NativeLoan14.locate] at impossible

end RegexRel.SourceMatch.Trust.NativeCoexistCursor14
