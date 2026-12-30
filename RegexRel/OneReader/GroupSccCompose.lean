import RegexRel.OneReader.GroupSccModel
import RegexRel.OneReader.ParserGroupRepeatPlain

/-! Unbounded-depth composition in the ordinary balanced-empty-group
fragment of the parser SCC. The predicate is relational on the typed
input cursor, so the proof covers arbitrary enclosing prefix/suffix,
configuration value, policy and nesting depth, within pinned word bounds.
Every recursive first-party parser call uses the same actual code interpreter.
This fragment is not a claim about arbitrary parser inputs. -/
namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RustParserRecursive (nextChar stopsConcat alternating concatenating alternatives
  concatNode altNode Parsed)
open RegexSourceLanguage (Policy)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem groupStopLook {input pos} (s : StopsGroup input pos) :
    ∃ close, Cursor.result (peek input pos) = closingLook close := by
  rcases s with none | ⟨off,h⟩
  · exact ⟨Option.none,by rw [none]; rfl⟩
  · exact ⟨some off,by rw [h]; rfl⟩

def GroupEventually (P : Invoke → Prop) : Prop :=
  ∃ d b, ∀ d' b', d ≤ d' → b ≤ b' → P (execute fixed {} b' d')

theorem groupEventuallyCall {id owner value next} (ran : HasRun id owner value next) :
    GroupEventually (fun invoke => invoke id owner = some (value,next)) := ran.at_least

theorem groupEventuallyAnd {P Q : Invoke → Prop}
    (h : GroupEventually P) (h' : GroupEventually Q) : GroupEventually (fun f => P f ∧ Q f) := by
  obtain ⟨d,b,hd⟩ := h
  obtain ⟨d',b',hd'⟩ := h'
  exact ⟨max d d',max b b',fun a c ha hc =>
    ⟨hd a c (le_trans (Nat.le_max_left _ _) ha) (le_trans (Nat.le_max_left _ _) hc),
     hd' a c (le_trans (Nat.le_max_right _ _) ha) (le_trans (Nat.le_max_right _ _) hc)⟩⟩

theorem groupCommon {P : Invoke → Prop} (e : GroupEventually P) :
    ∃ d b, P (execute fixed {} b d) := by
  obtain ⟨d,b,h⟩ := e
  exact ⟨d,b,h d b le_rfl le_rfl⟩

theorem groupWeaken {w g pc s} {P Q : Store → Prop} (h : Returns w g pc s P)
    (imp : ∀ t, P t → Q t) : Returns w g pc s Q := by
  obtain ⟨n,t,h,nrun⟩ := h
  exact ⟨n,t,imp t h,nrun⟩


end RegexRel.OneReader.ParserGroup
