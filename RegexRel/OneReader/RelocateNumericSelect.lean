import RegexRel.OneReader.RelocateGroupTable
import RegexRel.OneReader.RelocateNumericCalls
import RegexRel.OneReader.RelocateConstructors

/-! A brace closure can itself call the direct byte-offset reader. Its
caller place is the selected callback rather than a direct parser body. -/
namespace RegexRel.OneReader.Relocate
open ClosedRegistry ClosedStack ClosedImage ClosedCallbacks ValueMemory RustParserStream
open ClosedRegistry.ParseFit (prepared_identity eval_selected_child)
open ParserGroup (Owner execute fixed)
set_option maxRecDepth 22000

theorem eval_plain_callback (live : Bool) (m : Setup) (parent : String) {name : String}
    (plain : plainCall name = true) {g : List Code} {arity : Nat}
    (ok : codeGate m.pin m.img name g arity = true) :
    ∃ k, 200 < k ∧ ∀ (depth : Nat) (vs : List Val) (s : Store), vs.length = arity →
      ((engine live m).eval (depth+1) (.callback parent)).call name vs s =
        (run ((engine live m).eval depth (.direct name)) g m.fuel 0 (enter k vs s)).bind (finish k) := by
  obtain ⟨b,_,select⟩ := codeGate_select ok
  refine ⟨width b,cast_private b,?_⟩
  intro depth vs s arityEq
  simp only [plainCall,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,bne_iff_ne] at plain
  obtain ⟨⟨⟨⟨⟨⟨⟨direct,noChild⟩,slot⟩,static⟩,tree⟩,quiet⟩,noBuilder⟩,noScalar⟩ := plain
  have free : Sync.available m.pin m.img name = true := by simp [Sync.available,slot]
  have chosen := select m.fuel vs s arityEq
  have ready := prepared_identity (pin := m.pin) (img := m.img) (f := makeFrame b g m.fuel vs s)
    static tree noBuilder
  have picked : m.pick (.callback parent) name vs s = some (makeFrame b g m.fuel vs s,.direct name) := by
    change m.standardPick (.callback parent) name vs s = _
    simp [Setup.standardPick,noChild,noScalar,chosen,Sync.prepare,free,ready,Place.journalOwner,Sync.observeFrame]
  have selected := (engine_pick live m (.callback parent) quiet vs s).trans picked
  exact eval_selected_child (engine live m) depth (.callback parent) name direct selected

/-- Reuse the opened byte-offset run from a callback place. This reader
only needs the parser borrow, even when the copied closure owner contains
an opaque configuration reference from its original caller. -/
theorem offset_eval_callback (live : Bool) {m : Setup} (parent : String) {depth d b : Nat}
    {input : String} (selected : groupGate m.pin m.img = true) (fuel : b ≤ m.fuel)
    (services : CursorServices (parserWorld live m depth .offset))
    (child : ∀ pos, pos ≤ input.toList.length → PeekOn (parserWorld live m depth .offset).call input pos)
    (old : ∀ pos, pos ≤ input.toList.length →
      execute fixed {} b d .offset (Owner input pos token) =
        some (.nat (currentOffset input pos),Owner input pos token)) :
    ∀ pos, pos ≤ input.toList.length → ∀ S c at_ d way,
      sub (S c) at_ = some (Owner input pos (.ref d way)) →
      ((engine live m).eval (depth+1) (.callback parent)).call (parserName .offset) [.ref c at_] S =
        some (.nat (currentOffset input pos),S) := by
  have code : codeGate m.pin m.img (parserName .offset) (fixed.main .offset) 1 = true :=
    List.all_eq_true.mp selected .offset (by decide)
  obtain ⟨k,room,call⟩ := eval_plain_callback live m parent (parser_plain .offset) code
  intro pos inside S c at_ d way held
  obtain ⟨more,extra⟩ := Nat.exists_eq_add_of_le fuel
  obtain ⟨Y,wrote,run⟩ := offset_installed room services (child pos inside) (old pos inside)
    more S c at_ d way held
  have equal : Y = S c := Option.some.inj (wrote.symm.trans (put_same held))
  rw [equal,set_current] at run
  rw [call depth _ _ rfl,extra]
  exact run

def SpanCallOn (call : Call) : Prop :=
  ∀ lo hi s, call "Span::new" [.nat lo,.nat hi] s = some (.node "Span" [.nat lo,.nat hi],s)

theorem span_eval_callback (live : Bool) {m : Setup} (parent : String) (depth : Nat)
    (image : constructorGate m.pin m.img = true) (fuel : 1 ≤ m.fuel) :
    SpanCallOn ((engine live m).eval (depth+1) (.callback parent)).call := by
  obtain ⟨k,room,call⟩ := eval_plain_callback live m parent (by decide : plainCall "Span::new" = true)
    (Bool.and_eq_true_iff.mp image).1
  intro lo hi s
  rw [call depth _ s rfl]
  exact span_frame room fuel _ _ _ _

end RegexRel.OneReader.Relocate
