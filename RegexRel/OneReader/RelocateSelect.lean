import RegexRel.OneReader.LiveRelationMachine
import RegexRel.OneReader.ParseFitSelection
import RegexRel.OneReader.RelocateBorrowBodies

/-! Compare the installed typed code and arity with the old executable capture.
The check never executes a block or asks a service for an answer. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedImage ClosedStack ClosedRegistry ClosedCallbacks
open ClosedRegistry.ParseFit (prepared_identity eval_selected_child select_without_observers)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- Both parser routes use the same checked selection. Only the observed
route wraps direct picks and primitive operations. -/
def engine (live : Bool) (m : Setup) : ClosedRegistry.Machine ClosedRegistry.Place :=
  { m.machine with
    pick := if live then (LiveRelation.machine m).pick else m.machine.pick
    base := if live then (LiveRelation.machine m).base else m.machine.base }

theorem engine_pick (live : Bool) (m : Setup) (c : ClosedRegistry.Place) {n : String}
    (off : LiveRelationJournal.kind n = none) (vs : List Val) (s : Store) :
    (engine live m).pick c n vs s = m.machine.pick c n vs s := by
  cases live
  · rfl
  · exact LiveRelation.unobserved_pick off

theorem engine_direct (live : Bool) (m : Setup) {n : String}
    (off : LiveRelationJournal.kind n = none) :
    (engine live m).base (.direct n) = m.machine.base (.direct n) := by
  cases live
  · rfl
  · exact LiveRelation.unobserved_direct off

theorem engine_live (m : Setup) : engine true m = LiveRelation.machine m := rfl
theorem engine_base (m : Setup) : engine false m = m.machine := rfl

def codeGate (pin img : Array String) (name : String) (g : List Code) (arity : Nat) : Bool :=
  match directBody pin img name with
  | none => false
  | some b =>
    decide (selectedCode b = some g) &&
    parserTypedAuditGate b.capture img g && arguments b (List.replicate arity .released)

theorem codeGate_select {pin img : Array String} {name : String} {g : List Code} {arity : Nat}
    (ok : codeGate pin img name g arity = true) :
    ∃ b, directBody pin img name = some b ∧
      ∀ fuel vs s, List.length vs = arity →
        ClosedStack.select pin img fuel name vs s = some (makeFrame b g fuel vs s) := by
  unfold codeGate at ok
  split at ok
  · contradiction
  · rename_i b eq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨b,eq,?_⟩
    intro fuel vs s len
    apply select_present eq ok.1.1 ok.1.2 _ fuel s
    simpa only [arguments,List.length_replicate,len] using ok.2

def plainCall (n : String) : Bool :=
  nested.child n && !isChildName n && (Sync.firstSlot n).isNone &&
    (staticOwner n).isNone && !readsTree n && (LiveRelationJournal.kind n).isNone &&
    !builderAdaptName n && n != scalarCallName

def Ordinary (parent : String) : Prop :=
  (Place.direct parent).journalOwner = .other

theorem eval_plain_on (live : Bool) (m : Setup) {parent name : String} (caller : Ordinary parent)
    (plain : plainCall name = true) {g : List Code} {arity : Nat}
    (ok : codeGate m.pin m.img name g arity = true) :
    ∃ k, 200 < k ∧ ∀ (d : Nat) (vs : List Val) (s : Store), vs.length = arity →
      ((engine live m).eval (d+1) (.direct parent)).call name vs s =
        (run ((engine live m).eval d (.direct name)) g m.fuel 0 (enter k vs s)).bind (finish k) := by
  obtain ⟨b,_,select⟩ := codeGate_select ok
  refine ⟨width b,cast_private b,?_⟩
  intro d vs s arityEq
  simp only [plainCall,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,bne_iff_ne] at plain
  obtain ⟨⟨⟨⟨⟨⟨⟨direct,noChild⟩,slot⟩,static⟩,tree⟩,quiet⟩,noBuilder⟩,noScalar⟩ := plain
  have free : Sync.available m.pin m.img name = true := by simp [Sync.available,slot]
  have chosen := select_without_observers m parent noChild noScalar caller
    (select m.fuel vs s arityEq) free (prepared_identity static tree noBuilder)
  have picked := (engine_pick live m (.direct parent) quiet vs s).trans chosen
  exact eval_selected_child (engine live m) d (.direct parent) name direct picked

theorem eval_plain (m : Setup) {parent name : String} (caller : Ordinary parent)
    (plain : plainCall name = true) {g : List Code} {arity : Nat}
    (ok : codeGate m.pin m.img name g arity = true) :
    ∃ k, 200 < k ∧ ∀ (d : Nat) (vs : List Val) (s : Store), vs.length = arity →
      (m.machine.eval (d+1) (.direct parent)).call name vs s =
        (run (m.machine.eval d (.direct name)) g m.fuel 0 (enter k vs s)).bind (finish k) :=
  eval_plain_on false m caller plain ok

open ParserGroup (Id identify fixed Owner)

def parserName : Id → String
  | .alt => "Parser::<'_>::parse_alt"
  | .concat => "Parser::<'_>::parse_concat"
  | .repeat => "Parser::<'_>::parse_repeat"
  | .atom => "Parser::<'_>::parse_atom"
  | .offset => "Parser::<'_>::current_offset"
  | .peek => "Parser::<'_>::peek"
  | .bump => "Parser::<'_>::bump"

theorem identify_iff {n : String} {id : Id} : identify n = some id ↔ n = parserName id := by
  constructor
  · intro h
    unfold identify at h
    split at h <;> cases h <;> rfl
  · rintro rfl
    cases id <;> rfl

theorem parser_ordinary (id : Id) : Ordinary (parserName id) := by cases id <;> rfl

theorem parser_plain (id : Id) : plainCall (parserName id) = true := by
  cases id <;> decide

def groupGate (pin img : Array String) : Bool :=
  let ids : List Id := [.alt,.concat,.repeat,.atom,.offset,.peek,.bump]
  ids.all fun id => codeGate pin img (parserName id) (fixed.main id) 1

theorem eval_parser_on (live : Bool) {m : Setup} (image : groupGate m.pin m.img = true)
    {parent : String} (caller : Ordinary parent) (id : Id) :
    ∃ k, 200 < k ∧ ∀ d (ref : Val) (s : Store),
      ((engine live m).eval (d+1) (.direct parent)).call (parserName id) [ref] s =
        (run ((engine live m).eval d (.direct (parserName id))) (fixed.main id) m.fuel 0
          (enter k [ref] s)).bind (finish k) := by
  have gate : codeGate m.pin m.img (parserName id) (fixed.main id) 1 = true :=
    List.all_eq_true.mp image id (by cases id <;> simp)
  obtain ⟨k,room,call⟩ := eval_plain_on live m caller (parser_plain id) gate
  exact ⟨k,room,fun d ref s => call d [ref] s rfl⟩

theorem eval_parser {m : Setup} (image : groupGate m.pin m.img = true)
    {parent : String} (caller : Ordinary parent) (id : Id) :
    ∃ k, 200 < k ∧ ∀ d (ref : Val) (s : Store),
      (m.machine.eval (d+1) (.direct parent)).call (parserName id) [ref] s =
        (run (m.machine.eval d (.direct (parserName id))) (fixed.main id) m.fuel 0
          (enter k [ref] s)).bind (finish k) :=
  eval_parser_on false image caller id

#print axioms eval_parser
end RegexRel.OneReader.Relocate
