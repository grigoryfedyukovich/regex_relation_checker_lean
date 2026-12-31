import RegexRel.OneReader.RelocateProjections
import RegexRel.OneReader.RelocateCursor
import RegexRel.OneReader.ParseFitWrappers

/-! The group interpreter's successful service calls are supplied either
by an external operation in the nested census, by a selected constructor,
or by a callback protocol. No direct answers are required of E3. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedRegistry ClosedCallbacks
open ParserGroup (fixed service optionRead)
open ClosedRegistry.ParseFit (eval_outside)
set_option maxRecDepth 30000
set_option maxHeartbeats 11000000

def parserWorld (live : Bool) (m : Setup) (d : Nat) (id : ParserGroup.Id) : World :=
  (engine live m).eval d (.direct (parserName id))

def groupLibraryGate (pin img : Array String) : Bool :=
  constructorGate pin img && projectionGate img

structure GroupE3 (e : Services) (id : ParserGroup.Id) : Prop where
  tags : e.tag (.direct (parserName id)) = ParserGroup.tags
  constants : ∀ n v, ParserGroup.constants {} n = some v →
    e.constant (.direct (parserName id)) n = some v
  external : ∀ n args s v t, nested.outside n = true →
    service fixed {} n args s = some (v,t) →
    (e.world (.direct (parserName id))).call n args s = some (v,t)

theorem group_base (live : Bool) (m : Setup) (id : ParserGroup.Id) :
    (engine live m).base (.direct (parserName id)) = m.services.world (.direct (parserName id)) := by
  cases live <;> cases id <;> rfl

private theorem end_map (live : Bool) (m : Setup) (d : Nat) (parent : String)
    {fn name : String} {g : List Code} {x v : Val} {s : Store}
    (which : (fn = "parse_alt" ∧ g = fixed.altEnd ∧
         name = "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>") ∨
      (fn = "parse_concat" ∧ g = fixed.concatEnd ∧
         name = "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>"))
    (image : projectionGate m.img = true)
    (read : optionRead g s x = some v) :
    ((engine live m).eval (d+1) (.direct parent)).call name [x,.node "ZeroSized" []] s = some (v,s) := by
  unfold optionRead at read
  split at read
  · cases read
    rcases which with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> rfl
  · rename_i entry
    obtain ⟨a,old,rfl⟩ := Option.map_eq_some_iff.mp read
    let closure : Val := .node "ZeroSized" []
    let invoke := (engine live m).invoke ((engine live m).eval d) (.direct parent)
    have wrap : ((engine live m).eval (d+1) (.direct parent)).call name [someVal entry,closure] s =
        (combinatorProgram 0 (parserClosure fn) .map s (someVal entry) closure).answer
          (fun _ => invoke) := by
      rcases which with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> rfl
    have done := end_invoke live m d parent s closure entry (fn := fn) image
      (which.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)) old
    refine wrap.trans ?_
    rw [mapSome_answer]
    simp only [invoke,done,Option.map_some]
    rfl
  · contradiction

theorem group_table (live : Bool) (m : Setup) (d : Nat) (id : ParserGroup.Id)
    (image : groupLibraryGate m.pin m.img = true) (fuel : 1 ≤ m.fuel)
    (e3 : GroupE3 m.services id)
    {n : String} {args : List Val} {s t : Store} {v : Val}
    (old : service fixed {} n args s = some (v,t)) :
    (parserWorld live m (d+1) id).call n args s = some (v,t) := by
  obtain ⟨ctor,proj⟩ := Bool.and_eq_true_iff.mp image
  by_cases outside : nested.outside n = true
  · unfold parserWorld
    rw [eval_outside _ _ _ _ outside,group_base]
    exact e3.external _ _ _ _ _ outside old
  unfold service at old
  split at old <;> try exact (outside (by decide)).elim
  case h_1 =>
    rw [span_leaf] at old
    cases old
    exact span_eval_on (live := live) (parser_ordinary id) ctor fuel d _ _ _
  case h_2 =>
    rw [expr_leaf] at old
    cases old
    exact expr_eval_on (live := live) (parser_ordinary id) ctor fuel d _ _ _
  case h_9 =>
    split at old
    · cases old
      rfl
    · rename_i entry
      obtain ⟨out,read,ret⟩ := Option.bind_eq_some_iff.mp old
      cases ret
      let closure : Val := .node "ZeroSized" []
      let invoke := (engine live m).invoke ((engine live m).eval d) (.direct (parserName id))
      have wrap : (parserWorld live m (d+1) id).call
          "std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>"
          [someVal entry,closure] s =
          (combinatorProgram 0 (parserClosure "current_offset") .map s
            (someVal entry) closure).answer (fun _ => invoke) := rfl
      have done := offset_invoke live m d (parserName id) s closure entry proj read
      refine wrap.trans ?_
      rw [mapSome_answer]
      simp only [invoke,done,Option.map_some]
      rfl
    · cases old
  case h_13 => cases old; rfl
  case h_27 =>
    obtain ⟨_,read,ret⟩ := Option.bind_eq_some_iff.mp old
    cases ret
    exact end_map live m d _ (fn := "parse_alt") (.inl ⟨rfl,rfl,rfl⟩) proj read
  case h_28 =>
    obtain ⟨_,read,ret⟩ := Option.bind_eq_some_iff.mp old
    cases ret
    exact end_map live m d _ (fn := "parse_concat") (.inr ⟨rfl,rfl,rfl⟩) proj read
  case h_32 => cases old

theorem group_services (live : Bool) {m : Setup} {id : ParserGroup.Id} (d : Nat)
    (image : groupLibraryGate m.pin m.img = true) (fuel : 1 ≤ m.fuel)
    (e3 : GroupE3 m.services id) :
    CursorServices (parserWorld live m (d+1) id) := by
  refine ⟨?_,?_,fun _ _ _ _ _ _ h => group_table live m d id image fuel e3 h⟩
  · change ((engine live m).base (.direct (parserName id))).tagNumber = _
    rw [group_base]
    exact e3.tags
  · change ∀ n v, _ → ((engine live m).base (.direct (parserName id))).const n = some v
    rw [group_base]
    exact e3.constants

#print axioms group_services
end RegexRel.OneReader.Relocate
