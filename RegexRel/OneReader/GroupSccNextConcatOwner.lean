import RegexRel.OneReader.GroupSccNextRepeatOwner
namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RustAstAdapter (Expr)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed Sequence stopsConcat concatNode)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- Only direct callee model results, at each model layer where enough
fuel remains. No concat/alternative result is mentioned here. -/
def RepeatLayerBoundedFrom (invoke : Invoke) (policy : Policy) (input : String) (config : Val) (base : Nat) : Prop :=
  ∀ fuel pos, base ≤ pos → pos ≤ input.toList.length → 6*(input.toList.length-pos)+3 ≤ fuel →
    stopsConcat input pos = false →
      match layerRepeat policy input fuel pos with
      | .ok (body,next) => invoke .repeat (Owner input pos config) =
          some (.node "Ok" [modelValue body],Owner input next config)
      | .error f => ∃ stop, stop ≤ input.toList.length ∧ invoke .repeat (Owner input pos config) =
          some (.node "Err" [Brace.rawError f.report],Owner input stop config)

def ConcatLayerBoundedTrace (invoke : Invoke) (input : String) (config : Val) (pos : Nat)
    (ran : ParserSites.Result Sequence) : Prop :=
  match ran with
  | .ok seq =>
    PieceTrace invoke (Owner input pos config) (Owner input seq.next config) (seq.expressions.map modelPiece) ∧
    (∀ e, seq.expressions.getLast? = some e → e.span.stop = currentOffset input seq.next) ∧
    (seq.expressions = [] → seq.next = pos)
  | .error f => ∃ stop, stop ≤ input.toList.length ∧ PieceErrorTrace invoke (Owner input pos config) (Owner input stop config) (Brace.rawError f.report)

/-- Build the actual collector call trace *from* the independent
ParserSites.layer.cat evaluation. No supplied PieceTrace or last-span
hypothesis is needed. Induction decreases the independent fuel and each
successful iteration consumes a scalar. Handles every success/error. -/
theorem concatLayer_boundedTrace (invoke : Invoke) (policy : Policy) (input : String) (config : Val) (base : Nat)
    (repRef : RepeatLayerBoundedFrom invoke policy input config base)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (atBase : base ≤ pos) (inside : pos ≤ input.toList.length) (enough : 6*(input.toList.length-pos)+4 ≤ fuel) :
    ConcatLayerBoundedTrace invoke input config pos ((ParserSites.layer policy input fuel).cat pos) := by
  induction fuel generalizing pos with
  | zero => omega
  | succ n ih =>
    rw [catLayer_succ]
    by_cases stop : stopsConcat input pos = true
    · obtain ⟨b,boundary⟩ := concatBoundaryLook input pos stop
      have pe := (cursor pos inside).1
      rw [boundary] at pe
      simp only [stop,ite_true,ConcatLayerBoundedTrace,List.map_nil]
      exact ⟨PieceTrace.stop _ _ pe,by simp,by simp⟩
    · have ns : stopsConcat input pos = false := by cases h : stopsConcat input pos <;> simp_all
      obtain ⟨e,look,notClose,notBar⟩ := concatNonBoundaryLook input pos ns
      have pe := (cursor pos inside).1
      rw [look] at pe
      have child := repRef n pos atBase inside (by omega) ns
      simp only [ns,Bool.false_eq_true,ite_false]
      cases one : layerRepeat policy input n pos with
      | error fault =>
        simp only [one] at child
        obtain ⟨stop,bounded,call⟩ := child
        simp only [bind,Except.bind,one,ConcatLayerBoundedTrace]
        exact ⟨stop,bounded,PieceErrorTrace.error e.offset e.character pe notClose notBar call⟩
      | ok pair =>
        rcases pair with ⟨body,next⟩
        simp only [one] at child
        obtain ⟨advance,safe,spanEq⟩ := layerRepeat_progress policy input n pos body next one
        have tail := ih next (by omega) safe (by omega)
        cases rest : (ParserSites.layer policy input n).cat next with
        | error fault =>
          rw [rest] at tail
          obtain ⟨stop,bounded,trace⟩ := tail
          simp only [one,bind,Except.bind,rest,ConcatLayerBoundedTrace]
          exact ⟨stop,bounded,PieceErrorTrace.more (modelPiece body) e.offset e.character pe notClose notBar child trace⟩
        | ok seq =>
          rw [rest] at tail
          obtain ⟨trace,last,empty⟩ := tail
          simp only [one,bind,Except.bind,rest,pure,Except.pure,ConcatLayerBoundedTrace,List.map_cons]
          refine ⟨PieceTrace.more (modelPiece body) e.offset e.character pe notClose notBar child trace,?_,by simp⟩
          intro part getLast
          cases h : seq.expressions with
          | nil =>
            simp [h] at getLast
            subst part
            rw [empty h,spanEq]; rfl
          | cons a as =>
            exact last part (by simpa only [h,List.getLast?_cons_cons] using getLast)

def ConcatBoundedReturn (input : String) (config : Val) (pos : Nat)
    (ran : ParserSites.Result Sequence) (t : Store) : Prop :=
  match ran with
  | .ok seq => t 0 = .node "Ok" [modelValue (concatNode input pos seq.next seq.expressions)] ∧
      t parserOwner = Owner input seq.next config
  | .error f => t 0 = .node "Err" [Brace.rawError f.report] ∧ t 4 = .released ∧ t 35 = .bool false ∧ BoundedOwner input config (t parserOwner)

/-- Whole actual pinned concat row 54411, related directly to the existing
model layer.cat. The only first-party parser premise is the direct repeat
callback contract; complete success/error loops, return representation,
cursor on success, and error ownership/drop facts are proved here. -/
theorem concatLayer_boundedReturns (invoke : Invoke) (policy : Policy) (input : String) (config : Val) (base : Nat)
    (repRef : RepeatLayerBoundedFrom invoke policy input config base)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (atBase : base ≤ pos) (inside : pos ≤ input.toList.length) (enough : 6*(input.toList.length-pos)+4 ≤ fuel)
    (offsetCall : invoke .offset (Owner input pos config) = some (.nat (currentOffset input pos),Owner input pos config)) :
    Returns (world fixed {} invoke) code54411 0 (frame (Owner input pos config))
      (ConcatBoundedReturn input config pos ((ParserSites.layer policy input fuel).cat pos)) := by
  have trace := concatLayer_boundedTrace invoke policy input config base repRef cursor fuel pos atBase inside enough
  cases h : (ParserSites.layer policy input fuel).cat pos with
  | error f =>
    rw [h] at trace
    obtain ⟨stop,bounded,tr⟩ := trace
    exact groupWeaken (concatErrorReturns invoke _ _ _ _ offsetCall tr)
      (fun t post => ⟨post.1,post.2.2.1,post.2.2.2,stop,bounded,post.2.1⟩)
  | ok seq =>
    rw [h] at trace
    obtain ⟨tr,last,_⟩ := trace
    exact concatModelReturns invoke input config pos seq.next seq.expressions offsetCall tr last

/-- Capture-gated linker form; a wrong image or insufficient local fuel
refuses instead of producing the model answer by substitution. -/
theorem concatLayer_boundedChecked {img : Array String} (gate : checkFixed img = true)
    (invoke : Invoke) (policy : Policy) (input : String) (config : Val) (base : Nat)
    (repRef : RepeatLayerBoundedFrom invoke policy input config base)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (atBase : base ≤ pos) (inside : pos ≤ input.toList.length) (enough : 6*(input.toList.length-pos)+4 ≤ fuel)
    (offsetCall : invoke .offset (Owner input pos config) = some (.nat (currentOffset input pos),Owner input pos config)) :
    ∃ blocks t, ConcatBoundedReturn input config pos ((ParserSites.layer policy input fuel).cat pos) t ∧
      ∀ extra, checkedConcatWithInvoke img invoke (blocks+extra) (Owner input pos config) = some (t 0,t parserOwner) := by
  obtain ⟨blocks,t,post,ran⟩ := concatLayer_boundedReturns invoke policy input config base repRef cursor fuel pos atBase inside enough offsetCall
  have lower := (Bool.and_eq_true_iff.mp gate).2
  simp only [exactLowering,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at lower
  exact ⟨blocks,t,post,fun extra => by simp [checkedConcatWithInvoke,gate,lower.2.1,ran extra]⟩

end RegexRel.OneReader.ParserGroup
