import RegexRel.OneReader.GroupSccNextConcatOwner
import RegexRel.OneReader.GroupSccNextAltModel

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RustAstAdapter (Expr)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed Sequence nextChar stopsConcat concatNode altNode)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def ConcatLayerBoundedFrom (invoke : Invoke) (policy : Policy) (input : String) (config : Val) (base : Nat) : Prop :=
  ∀ fuel pos, base ≤ pos → pos ≤ input.toList.length → 6*(input.toList.length-pos)+4 ≤ fuel →
    match (ParserSites.layer policy input fuel).cat pos with
    | .ok seq => invoke .concat (Owner input pos config) =
        some (.node "Ok" [modelValue (concatNode input pos seq.next seq.expressions)],Owner input seq.next config)
    | .error f => ∃ stop, stop ≤ input.toList.length ∧ invoke .concat (Owner input pos config) =
        some (.node "Err" [Brace.rawError f.report],Owner input stop config)

def BranchLayerBoundedTrace (invoke : Invoke) (input : String) (config : Val) (pos : Nat)
    (ran : ParserSites.Result Sequence) : Prop :=
  match ran with
  | .ok seq =>
    BranchTrace invoke (Owner input pos config) (Owner input seq.next config) (seq.expressions.map modelPiece) ∧
    (∀ e, seq.expressions.getLast? = some e → e.span.stop = currentOffset input seq.next) ∧
    (seq.expressions = [] → seq.next = pos)
  | .error f => ∃ stop, stop ≤ input.toList.length ∧ BranchErrorTrace invoke (Owner input pos config) (Owner input stop config) (Brace.rawError f.report)

/-- Complete model-to-actual branch loop trace, with no assumed trace or
span endpoint. Starting delimiter is proved by successful concat model. -/
theorem branchLayer_boundedTrace (invoke : Invoke) (policy : Policy) (input : String) (config : Val) (base : Nat)
    (catRef : ConcatLayerBoundedFrom invoke policy input config base)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (atBase : base ≤ pos) (inside : pos ≤ input.toList.length)
    (boundary : stopsConcat input pos = true) (enough : 6*(input.toList.length-pos)+4 ≤ fuel) :
    BranchLayerBoundedTrace invoke input config pos ((ParserSites.layer policy input fuel).branches pos) := by
  induction fuel generalizing pos with
  | zero => omega
  | succ n ih =>
    rw [branchLayer_succ]
    by_cases bar : nextChar input pos = some '|'
    · obtain ⟨off,look⟩ := layerBar input pos bar
      have movement := bump_success input pos ⟨off,'|'⟩ look
      have room : pos+1 ≤ input.toList.length := by omega
      have pe := (cursor pos inside).1
      rw [look] at pe
      have bu := (cursor pos inside).2
      rw [movement.1] at bu
      have child := catRef n (pos+1) (by omega) room (by omega)
      simp only [bar,ite_true]
      cases first : (ParserSites.layer policy input n).cat (pos+1) with
      | error f =>
        simp only [first] at child
        obtain ⟨stop,bounded,call⟩ := child
        simp only [first,bind,Except.bind,BranchLayerBoundedTrace]
        exact ⟨stop,bounded,BranchErrorTrace.error off pe bu call⟩
      | ok seq =>
        simp only [first] at child
        obtain ⟨moved,safe,stopped⟩ := catLayer_progress policy input n (pos+1) seq room first
        have spanEq := catLayer_modelSpan policy input n (pos+1) seq first
        have tail := ih seq.next (by omega) safe stopped (by omega)
        cases rest : (ParserSites.layer policy input n).branches seq.next with
        | error f =>
          rw [rest] at tail
          obtain ⟨stop,bounded,trace⟩ := tail
          simp only [first,bind,Except.bind,rest,BranchLayerBoundedTrace]
          exact ⟨stop,bounded,BranchErrorTrace.more (modelPiece (concatNode input (pos+1) seq.next seq.expressions)) off pe bu child trace⟩
        | ok later =>
          rw [rest] at tail
          obtain ⟨trace,last,empty⟩ := tail
          simp only [first,bind,Except.bind,rest,pure,Except.pure,BranchLayerBoundedTrace,List.map_cons]
          refine ⟨BranchTrace.more (modelPiece (concatNode input (pos+1) seq.next seq.expressions)) off pe bu child trace,?_,by simp⟩
          intro e eq
          cases h : later.expressions with
          | nil =>
            simp [h] at eq
            subst e
            rw [empty h,spanEq]; rfl
          | cons a as => exact last e (by simpa only [h,List.getLast?_cons_cons] using eq)
    · obtain ⟨close,look⟩ := branchStopLook input pos boundary bar
      have pe := (cursor pos inside).1
      rw [look] at pe
      simp only [bar,ite_false,BranchLayerBoundedTrace,List.map_nil]
      exact ⟨BranchTrace.stop _ close pe,by simp,by simp⟩

def AltBoundedReturn (input : String) (config : Val)
    (ran : ParserSites.Result Parsed) (t : Store) : Prop :=
  match ran with
  | .ok result => t 0 = .node "Ok" [modelValue result.expr] ∧ t parserOwner = Owner input result.next config ∧
        t allocation = .released
  | .error f => t 0 = .node "Err" [Brace.rawError f.report] ∧ t allocation = .released ∧ t 40 = .bool false ∧ BoundedOwner input config (t parserOwner)

/-- Whole actual compiled alt row versus independent ParserSites.layer.alt,
including first and later error paths, exact AST and success cursor, and
allocation state. Only direct concat-model callback and cursor facts remain. -/
theorem altLayer_boundedReturns (invoke : Invoke) (policy : Policy) (input : String) (config : Val) (base : Nat)
    (catRef : ConcatLayerBoundedFrom invoke policy input config base)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (atBase : base ≤ pos) (inside : pos ≤ input.toList.length) (enough : 6*(input.toList.length-pos)+5 ≤ fuel)
    (offsetCall : invoke .offset (Owner input pos config) = some (.nat (currentOffset input pos),Owner input pos config)) :
    Returns (world fixed {} invoke) code54102 0 (frame (Owner input pos config))
      (AltBoundedReturn input config ((ParserSites.layer policy input fuel).alt pos)) := by
  cases fuel with
  | zero => omega
  | succ n =>
    rw [altLayer_succ]
    have firstCall := catRef n pos atBase inside (by omega)
    cases first : (ParserSites.layer policy input n).cat pos with
    | error f =>
      rw [first] at firstCall
      obtain ⟨stop,bounded,call⟩ := firstCall
      simp only [first,bind,Except.bind,AltBoundedReturn]
      exact groupWeaken (altFirstError invoke _ _ _ _ offsetCall call) (fun t post => ⟨post.1,post.2.2.1,post.2.2.2,stop,bounded,post.2.1⟩)
    | ok seq =>
      rw [first] at firstCall
      obtain ⟨moved,safe,boundary⟩ := catLayer_progress policy input n pos seq inside first
      have firstSpan := catLayer_modelSpan policy input n pos seq first
      have tail := branchLayer_boundedTrace invoke policy input config base catRef cursor n seq.next (by omega) safe boundary (by omega)
      cases rest : (ParserSites.layer policy input n).branches seq.next with
      | error f =>
        rw [rest] at tail
        obtain ⟨stop,bounded,tr⟩ := tail
        simp only [first,bind,Except.bind,rest,AltBoundedReturn]
        exact groupWeaken (altLaterErrorReturns invoke _ _ _ _ _ (modelPiece (concatNode input pos seq.next seq.expressions)) offsetCall firstCall tr)
          (fun t post => ⟨post.1,post.2.2.1,post.2.2.2,stop,bounded,post.2.1⟩)
      | ok later =>
        rw [rest] at tail
        obtain ⟨tr,last,empty⟩ := tail
        simp only [first,bind,Except.bind,rest,pure,Except.pure,AltBoundedReturn]
        apply altModelReturns invoke input config pos seq.next later.next _ _ offsetCall firstCall tr
        intro e eq
        cases h : later.expressions with
        | nil =>
          simp [h] at eq
          subst e
          rw [empty h,firstSpan]; rfl
        | cons a as => exact last e (by simpa only [h,List.getLast?_cons_cons] using eq)

theorem altLayer_boundedChecked {img : Array String} (gate : checkFixed img = true)
    (invoke : Invoke) (policy : Policy) (input : String) (config : Val) (base : Nat)
    (catRef : ConcatLayerBoundedFrom invoke policy input config base)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (atBase : base ≤ pos) (inside : pos ≤ input.toList.length) (enough : 6*(input.toList.length-pos)+5 ≤ fuel)
    (offsetCall : invoke .offset (Owner input pos config) = some (.nat (currentOffset input pos),Owner input pos config)) :
    ∃ blocks t, AltBoundedReturn input config ((ParserSites.layer policy input fuel).alt pos) t ∧
      ∀ extra, checkedAltWithInvoke img invoke (blocks+extra) (Owner input pos config) = some (t 0,t parserOwner) := by
  obtain ⟨blocks,t,post,ran⟩ := altLayer_boundedReturns invoke policy input config base catRef cursor fuel pos atBase inside enough offsetCall
  have lower := (Bool.and_eq_true_iff.mp gate).2
  simp only [exactLowering,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at lower
  exact ⟨blocks,t,post,fun extra => by simp [checkedAltWithInvoke,gate,lower.1,ran extra]⟩

end RegexRel.OneReader.ParserGroup
