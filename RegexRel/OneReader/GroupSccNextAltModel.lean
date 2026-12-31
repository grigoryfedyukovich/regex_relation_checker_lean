import RegexRel.OneReader.GroupSccNextConcatModel

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RustAstAdapter (Expr)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed Sequence nextChar stopsConcat concatNode altNode)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- Independent concat sequence boundaries, including the singleton-elided
node: no compiled collector result is used to establish its span. -/
theorem catLayer_extents (policy : Policy) (input : String) (fuel pos : Nat) (seq : Sequence)
    (ran : (ParserSites.layer policy input fuel).cat pos = .ok seq) :
    (seq.expressions = [] → seq.next = pos) ∧
    (∀ e, seq.expressions.head? = some e → e.span.start = currentOffset input pos) ∧
    (∀ e, seq.expressions.getLast? = some e → e.span.stop = currentOffset input seq.next) := by
  induction fuel generalizing pos seq with
  | zero => simp [ParserSites.layer] at ran
  | succ n ih =>
    rw [catLayer_succ] at ran
    by_cases stop : stopsConcat input pos = true
    · simp [stop] at ran
      subst seq
      simp
    · have ns : stopsConcat input pos = false := by cases h : stopsConcat input pos <;> simp_all
      simp only [ns,Bool.false_eq_true,ite_false] at ran
      cases one : layerRepeat policy input n pos with
      | error f => simp [one,bind,Except.bind] at ran
      | ok pair =>
        rcases pair with ⟨body,next⟩
        simp only [one,bind,Except.bind] at ran
        have spanEq := (layerRepeat_progress policy input n pos body next one).2.2
        cases rest : (ParserSites.layer policy input n).cat next with
        | error f => simp [rest] at ran
        | ok tail =>
          simp [rest,pure,Except.pure] at ran
          subst seq
          obtain ⟨empty,first,last⟩ := ih next tail rest
          refine ⟨by simp,?_,?_⟩
          · intro e eq
            simp at eq
            subst e
            rw [spanEq]; rfl
          · intro e eq
            cases h : tail.expressions with
            | nil =>
              simp [h] at eq
              subst e
              rw [spanEq,empty h]; rfl
            | cons a as =>
              exact last e (by simpa only [h,List.getLast?_cons_cons] using eq)

theorem catLayer_modelSpan (policy : Policy) (input : String) (fuel pos : Nat) (seq : Sequence)
    (ran : (ParserSites.layer policy input fuel).cat pos = .ok seq) :
    (concatNode input pos seq.next seq.expressions).span = sourceSpan input pos seq.next := by
  obtain ⟨empty,first,last⟩ := catLayer_extents policy input fuel pos seq ran
  cases h : seq.expressions with
  | nil => rw [empty h]; rfl
  | cons e later =>
    cases later with
    | nil =>
      change e.span = sourceSpan input pos seq.next
      have a := first e (by simp [h])
      have b := last e (by simp [h])
      cases span : e.span with
      | mk st en => simp [span] at a b; simp [sourceSpan,span,a,b]
    | cons a as => rfl

theorem catLayer_progress (policy : Policy) (input : String) (fuel pos : Nat) (seq : Sequence)
    (inside : pos ≤ input.toList.length) (ran : (ParserSites.layer policy input fuel).cat pos = .ok seq) :
    pos ≤ seq.next ∧ seq.next ≤ input.toList.length ∧ stopsConcat input seq.next = true := by
  have model : RustParserRecursive.concatenating policy input fuel pos = .ok seq := by
    rw [←(ParserSites.layer_eq policy input fuel).2.1 pos,ran]; rfl
  exact (RustParserRecursive.phases_progress policy input fuel).2.1 pos seq inside model

/-- Only direct concat callback results from the independent layer,
not the final alternatives or alt result. -/
def ConcatLayerRefines (invoke : Invoke) (policy : Policy) (input : String) (config : Val) : Prop :=
  ∀ fuel pos, pos ≤ input.toList.length → 6*(input.toList.length-pos)+4 ≤ fuel →
    match (ParserSites.layer policy input fuel).cat pos with
    | .ok seq => invoke .concat (Owner input pos config) =
        some (.node "Ok" [modelValue (concatNode input pos seq.next seq.expressions)],Owner input seq.next config)
    | .error f => ∃ final, invoke .concat (Owner input pos config) =
        some (.node "Err" [Brace.rawError f.report],final)

theorem branchLayer_succ (policy : Policy) (input : String) (fuel pos : Nat) :
    (ParserSites.layer policy input (fuel+1)).branches pos =
      (if nextChar input pos = some '|' then do
        let first ← (ParserSites.layer policy input fuel).cat (pos+1)
        let tail ← (ParserSites.layer policy input fuel).branches first.next
        pure ⟨concatNode input (pos+1) first.next first.expressions::tail.expressions,tail.next⟩
      else .ok ⟨[],pos⟩) := by
  rw [ParserSites.layer]
  rfl

theorem layerBar (input : String) (pos : Nat) (bar : nextChar input pos = some '|') :
    ∃ off, peek input pos = some ⟨off,'|'⟩ := by
  obtain ⟨e,read,eq⟩ := Option.map_eq_some_iff.mp bar
  rcases e with ⟨off,c⟩
  change c = '|' at eq
  subst c
  exact ⟨off,read⟩

theorem branchStopLook (input : String) (pos : Nat)
    (boundary : stopsConcat input pos = true) (notBar : nextChar input pos ≠ some '|') :
    ∃ close : Option Nat, Cursor.result (peek input pos) = closingLook close := by
  cases read : peek input pos with
  | none => exact ⟨none,rfl⟩
  | some e =>
    by_cases close : e.character = ')'
    · refine ⟨some e.offset,?_⟩
      cases e
      simp_all [Cursor.result,Cursor.entry,option,closingLook]
    have bar : e.character ≠ '|' := by
      intro eq; apply notBar; simp [nextChar,read,eq]
    unfold stopsConcat nextChar at boundary
    simp only [read,Option.map_some] at boundary
    split at boundary <;> simp_all

def BranchLayerTrace (invoke : Invoke) (input : String) (config : Val) (pos : Nat)
    (ran : ParserSites.Result Sequence) : Prop :=
  match ran with
  | .ok seq =>
    BranchTrace invoke (Owner input pos config) (Owner input seq.next config) (seq.expressions.map modelPiece) ∧
    (∀ e, seq.expressions.getLast? = some e → e.span.stop = currentOffset input seq.next) ∧
    (seq.expressions = [] → seq.next = pos)
  | .error f => ∃ final, BranchErrorTrace invoke (Owner input pos config) final (Brace.rawError f.report)

/-- Complete model-to-actual branch loop trace, with no assumed trace or
span endpoint. Starting delimiter is proved by successful concat model. -/
theorem branchLayer_trace (invoke : Invoke) (policy : Policy) (input : String) (config : Val)
    (catRef : ConcatLayerRefines invoke policy input config)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (inside : pos ≤ input.toList.length)
    (boundary : stopsConcat input pos = true) (enough : 6*(input.toList.length-pos)+4 ≤ fuel) :
    BranchLayerTrace invoke input config pos ((ParserSites.layer policy input fuel).branches pos) := by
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
      have child := catRef n (pos+1) room (by omega)
      simp only [bar,ite_true]
      cases first : (ParserSites.layer policy input n).cat (pos+1) with
      | error f =>
        simp only [first] at child
        obtain ⟨final,call⟩ := child
        simp only [first,bind,Except.bind,BranchLayerTrace]
        exact ⟨final,BranchErrorTrace.error off pe bu call⟩
      | ok seq =>
        simp only [first] at child
        obtain ⟨moved,safe,stopped⟩ := catLayer_progress policy input n (pos+1) seq room first
        have spanEq := catLayer_modelSpan policy input n (pos+1) seq first
        have tail := ih seq.next safe stopped (by omega)
        cases rest : (ParserSites.layer policy input n).branches seq.next with
        | error f =>
          rw [rest] at tail
          obtain ⟨final,trace⟩ := tail
          simp only [first,bind,Except.bind,rest,BranchLayerTrace]
          exact ⟨final,BranchErrorTrace.more (modelPiece (concatNode input (pos+1) seq.next seq.expressions)) off pe bu child trace⟩
        | ok later =>
          rw [rest] at tail
          obtain ⟨trace,last,empty⟩ := tail
          simp only [first,bind,Except.bind,rest,pure,Except.pure,BranchLayerTrace,List.map_cons]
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
      simp only [bar,ite_false,BranchLayerTrace,List.map_nil]
      exact ⟨BranchTrace.stop _ close pe,by simp,by simp⟩

theorem altLayer_succ (policy : Policy) (input : String) (fuel pos : Nat) :
    (ParserSites.layer policy input (fuel+1)).alt pos =
      (do
        let first ← (ParserSites.layer policy input fuel).cat pos
        let tail ← (ParserSites.layer policy input fuel).branches first.next
        pure ⟨altNode input pos tail.next (concatNode input pos first.next first.expressions) tail.expressions,tail.next⟩) := by
  rw [ParserSites.layer]
  rfl

def AltModelReturn (input : String) (config : Val)
    (ran : ParserSites.Result Parsed) (t : Store) : Prop :=
  match ran with
  | .ok result => t 0 = .node "Ok" [modelValue result.expr] ∧ t parserOwner = Owner input result.next config ∧
        t allocation = .released
  | .error f => t 0 = .node "Err" [Brace.rawError f.report] ∧ t allocation = .released ∧ t 40 = .bool false

/-- Whole actual compiled alt row versus independent ParserSites.layer.alt,
including first and later error paths, exact AST and success cursor, and
allocation state. Only direct concat-model callback and cursor facts remain. -/
theorem altLayer_returns (invoke : Invoke) (policy : Policy) (input : String) (config : Val)
    (catRef : ConcatLayerRefines invoke policy input config)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (inside : pos ≤ input.toList.length) (enough : 6*(input.toList.length-pos)+5 ≤ fuel)
    (offsetCall : invoke .offset (Owner input pos config) = some (.nat (currentOffset input pos),Owner input pos config)) :
    Returns (world fixed {} invoke) code54102 0 (frame (Owner input pos config))
      (AltModelReturn input config ((ParserSites.layer policy input fuel).alt pos)) := by
  cases fuel with
  | zero => omega
  | succ n =>
    rw [altLayer_succ]
    have firstCall := catRef n pos inside (by omega)
    cases first : (ParserSites.layer policy input n).cat pos with
    | error f =>
      rw [first] at firstCall
      obtain ⟨final,call⟩ := firstCall
      simp only [first,bind,Except.bind,AltModelReturn]
      exact groupWeaken (altFirstError invoke _ _ _ _ offsetCall call) (fun t post => ⟨post.1,post.2.2⟩)
    | ok seq =>
      rw [first] at firstCall
      obtain ⟨moved,safe,boundary⟩ := catLayer_progress policy input n pos seq inside first
      have firstSpan := catLayer_modelSpan policy input n pos seq first
      have tail := branchLayer_trace invoke policy input config catRef cursor n seq.next safe boundary (by omega)
      cases rest : (ParserSites.layer policy input n).branches seq.next with
      | error f =>
        rw [rest] at tail
        obtain ⟨final,tr⟩ := tail
        simp only [first,bind,Except.bind,rest,AltModelReturn]
        exact groupWeaken (altLaterErrorReturns invoke _ _ _ _ _ (modelPiece (concatNode input pos seq.next seq.expressions)) offsetCall firstCall tr)
          (fun t post => ⟨post.1,post.2.2⟩)
      | ok later =>
        rw [rest] at tail
        obtain ⟨tr,last,empty⟩ := tail
        simp only [first,bind,Except.bind,rest,pure,Except.pure,AltModelReturn]
        apply altModelReturns invoke input config pos seq.next later.next _ _ offsetCall firstCall tr
        intro e eq
        cases h : later.expressions with
        | nil =>
          simp [h] at eq
          subst e
          rw [empty h,firstSpan]; rfl
        | cons a as => exact last e (by simpa only [h,List.getLast?_cons_cons] using eq)

def checkedAltWithInvoke (img : Array String) (invoke : Invoke) (blocks : Nat) (owner : Val) : Option (Val × Val) := do
  guard (checkFixed img)
  let g ← ParserGroupCode.altBody.lower
  let t ← run (world fixed {} invoke) g blocks 0 (frame owner)
  return (t 0,t parserOwner)

theorem altLayer_checked {img : Array String} (gate : checkFixed img = true)
    (invoke : Invoke) (policy : Policy) (input : String) (config : Val)
    (catRef : ConcatLayerRefines invoke policy input config)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (inside : pos ≤ input.toList.length) (enough : 6*(input.toList.length-pos)+5 ≤ fuel)
    (offsetCall : invoke .offset (Owner input pos config) = some (.nat (currentOffset input pos),Owner input pos config)) :
    ∃ blocks t, AltModelReturn input config ((ParserSites.layer policy input fuel).alt pos) t ∧
      ∀ extra, checkedAltWithInvoke img invoke (blocks+extra) (Owner input pos config) = some (t 0,t parserOwner) := by
  obtain ⟨blocks,t,post,ran⟩ := altLayer_returns invoke policy input config catRef cursor fuel pos inside enough offsetCall
  have lower := (Bool.and_eq_true_iff.mp gate).2
  simp only [exactLowering,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at lower
  exact ⟨blocks,t,post,fun extra => by simp [checkedAltWithInvoke,gate,lower.1,ran extra]⟩

end RegexRel.OneReader.ParserGroup
