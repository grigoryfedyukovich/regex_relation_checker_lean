import RegexRel.OneReader.GroupSccNextCollectors
import RegexRel.OneReader.GroupSccNextRepeatActual
import RegexRel.RustParserSound

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RustAstAdapter (Expr)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed Sequence stopsConcat concatNode)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- A single iteration of the pre-existing independent concatenation model:
the (smaller layer) atom followed by old repeatAt. -/
def layerRepeat (policy : Policy) (input : String) (fuel pos : Nat) : ParserSites.Result (Expr × Nat) := do
  let x ← (ParserSites.layer policy input fuel).leaf pos
  ParserSites.repeatAt policy input x.expr x.next

theorem catLayer_succ (policy : Policy) (input : String) (fuel pos : Nat) :
    (ParserSites.layer policy input (fuel+1)).cat pos =
      (if stopsConcat input pos then .ok ⟨[],pos⟩
      else do
        let (body,next) ← layerRepeat policy input fuel pos
        let tail ← (ParserSites.layer policy input fuel).cat next
        pure ⟨body::tail.expressions,tail.next⟩) := by
  rw [ParserSites.layer]
  change ParserSites.concatStep policy input (ParserSites.layer policy input fuel).leaf
    (ParserSites.layer policy input fuel).cat pos = _
  unfold ParserSites.concatStep layerRepeat
  split
  · rfl
  · cases h : (ParserSites.layer policy input fuel).leaf pos with
    | error e => rfl
    | ok v => cases h' : ParserSites.repeatAt policy input v.expr v.next <;> rfl

/-- A successful direct model repeat consumes at least one scalar and ends
at exactly the returned span boundary. This derives, rather than assumes,
the span condition and sufficient-fuel decrease for every collector loop. -/
theorem layerRepeat_progress (policy : Policy) (input : String) (fuel pos : Nat) (out : Expr) (next : Nat)
    (ran : layerRepeat policy input fuel pos = .ok (out,next)) :
    pos < next ∧ next ≤ input.toList.length ∧ out.span = sourceSpan input pos next := by
  unfold layerRepeat at ran
  cases atom : (ParserSites.layer policy input fuel).leaf pos with
  | error e => simp [atom,bind,Except.bind] at ran
  | ok x =>
    simp only [atom,bind,Except.bind] at ran
    have atomModel : RustParserRecursive.atom policy input fuel pos = .ok x := by
      rw [←(ParserSites.layer_eq policy input fuel).1 pos,atom]
      rfl
    obtain ⟨advance,room⟩ := (RustParserRecursive.phases_progress policy input fuel).1 pos x atomModel
    have spanEq := ((RustParserSound.phases_spanned policy input fuel).1 pos x atomModel).1
    have repeatModel : RustParserRepeat.parseRepeat policy input x.expr x.next = .ok (out,next) := by
      rw [←ParserSites.repeat_eq policy input x.expr x.next,ran]; rfl
    rcases RustParserRepeat.parse_repeat_contract _ _ _ _ _ _ repeatModel with plain | counted
    · obtain ⟨_,rfl,rfl⟩ := plain
      exact ⟨advance,room,spanEq⟩
    · obtain ⟨b,quant,_,rfl,rfl,_,_,_⟩ := counted
      obtain ⟨advanced,within⟩ := RustParserRepeat.quantifier_progress policy input x.next b quant
      refine ⟨by omega,within,?_⟩
      change (⟨x.expr.span.start,currentOffset input b.next⟩ : RustAstAdapter.Span) = sourceSpan input pos b.next
      rw [spanEq]; rfl

theorem concatBoundaryLook (input : String) (pos : Nat) (stop : stopsConcat input pos = true) :
    ∃ b : ConcatBoundary, Cursor.result (peek input pos) = b.encoded := by
  cases h : peek input pos with
  | none => exact ⟨.eof,rfl⟩
  | some e =>
    by_cases close : e.character = ')'
    · refine ⟨.close e.offset,?_⟩; cases e; simp_all [Cursor.result,Cursor.entry,option,ConcatBoundary.encoded,closingLook]
    by_cases bar : e.character = '|'
    · refine ⟨.bar e.offset,?_⟩; cases e; simp_all [Cursor.result,Cursor.entry,option,ConcatBoundary.encoded]
    unfold stopsConcat RustParserRecursive.nextChar at stop
    simp only [h,Option.map_some] at stop
    split at stop <;> simp_all

theorem concatNonBoundaryLook (input : String) (pos : Nat) (stop : stopsConcat input pos = false) :
    ∃ e : Entry, peek input pos = some e ∧ 41 ≠ e.character.toNat ∧ 124 ≠ e.character.toNat := by
  cases h : peek input pos with
  | none => simp [stopsConcat,RustParserRecursive.nextChar,h] at stop
  | some e =>
    have close : e.character ≠ ')' := by
      intro eq; simp [stopsConcat,RustParserRecursive.nextChar,h,eq] at stop
    have bar : e.character ≠ '|' := by
      intro eq; simp [stopsConcat,RustParserRecursive.nextChar,h,eq] at stop
    refine ⟨e,rfl,?_,?_⟩
    · intro eq; apply close; exact Char.toNat_inj.mp eq.symm
    · intro eq; apply bar; exact Char.toNat_inj.mp eq.symm

/-- Only direct callee model results, at each model layer where enough
fuel remains. No concat/alternative result is mentioned here. -/
def RepeatLayerRefines (invoke : Invoke) (policy : Policy) (input : String) (config : Val) : Prop :=
  ∀ fuel pos, pos ≤ input.toList.length → 6*(input.toList.length-pos)+3 ≤ fuel →
    stopsConcat input pos = false →
      match layerRepeat policy input fuel pos with
      | .ok (body,next) => invoke .repeat (Owner input pos config) =
          some (.node "Ok" [modelValue body],Owner input next config)
      | .error f => ∃ final, invoke .repeat (Owner input pos config) =
          some (.node "Err" [Brace.rawError f.report],final)

def ConcatLayerTrace (invoke : Invoke) (input : String) (config : Val) (pos : Nat)
    (ran : ParserSites.Result Sequence) : Prop :=
  match ran with
  | .ok seq =>
    PieceTrace invoke (Owner input pos config) (Owner input seq.next config) (seq.expressions.map modelPiece) ∧
    (∀ e, seq.expressions.getLast? = some e → e.span.stop = currentOffset input seq.next) ∧
    (seq.expressions = [] → seq.next = pos)
  | .error f => ∃ final, PieceErrorTrace invoke (Owner input pos config) final (Brace.rawError f.report)

/-- Build the actual collector call trace *from* the independent
ParserSites.layer.cat evaluation. No supplied PieceTrace or last-span
hypothesis is needed. Induction decreases the independent fuel and each
successful iteration consumes a scalar. Handles every success/error. -/
theorem concatLayer_trace (invoke : Invoke) (policy : Policy) (input : String) (config : Val)
    (repRef : RepeatLayerRefines invoke policy input config)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (inside : pos ≤ input.toList.length) (enough : 6*(input.toList.length-pos)+4 ≤ fuel) :
    ConcatLayerTrace invoke input config pos ((ParserSites.layer policy input fuel).cat pos) := by
  induction fuel generalizing pos with
  | zero => omega
  | succ n ih =>
    rw [catLayer_succ]
    by_cases stop : stopsConcat input pos = true
    · obtain ⟨b,boundary⟩ := concatBoundaryLook input pos stop
      have pe := (cursor pos inside).1
      rw [boundary] at pe
      simp only [stop,ite_true,ConcatLayerTrace,List.map_nil]
      exact ⟨PieceTrace.stop _ _ pe,by simp,by simp⟩
    · have ns : stopsConcat input pos = false := by cases h : stopsConcat input pos <;> simp_all
      obtain ⟨e,look,notClose,notBar⟩ := concatNonBoundaryLook input pos ns
      have pe := (cursor pos inside).1
      rw [look] at pe
      have child := repRef n pos inside (by omega) ns
      simp only [ns,Bool.false_eq_true,ite_false]
      cases one : layerRepeat policy input n pos with
      | error fault =>
        simp only [one] at child
        obtain ⟨final,call⟩ := child
        simp only [bind,Except.bind,one,ConcatLayerTrace]
        exact ⟨final,PieceErrorTrace.error e.offset e.character pe notClose notBar call⟩
      | ok pair =>
        rcases pair with ⟨body,next⟩
        simp only [one] at child
        obtain ⟨advance,safe,spanEq⟩ := layerRepeat_progress policy input n pos body next one
        have tail := ih next safe (by omega)
        cases rest : (ParserSites.layer policy input n).cat next with
        | error fault =>
          rw [rest] at tail
          obtain ⟨final,trace⟩ := tail
          simp only [one,bind,Except.bind,rest,ConcatLayerTrace]
          exact ⟨final,PieceErrorTrace.more (modelPiece body) e.offset e.character pe notClose notBar child trace⟩
        | ok seq =>
          rw [rest] at tail
          obtain ⟨trace,last,empty⟩ := tail
          simp only [one,bind,Except.bind,rest,pure,Except.pure,ConcatLayerTrace,List.map_cons]
          refine ⟨PieceTrace.more (modelPiece body) e.offset e.character pe notClose notBar child trace,?_,by simp⟩
          intro part getLast
          cases h : seq.expressions with
          | nil =>
            simp [h] at getLast
            subst part
            rw [empty h,spanEq]; rfl
          | cons a as =>
            exact last part (by simpa only [h,List.getLast?_cons_cons] using getLast)

def ConcatModelReturn (input : String) (config : Val) (pos : Nat)
    (ran : ParserSites.Result Sequence) (t : Store) : Prop :=
  match ran with
  | .ok seq => t 0 = .node "Ok" [modelValue (concatNode input pos seq.next seq.expressions)] ∧
      t parserOwner = Owner input seq.next config
  | .error f => t 0 = .node "Err" [Brace.rawError f.report] ∧ t 4 = .released ∧ t 35 = .bool false

/-- Whole actual pinned concat row 54411, related directly to the existing
model layer.cat. The only first-party parser premise is the direct repeat
callback contract; complete success/error loops, return representation,
cursor on success, and error ownership/drop facts are proved here. -/
theorem concatLayer_returns (invoke : Invoke) (policy : Policy) (input : String) (config : Val)
    (repRef : RepeatLayerRefines invoke policy input config)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (inside : pos ≤ input.toList.length) (enough : 6*(input.toList.length-pos)+4 ≤ fuel)
    (offsetCall : invoke .offset (Owner input pos config) = some (.nat (currentOffset input pos),Owner input pos config)) :
    Returns (world fixed {} invoke) code54411 0 (frame (Owner input pos config))
      (ConcatModelReturn input config pos ((ParserSites.layer policy input fuel).cat pos)) := by
  have trace := concatLayer_trace invoke policy input config repRef cursor fuel pos inside enough
  cases h : (ParserSites.layer policy input fuel).cat pos with
  | error f =>
    rw [h] at trace
    obtain ⟨final,tr⟩ := trace
    exact groupWeaken (concatErrorReturns invoke _ _ _ _ offsetCall tr)
      (fun t post => ⟨post.1,post.2.2.1,post.2.2.2⟩)
  | ok seq =>
    rw [h] at trace
    obtain ⟨tr,last,_⟩ := trace
    exact concatModelReturns invoke input config pos seq.next seq.expressions offsetCall tr last

def checkedConcatWithInvoke (img : Array String) (invoke : Invoke) (blocks : Nat) (owner : Val) : Option (Val × Val) := do
  guard (checkFixed img)
  let g ← ParserGroupCode.concatBody.lower
  let t ← run (world fixed {} invoke) g blocks 0 (frame owner)
  return (t 0,t parserOwner)

/-- Capture-gated linker form; a wrong image or insufficient local fuel
refuses instead of producing the model answer by substitution. -/
theorem concatLayer_checked {img : Array String} (gate : checkFixed img = true)
    (invoke : Invoke) (policy : Policy) (input : String) (config : Val)
    (repRef : RepeatLayerRefines invoke policy input config)
    (cursor : RepeatCursorActual input config invoke)
    (fuel pos : Nat) (inside : pos ≤ input.toList.length) (enough : 6*(input.toList.length-pos)+4 ≤ fuel)
    (offsetCall : invoke .offset (Owner input pos config) = some (.nat (currentOffset input pos),Owner input pos config)) :
    ∃ blocks t, ConcatModelReturn input config pos ((ParserSites.layer policy input fuel).cat pos) t ∧
      ∀ extra, checkedConcatWithInvoke img invoke (blocks+extra) (Owner input pos config) = some (t 0,t parserOwner) := by
  obtain ⟨blocks,t,post,ran⟩ := concatLayer_returns invoke policy input config repRef cursor fuel pos inside enough offsetCall
  have lower := (Bool.and_eq_true_iff.mp gate).2
  simp only [exactLowering,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at lower
  exact ⟨blocks,t,post,fun extra => by simp [checkedConcatWithInvoke,gate,lower.2.1,ran extra]⟩

end RegexRel.OneReader.ParserGroup
