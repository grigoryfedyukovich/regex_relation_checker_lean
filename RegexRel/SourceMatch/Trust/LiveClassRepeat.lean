module

public import RegexRel.SourceMatch.Trust.JournalLayer
public import RegexRel.SourceMatch.Trust.ScopedLayer

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LiveClassRepeat

open ClassLiveReceipt (follow)
open Journal (Context Receipt)
open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirEndpoint (defaultAddress)
open NestedFrames (Attempt)
open ParserClassTimeline (Cut classCall)
open RustParserRecursive (Parsed)
variable {mir : String}

/-- Preserve the reservation path while taking the class return directly
from the scoped scanner. -/
def journalClass (parents : List Context) (i : Nat) (r : ClassLiveReceipt.Receipt α) : Receipt α :=
  ⟨r.admitted, r.output.mapError fun op => ⟨op, Journal.context op :: .member i :: parents⟩⟩

private theorem bind_prepend (paid : List Cut) (r : Receipt α) (k : α → Receipt β) :
    (r.prepend paid).bind k = (r.bind k).prepend paid := by
  rcases r with ⟨_, _ | _⟩ <;> simp [Receipt.prepend, Receipt.bind, List.append_assoc]

theorem bind_follow_class (parents : List Context) (i : Nat) (fails : Cut → Bool)
    (ops : List Cut) (out : α) (k : α → Receipt β) :
    (journalClass parents i (follow fails ops (.pure out))).bind k =
      Journal.walk fails (.member i :: parents) ops (fun _ => k out) := by
  induction ops with
  | nil =>
    simp [follow, Journal.walk, journalClass, ClassLiveReceipt.Receipt.pure,
      Receipt.bind, Receipt.prepend, Except.mapError]
  | cons cut rest ih =>
    rw [follow, ClassLiveReceipt.issue, Journal.walk, Journal.issue]
    split
    · rfl
    · change ((journalClass parents i (follow fails rest (.pure out))).prepend [cut]).bind k =
        (Journal.walk fails (.member i :: parents) rest (fun _ => k out)).prepend [cut]
      rw [bind_prepend, ih]

def atom (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat) : Receipt Attempt :=
  let child := ScopedClass.run c.toEnv c.program c.image.faults i
  (journalClass parents i child).bind fun out =>
    .pure (NestedFrames.classCall c.program c.image i out)

def referenceAtom (c : ScopedFrames.Context mir) (i : Nat) : Attempt :=
  NestedFrames.classCall c.program c.image i
    (LeafClassDiagnostics.run c.program c.image.faults c.im.base defaultAddress c.p c.s i)

theorem atom_exact (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat) :
    atom c parents i = JournalClass.enter c.toEnv parents i
      (fun _ => .pure (referenceAtom c i)) := by
  rw [atom, ScopedClass.run_exact c.toEnv c.decoded, JournalClass.enter]
  exact bind_follow_class _ _ _ _ _ _

theorem erase_atom (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat) :
    (atom c parents i).erase =
      follow c.fails (c.cost (classCall i)) (.pure (referenceAtom c i)) := by
  rw [atom_exact, JournalClass.enter, Journal.erase_walk, Receipt.erase_pure]

abbrev RepeatReturn := Option (Except FrontendError Parsed × ParserFrames.Event)

def afterBounds (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat)
    (base : Parsed) (fields : NativeQuantBounds.QuantifierSpan) : Receipt RepeatReturn :=
  match QuantFrames.readSuffix c.image c.s fields.bounds.next with
  | none => .pure none
  | some .clear =>
    JournalRepeat.box c.toEnv parents base fun owned =>
      .pure (do
        let tree ← NativeQuantSpan.transfer c.code owned fields
        QuantFrames.finish c.program i 57 [(82,.tree tree)] false)
  | some (.unsupported ch) =>
    .pure (QuantFrames.localFailure c.program c.image i 35 41 base
      (QuantFrames.unsupportedSuffix c.s.state.input fields.bounds.next ch))
  | some (.repeated ch) =>
    .pure (QuantFrames.localFailure c.program c.image i 52 65 base
      (QuantFrames.repeatedSuffix c.s.state.input fields.bounds.next ch))

def boundsCost (c : ScopedFrames.Context mir) (fields : NativeQuantBounds.QuantifierSpan) :
    List Cut :=
  match QuantFrames.readSuffix c.image c.s fields.bounds.next with
  | some .clear => [.parser ⟨.repeatBox,1⟩]
  | _ => []

theorem erase_afterBounds (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat)
    (base : Parsed) (fields : NativeQuantBounds.QuantifierSpan) :
    (afterBounds c parents i base fields).erase =
      follow c.fails (boundsCost c fields)
        (.pure (NativeQuantSpan.afterBounds c.code c.program c.image c.s i base fields)) := by
  unfold afterBounds boundsCost NativeQuantSpan.afterBounds
  cases read : QuantFrames.readSuffix c.image c.s fields.bounds.next with
  | none => rfl
  | some suffix =>
    cases suffix with
    | clear =>
      simp only [Bind.bind, Option.bind_some, JournalRepeat.box, Journal.issue,
        follow, ClassLiveReceipt.issue]
      split <;> rfl
    | unsupported _ => rfl
    | repeated _ => rfl

def runRepeat (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat)
    (answer : Except FrontendError Parsed) : Receipt RepeatReturn :=
  let q := c.image.base.number.grammar
  match answer with
  | .error e => .pure (QuantFrames.finish c.program i q.atom.one [(3,.broken e)] false)
  | .ok base =>
    if q.atom.zero == 4 then
      match NativeQuantBounds.read c.image c.p c.s base.next with
      | none => .pure none
      | some (.plain pc) => .pure (QuantFrames.finish c.program i pc [(2,.tree base)] true)
      | some (.bracedFailure pc error) =>
        .pure (QuantFrames.finish c.program i pc [(2,.tree base),(30,.broken error)] true)
      | some (.bounds fields) => afterBounds c parents i base fields
    else .pure none

def repeatCost (c : ScopedFrames.Context mir) (answer : Except FrontendError Parsed) :
    List Cut :=
  match answer with
  | .error _ => []
  | .ok base =>
    if c.image.base.number.grammar.atom.zero == 4 then
      match NativeQuantBounds.read c.image c.p c.s base.next with
      | some (.bounds fields) => boundsCost c fields
      | _ => []
    else []

theorem erase_runRepeat (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat)
    (answer : Except FrontendError Parsed) :
    (runRepeat c parents i answer).erase =
      follow c.fails (repeatCost c answer)
        (.pure (NativeQuantSpan.run c.code c.program c.image c.p c.s i answer)) := by
  cases answer with
  | error e => rfl
  | ok base =>
    by_cases edge : (c.image.base.number.grammar.atom.zero == 4) = true
    · simp only [runRepeat, repeatCost, NativeQuantSpan.run, edge, ite_true,
        guard, Pure.pure, Bind.bind, Option.bind_some]
      cases read : NativeQuantBounds.read c.image c.p c.s base.next with
      | none => rfl
      | some value =>
        cases value with
        | plain _ | bracedFailure _ _ => rfl
        | bounds fields => exact erase_afterBounds c parents i base fields
    · simp [runRepeat, repeatCost, NativeQuantSpan.run, edge, guard,
        Bind.bind, Option.bind_none, follow]
      rfl

def repeatValue (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat) :
    Attempt → Receipt Attempt
  | none => .pure none
  | some (answer,trace) =>
    (runRepeat c parents i answer).bind fun repeated =>
      .pure (repeated.map fun (out,event) => (out, trace.join ⟨[event],QuantFrames.localHistory event⟩))

def attemptCost (c : ScopedFrames.Context mir) : Attempt → List Cut
  | none => []
  | some (answer,_) => repeatCost c answer

theorem erase_repeatValue (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat)
    (out : Attempt) :
    (repeatValue c parents i out).erase =
      follow c.fails (attemptCost c out)
        (.pure (NativeQuantSpan.lift c.code c.program c.image c.p c.s i out)) := by
  rcases out with _ | ⟨answer,trace⟩
  · rfl
  · rw [repeatValue, Receipt.erase_bind, erase_runRepeat, ClassLiveReceipt.follow_bind]
    cases returned : NativeQuantSpan.run c.code c.program c.image c.p c.s i answer <;>
      simp only [NativeQuantSpan.lift, attemptCost, Bind.bind, Option.bind_some, returned] <;> rfl

def classAndRepeat (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat) :
    Receipt Attempt :=
  (atom c parents i).bind (repeatValue c parents i)

theorem erase_classAndRepeat (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat) :
    (classAndRepeat c parents i).erase =
      follow c.fails (c.cost (classCall i) ++ attemptCost c (referenceAtom c i))
        (.pure (NativeQuantSpan.lift c.code c.program c.image c.p c.s i (referenceAtom c i))) := by
  rw [classAndRepeat, Receipt.erase_bind, erase_atom, ClassLiveReceipt.follow_bind,
    ClassLiveReceipt.follow_append]
  change follow c.fails (c.cost (classCall i)) ((repeatValue c parents i (referenceAtom c i)).erase) = _
  rw [erase_repeatValue]

theorem class_refusal (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat) (op : Cut)
    (denied : (c.cost (classCall i)).find? c.fails = some op) :
    classAndRepeat c parents i =
      ⟨(c.cost (classCall i)).takeWhile (fun req => !c.fails req),
        .error ⟨op,Journal.context op :: .member i :: parents⟩⟩ := by
  have blocked := (ScopedClass.first_refusal c.toEnv c.decoded c.image.faults i denied).1
  unfold classAndRepeat atom
  rw [blocked]
  rfl

private theorem repeat_routine (c : ScopedFrames.Context mir) (i : Nat)
    (a b : Except FrontendError Parsed) (event : ParserFrames.Event)
    (ran : NativeQuantSpan.run c.code c.program c.image c.p c.s i a = some (b,event)) :
    event.routine = .repeat := by
  have finished {pc live owned}
      (result : QuantFrames.finish c.program i pc live owned = some (b,event)) :
      event.routine = .repeat := by
    unfold QuantFrames.finish at result
    obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp result
    obtain rfl := (Prod.mk.inj (Option.some.inj same)).2.symm
    rfl
  have failed {pc reg base fault}
      (result : QuantFrames.localFailure c.program c.image i pc reg base fault = some (b,event)) :
      event.routine = .repeat := by
    unfold QuantFrames.localFailure at result
    obtain ⟨_,_,returned⟩ := Option.bind_eq_some_iff.mp result
    exact finished returned
  cases a with
  | error _ => exact finished ran
  | ok base =>
    by_cases edge : (c.image.base.number.grammar.atom.zero == 4) = true
    · simp only [NativeQuantSpan.run, guard, edge, ite_true, Pure.pure,
        Bind.bind, Option.bind_some] at ran
      cases scanned : NativeQuantBounds.read c.image c.p c.s base.next with
      | none => simp [scanned] at ran
      | some value =>
        simp only [scanned, Option.bind_some] at ran
        cases value with
        | plain _ | bracedFailure _ _ => exact finished ran
        | bounds fields =>
          unfold NativeQuantSpan.afterBounds at ran
          cases look : QuantFrames.readSuffix c.image c.s fields.bounds.next with
          | none => simp [look, Bind.bind] at ran
          | some suffix =>
            simp only [look, Bind.bind, Option.bind_some] at ran
            cases suffix with
            | clear =>
              obtain ⟨_,_,returned⟩ := Option.bind_eq_some_iff.mp ran
              exact finished returned
            | unsupported _ | repeated _ => exact failed ran
    · simp [NativeQuantSpan.run, guard, edge, Bind.bind] at ran

/-- A completed class-based repetition carries one terminal class event,
at the original opener, through the atom and repeat return traces. -/
theorem class_once (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat)
    (opened : RustParserRecursive.nextChar c.s.state.input i = some '[')
    (out : Except FrontendError Parsed) (trace : NestedFrames.Trace)
    (returned : (classAndRepeat c parents i).output = .ok (some (out,trace))) :
    ∃ event, ClassLoopProgress.terminals trace = [event] ∧ event.pos = i := by
  cases lookup : (c.cost (classCall i)).find? c.fails with
  | some op => rw [class_refusal c parents i op lookup] at returned; contradiction
  | none =>
    obtain ⟨answer,classTrace,classEvent,classRan,one,_,position,_,_⟩ :=
      ScopedClass.admitted_returns c.toEnv c.decoded c.image.faults i opened lookup
    let atomTrace := classTrace.join ⟨[⟨.atom,i,16,[]⟩],[]⟩
    have terminal : ClassLoopProgress.terminals atomTrace = [classEvent] := by
      unfold atomTrace ClassLoopProgress.terminals NestedFrames.Trace.join
      rw [List.filter_append]
      have silent : ([⟨.atom,i,16,[]⟩] : List ParserFrames.Event).filter
          (fun e => e.routine == .characterClass && ClassFrames.exitSites.contains e.pc) = [] := by
        simp
      rw [silent,List.append_nil]
      exact one
    have pc : (LeafFrames.cursor c.image).lexical.parser.routes.atomReturn = 71 := by
      rw [(LeafFrames.cursor c.image).lexical.parser.expected]
      rfl
    have code := (ParserReleases.decode_exact c.decoded).1
    have atomRan : atom c parents i = ⟨c.cost (classCall i),.ok (some (answer,atomTrace))⟩ := by
      unfold atom
      rw [classRan]
      simp [journalClass, Receipt.bind, Receipt.pure, Receipt.prepend, Except.mapError, atomTrace,
        NestedFrames.classCall, NestedFrames.before, LeafFrames.record, code, pc, AtomFrames.direct_return,
        Bind.bind, Option.bind_some]
    rw [classAndRepeat, atomRan] at returned
    change (repeatValue c parents i (some (answer,atomTrace))).output = _ at returned
    have repeatRan :
        ((repeatValue c parents i (some (answer,atomTrace))).erase).output = .ok (some (out,trace)) := by
      rw [Receipt.erase, returned, Except.mapError]
    rw [erase_repeatValue, ClassLiveReceipt.follow_find] at repeatRan
    split at repeatRan
    · contradiction
    · change ClassLiveReceipt.Receipt.output
        (ClassLiveReceipt.Receipt.pure (NativeQuantSpan.lift c.code c.program c.image c.p c.s i
          (some (answer,atomTrace)))) = _ at repeatRan
      cases h : NativeQuantSpan.run c.code c.program c.image c.p c.s i answer with
      | none => simp [ClassLiveReceipt.Receipt.pure, NativeQuantSpan.lift, h, Bind.bind] at repeatRan
      | some pair =>
        obtain ⟨value,event⟩ := pair
        have isRepeat := repeat_routine c i answer value event h
        simp only [ClassLiveReceipt.Receipt.pure, NativeQuantSpan.lift, Bind.bind,
          Option.bind_some, h, Pure.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at repeatRan
        obtain ⟨_,rfl⟩ := repeatRan
        refine ⟨classEvent,?_,position⟩
        unfold ClassLoopProgress.terminals
        simp only [NestedFrames.Trace.join, List.filter_append]
        have silent : [event].filter
            (fun e => e.routine == .characterClass && ClassFrames.exitSites.contains e.pc) = [] := by
          simp [isRepeat]
        rw [silent,List.append_nil]
        exact terminal

end RegexRel.SourceMatch.Trust.LiveClassRepeat
