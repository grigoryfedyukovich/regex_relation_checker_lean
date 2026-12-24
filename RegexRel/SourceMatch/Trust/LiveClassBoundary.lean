module
public import RegexRel.SourceMatch.Trust.LiveClassRepeat

/-! Complete journal equations for the reached character-class branch of
repetition. The reference cost is used only in the specification. The live
code passes the actual atom result to the quantifier continuation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.LiveClassRepeat

open Journal (Context Receipt)
open MatchRelA4Unsupported (FrontendError)
open NestedFrames (Attempt)
open ParserClassTimeline (Cut classCall)
open RustParserRecursive (Parsed)
variable {mir : String} (c : ScopedFrames.Context mir) (parents : List Context) (i : Nat)

theorem bounds_exact (base : Parsed) (fields : NativeQuantBounds.QuantifierSpan) :
    afterBounds c parents i base fields =
      Journal.walk c.fails parents (boundsCost c fields) fun _ =>
        .pure (NativeQuantSpan.afterBounds c.code c.program c.image c.s i base fields) := by
  unfold afterBounds boundsCost NativeQuantSpan.afterBounds
  cases read : QuantFrames.readSuffix c.image c.s fields.bounds.next with
  | none => rfl
  | some suffix =>
    cases suffix with
    | clear =>
      simp only [Bind.bind, Option.bind_some, JournalRepeat.box, Journal.walk, Journal.issue]
    | unsupported _ => rfl
    | repeated _ => rfl

theorem repeat_exact (answer : Except FrontendError Parsed) :
    runRepeat c parents i answer =
      Journal.walk c.fails parents (repeatCost c answer) fun _ =>
        .pure (NativeQuantSpan.run c.code c.program c.image c.p c.s i answer) := by
  cases answer with
  | error => rfl
  | ok base =>
    by_cases edge : (c.image.base.number.grammar.atom.zero == 4) = true
    · simp only [runRepeat, repeatCost, NativeQuantSpan.run, edge, ite_true,
        guard, Pure.pure, Bind.bind, Option.bind_some]
      cases read : NativeQuantBounds.read c.image c.p c.s base.next with
      | none => rfl
      | some value =>
        cases value with
        | plain _ | bracedFailure _ _ => rfl
        | bounds fields => exact bounds_exact c parents i base fields
    · simp [runRepeat, repeatCost, NativeQuantSpan.run, edge, guard,
        Bind.bind, Option.bind_none, Journal.walk]

theorem walk_bind (fails : Cut → Bool) (stack : List Context) (ops : List Cut)
    (x : α) (k : α → Receipt β) :
    (Journal.walk fails stack ops fun _ => Receipt.pure x).bind k =
      Journal.walk fails stack ops (fun _ => k x) := by
  cases h : ops.find? fails with
  | some op => rw [Journal.stopped _ _ _ _ h,Journal.stopped _ _ _ _ h]; rfl
  | none =>
    rw [Journal.admitted _ _ _ h,Journal.admitted _ _ _ h]
    simp [Receipt.bind,Receipt.prepend,Receipt.pure]

theorem value_exact (a : Attempt) :
    repeatValue c parents i a =
      Journal.walk c.fails parents (attemptCost c a) fun _ =>
        .pure (NativeQuantSpan.lift c.code c.program c.image c.p c.s i a) := by
  rcases a with _ | ⟨answer,trace⟩
  · rfl
  · rw [repeatValue, repeat_exact,walk_bind]
    cases returned : NativeQuantSpan.run c.code c.program c.image c.p c.s i answer <;>
      simp only [NativeQuantSpan.lift,attemptCost,Bind.bind,Option.bind_some,returned] <;> rfl

def requests (c : ScopedFrames.Context mir) (i : Nat) : List Cut :=
  c.cost (classCall i) ++ attemptCost c (referenceAtom c i)

theorem journal_exact :
    classAndRepeat c parents i =
      Journal.walk c.fails (.member i :: parents) (c.cost (classCall i)) fun _ =>
        Journal.walk c.fails parents (attemptCost c (referenceAtom c i)) fun _ =>
          .pure (NativeQuantSpan.lift c.code c.program c.image c.p c.s i (referenceAtom c i)) := by
  rw [classAndRepeat,atom_exact,JournalClass.enter,walk_bind,value_exact]

theorem repeat_refusal (op : Cut)
    (paid : (c.cost (classCall i)).find? c.fails = none)
    (denied : (attemptCost c (referenceAtom c i)).find? c.fails = some op) :
    classAndRepeat c parents i =
      ⟨c.cost (classCall i) ++ (attemptCost c (referenceAtom c i)).takeWhile (fun x => !c.fails x),
        .error ⟨op, Journal.context op :: parents⟩⟩ := by
  rw [journal_exact,Journal.admitted _ _ _ paid]
  simp only [Journal.stopped _ _ _ _ denied,Receipt.prepend]

theorem first_denial (paid : List Cut) (op : Cut) :
    (∃ f : Journal.Halt, classAndRepeat c parents i = ⟨paid,.error f⟩ ∧ f.cut = op) ↔
      ∃ rest, requests c i = paid ++ op :: rest ∧
        (∀ e ∈ paid, c.fails e = false) ∧ c.fails op = true := by
  have erase : (classAndRepeat c parents i).erase =
      ClassLiveReceipt.follow c.fails (requests c i)
        (.pure (NativeQuantSpan.lift c.code c.program c.image c.p c.s i (referenceAtom c i))) :=
    erase_classAndRepeat c parents i
  constructor
  · rintro ⟨f,eq,rfl⟩
    rw [eq,ClassLiveReceipt.follow_find] at erase
    cases found : (requests c i).find? c.fails with
    | none =>
      rw [found] at erase
      have result := congrArg ClassLiveReceipt.Receipt.output erase
      change (Except.error f.cut : Except Cut Attempt) = .ok _ at result
      contradiction
    | some denied =>
      rw [found] at erase
      obtain ⟨rest,split,bad,ok⟩ := Journal.split_first _ _ _ found
      change ClassLiveReceipt.Receipt.mk paid (.error f.cut : Except Cut Attempt) = _ at erase
      obtain ⟨cost,reason⟩ := ClassLiveReceipt.Receipt.mk.inj erase
      rw [cost,Except.error.inj reason]
      exact ⟨rest,split,ok,bad⟩
  · rintro ⟨rest,split,good,bad⟩
    have found : (requests c i).find? c.fails = some op :=
      List.find?_eq_some_iff_append.mpr
        ⟨bad,paid,rest,split,fun e h => by simpa using good e h⟩
    apply Receipt.declined
    rw [erase,ClassLiveReceipt.follow_refusal _ _ _ found]
    have first : (requests c i).takeWhile (fun x => !c.fails x) = paid := by
      rw [split]
      clear split found
      induction paid with
      | nil => simp [bad]
      | cons x xs ih =>
        have before := good x List.mem_cons_self
        simp [before,ih (fun e h => good e (List.mem_cons_of_mem x h))]
    rw [first]

end RegexRel.SourceMatch.Trust.LiveClassRepeat
