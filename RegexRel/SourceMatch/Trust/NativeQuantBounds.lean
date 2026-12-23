module

public import RegexRel.SourceMatch.Trust.BranchSpanJoins

/-! A checked quantifier returns its live byte operands together with
the scalar bounds. The short operators use the opening tuple directly.
The braced continuation retains the tuple consumed by the closing bump. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeQuantBounds

open MatchRelA4Unsupported (FrontendError)
open ParserFrames (Image)
open RegexSourceLanguage (Policy)
open RustParserRepeat (Bounds)
open RustParserStream (Entry peek sourceSpan)
open QuantBraceFrames (brace brace_exact cursor delimiterFailure enforce number lower resume)
open QuantFrames (Quantifier)

variable {mir : String}

structure Closed where
  bounds : Bounds
  last : Entry

def close (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i j lo : Nat) (hi : Option Nat) :
    Option (Except FrontendError Closed) := do
  let b := brace im
  let taken ← CursorRoute.bump (cursor im).program {s.state with pos := j}
  match taken.item with
  | none =>
    guard (b.popped.one == 39)
    let rejected ← delimiterFailure im s i j true
    resume b.popped 38 39 rejected (fun (_ : Unit) => none)
  | some e =>
    guard (b.popped.zero == 38)
    if e.character = '}' then
      guard (b.closing.zero == 49)
      let result ← enforce im p s i taken.next lo hi
      return result.map (fun bounds => ⟨bounds,e⟩)
    else
      guard (b.closing.one == 40)
      delimiterFailure im s i j true

def erase (out : Option (Except FrontendError Closed)) : Option (Except FrontendError Bounds) :=
  out.map (Except.map Closed.bounds)

theorem close_erase (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i j lo : Nat)
    (hi : Option Nat) : erase (close im p s i j lo hi) = QuantBraceFrames.close im p s i j lo hi := by
  simp only [close,QuantBraceFrames.close, CursorRoute.bump_exact _ _ s.entries s.width]
  cases read : peek s.state.input j with
  | none =>
    simp only [Bind.bind,Option.bind_some,brace_exact]
    simp only [QuantBraceFrames.delimiter_failure_exact]
    rfl
  | some e =>
    by_cases closing : e.character = '}'
    · simp only [Bind.bind,Option.bind_some,brace_exact,Repetition.brace,guard,Pure.pure,closing,
        ↓reduceIte]
      cases ran : enforce im p s i (j+1) lo hi with
      | none => rfl
      | some result => cases result <;> rfl
    · simp only [Bind.bind,Option.bind_some,brace_exact,Repetition.brace,guard,Pure.pure,closing,
        ↓reduceIte]
      simp only [QuantBraceFrames.delimiter_failure_exact]
      rfl

def HasLast (s : ClassRoute.Ready) (answer : Option (Except FrontendError Closed)) : Prop :=
  ∀ r, answer = some (.ok r) →
    peek s.state.input (r.bounds.next - 1) = some r.last ∧ r.last.character = '}'

private theorem enforce_next (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i j lo : Nat) (hi : Option Nat) (r : Bounds)
    (ran : enforce im p s i (j+1) lo hi = some (.ok r)) : r.next = j+1 := by
  rw [QuantBraceFrames.enforce_exact,brace_exact] at ran
  cases hi with
  | none =>
    by_cases big : p.maxRepeat < lo <;>
      simp [Repetition.enforce,Repetition.brace,big,QuantBraceFrames.raw,Except.mapError] at ran
    subst r
    rfl
  | some hi =>
    by_cases reversed : hi < lo
    · simp [Repetition.enforce,Repetition.brace,reversed,QuantBraceFrames.raw,Except.mapError] at ran
    · by_cases big : p.maxRepeat < hi <;>
        simp [Repetition.enforce,Repetition.brace,reversed,big,QuantBraceFrames.raw,Except.mapError] at ran
      subst r
      rfl

theorem close_hasLast (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i j lo : Nat)
    (hi : Option Nat) : HasLast s (close im p s i j lo hi) := by
  intro r ran
  simp only [close,CursorRoute.bump_exact _ _ s.entries s.width] at ran
  cases read : peek s.state.input j with
  | none =>
    simp only [read,Bind.bind,Option.bind_some,brace_exact] at ran
    rw [QuantBraceFrames.delimiter_failure_exact] at ran
    cases ran
  | some e =>
    by_cases closing : e.character = '}'
    · simp only [read,Bind.bind,Option.bind_some,brace_exact,Repetition.brace,guard,Pure.pure,closing,
        ↓reduceIte] at ran
      cases applied : enforce im p s i (j+1) lo hi with
      | none => rw [applied] at ran; cases ran
      | some result =>
        rw [applied] at ran
        cases result with
        | error e => cases ran
        | ok bounds =>
          cases ran
          have next := enforce_next im p s i j lo hi bounds applied
          change peek s.state.input (bounds.next - 1) = some e ∧ e.character = '}'
          simpa [next] using And.intro read closing
    · simp only [read,Bind.bind,Option.bind_some,brace_exact,Repetition.brace,guard,Pure.pure,closing,
        ↓reduceIte] at ran
      rw [QuantBraceFrames.delimiter_failure_exact] at ran
      cases ran

def Agrees (s : ClassRoute.Ready) (native : Option (Except FrontendError Closed))
    (old : Option (Except FrontendError Bounds)) : Prop :=
  erase native = old ∧ HasLast s native

private theorem Agrees.none (s : ClassRoute.Ready) : Agrees s none none :=
  ⟨rfl,fun _ impossible => by cases impossible⟩

private theorem Agrees.error (s : ClassRoute.Ready) (error : FrontendError) :
    Agrees s (some (.error error)) (some (.error error)) := ⟨rfl,fun _ impossible => by cases impossible⟩

private theorem Agrees.bind (s : ClassRoute.Ready) (x : Option α)
    (native : α → Option (Except FrontendError Closed))
    (old : α → Option (Except FrontendError Bounds))
    (next : ∀ a, x = some a → Agrees s (native a) (old a)) :
    Agrees s (x.bind native) (x.bind old) := by
  cases x with
  | none => exact .none s
  | some a => exact next a rfl

private theorem Agrees.resume (s : ClassRoute.Ready) (code : Repetition.Jump) (ok failure : Nat)
    (x : Except FrontendError α) (native : α → Option (Except FrontendError Closed))
    (old : α → Option (Except FrontendError Bounds))
    (next : ∀ a, x = .ok a → Agrees s (native a) (old a)) :
    Agrees s (QuantBraceFrames.resume code ok failure x native) (QuantBraceFrames.resume code ok failure x old) := by
  cases x with
  | error e =>
    by_cases branch : code.one = failure
    · simpa [QuantBraceFrames.resume,guard,branch,ParserReleases.identityResidual] using Agrees.error s e
    · simpa [QuantBraceFrames.resume,guard,branch] using Agrees.none s
  | ok a =>
    by_cases branch : code.zero = ok
    · simpa [QuantBraceFrames.resume,guard,branch] using next a rfl
    · simpa [QuantBraceFrames.resume,guard,branch] using Agrees.none s

private theorem Agrees.delimiter (im : Image mir) (s : ClassRoute.Ready) (i j : Nat) (comma : Bool) :
    Agrees s (delimiterFailure im s i j comma) (delimiterFailure im s i j comma) := by
  simp only [QuantBraceFrames.delimiter_failure_exact]
  exact .error _ _

def readAfterOpen (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i first : Nat) :
    Option (Except FrontendError Closed) := do
  let b := brace im
  let result ← number im p s first
  resume b.minimum 6 7 result fun (minimum,j) => do
    let needed ← lower im s i j minimum
    resume b.present 10 11 needed fun lo =>
      match Repetition.delimiter b (CursorRoute.nextChar (cursor im).program s.state j) with
      | 17 => close im p s i j lo (some lo)
      | 16 => do
        let ⟨some _, next, _⟩ ← CursorRoute.bump (cursor im).program {s.state with pos := j} | none
        let result ← number im p s next
        resume b.maximum 21 22 result fun (hi, stop) => close im p s i stop lo hi
      | 14 | 15 => delimiterFailure im s i j false
      | _ => none

theorem read_agrees (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i first : Nat) :
    Agrees s (readAfterOpen im p s i first) (QuantBraceFrames.readAfterOpen im p s i first) := by
  unfold readAfterOpen QuantBraceFrames.readAfterOpen
  apply Agrees.bind
  intro result _
  apply Agrees.resume
  intro chosen _
  obtain ⟨minimum,j⟩ := chosen
  apply Agrees.bind
  intro needed _
  apply Agrees.resume
  intro lo _
  generalize Repetition.delimiter (brace im) (CursorRoute.nextChar (cursor im).program s.state j) =
    pc
  rcases pc with (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|pc) <;> try exact Agrees.none s
  · exact Agrees.delimiter _ _ _ _ _
  · exact Agrees.delimiter _ _ _ _ _
  · apply Agrees.bind
    intro taken _
    rcases taken with ⟨item,next,events⟩
    cases item with
    | none => exact Agrees.none s
    | some e =>
      apply Agrees.bind
      intro high _
      apply Agrees.resume
      intro result _
      obtain ⟨hi,stop⟩ := result
      exact ⟨close_erase _ _ _ _ _ _ _,close_hasLast _ _ _ _ _ _ _⟩
  · exact ⟨close_erase _ _ _ _ _ _ _,close_hasLast _ _ _ _ _ _ _⟩

def enter (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Option (Except FrontendError Closed) := do
  let ⟨some _, next, _⟩ ← CursorRoute.bump (cursor im).program {s.state with pos := i} | none
  readAfterOpen im p s i next

theorem enter_agrees (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Agrees s (enter im p s i) (QuantBraceFrames.enter im p s i) := by
  unfold enter QuantBraceFrames.enter
  apply Agrees.bind
  intro taken _
  rcases taken with ⟨item,next,events⟩
  cases item with
  | none => exact Agrees.none s
  | some e => exact read_agrees _ _ _ _ _

structure QuantifierSpan where
  bounds : Bounds
  first : Entry
  last : Entry

inductive Read where
  | plain (pc : Nat)
  | bracedFailure (pc : Nat) (error : FrontendError)
  | bounds (fields : QuantifierSpan)

def Read.value : Read → Quantifier
  | .plain pc => .plain pc
  | .bracedFailure pc error => .bracedFailure pc error
  | .bounds fields => .bounds fields.bounds

def read (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) : Option Read := do
  let q := im.base.number.grammar
  let cur := cursor im
  let look ← CursorRoute.peek cur.program {s.state with pos := i}
  let pc := Repetition.dispatch q (look.map Entry.character)
  match pc with
  | 8 | 9 => return .plain pc
  | 10 =>
    let some first := look | none
    match ← enter im p s i with
    | .ok r =>
      guard (q.braced.zero == 22)
      return .bounds ⟨r.bounds,first,r.last⟩
    | .error e => return .bracedFailure q.braced.one e
  | 11 | 12 | 13 =>
    let ⟨some first, next, _⟩ ← CursorRoute.bump cur.program {s.state with pos := i} | none
    match pc with
    | 11 => return .bounds ⟨⟨q.questionMin, some q.questionMax, next, false⟩,first,first⟩
    | 12 => return .bounds ⟨⟨q.plusMin, none, next, false⟩,first,first⟩
    | _ => return .bounds ⟨⟨q.starMin, none, next, false⟩,first,first⟩
  | _ => none

theorem read_erase (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    (read im p s i).map Read.value = QuantFrames.readQuantifier im p s i := by
  have canonical := (Repetition.decode_iff.mp im.base.number.grammarChecked).2.1
  have brace := (enter_agrees im p s i).1
  have ports : QuantFrames.cursor im = cursor im := rfl
  simp only [read,QuantFrames.readQuantifier,ports,CursorRoute.peek_exact _ _ s.entries,
    CursorRoute.bump_exact _ _ s.entries s.width,Bind.bind,Option.bind_some]
  cases seen : peek s.state.input i with
  | none => rw [canonical]; rfl
  | some e =>
    rw [← brace]
    simp only [Option.map_some]
    generalize Repetition.dispatch im.base.number.grammar (some e.character) = pc
    rcases pc with (_|_|_|_|_|_|_|_|_|_|_|_|_|_|pc) <;> try rfl
    cases taken : enter im p s i with
    | none => rfl
    | some out => rw [canonical]; cases out <;> rfl

theorem read_tuples (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat)
    (fields : QuantifierSpan) (ran : read im p s i = some (.bounds fields)) :
    peek s.state.input i = some fields.first ∧
    peek s.state.input (fields.bounds.next - 1) = some fields.last := by
  have canonical := (Repetition.decode_iff.mp im.base.number.grammarChecked).2.1
  have brace := (enter_agrees im p s i).2
  simp only [read,CursorRoute.peek_exact _ _ s.entries,CursorRoute.bump_exact _ _ s.entries s.width,
    Bind.bind,Option.bind_some] at ran
  cases seen : peek s.state.input i with
  | none =>
    simp only [seen,canonical] at ran
    cases ran
  | some e =>
    simp only [seen,Option.map_some] at ran
    generalize Repetition.dispatch im.base.number.grammar (some e.character) = pc at ran
    rcases pc with (_|_|_|_|_|_|_|_|_|_|_|_|_|_|pc) <;> try (solve | cases ran)
    · cases taken : enter im p s i with
      | none => rw [taken] at ran; cases ran
      | some out =>
        rw [taken] at ran
        cases out with
        | error error => cases ran
        | ok closed =>
          simp only [canonical] at ran
          cases ran
          exact ⟨rfl,(brace closed taken).1⟩
    · cases ran; simpa
    · cases ran; simpa
    · cases ran; simpa

/-- The actual carried tuples determine the native byte operands. -/
theorem read_span (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat)
    (fields : QuantifierSpan) (ran : read im p s i = some (.bounds fields)) :
    QuantFrames.readQuantifier im p s i = some (.bounds fields.bounds) ∧
    sourceSpan s.state.input i fields.bounds.next =
      ⟨fields.first.offset,fields.last.offset + 1⟩ ∧ fields.last.offset + 1 < 2^64 := by
  have projected := (read_erase im p s i).symm
  rw [ran] at projected
  change _ = some (Quantifier.bounds fields.bounds) at projected
  obtain ⟨first,last⟩ := read_tuples im p s i fields ran
  obtain ⟨a,b,seenA,seenB,_,span,width⟩ :=
    BranchSpanJoins.bound_bytes im p s i fields.bounds projected
  have left := Option.some.inj (seenA.symm.trans first)
  have right := Option.some.inj (seenB.symm.trans last)
  rw [left,right] at span
  rw [right] at width
  exact ⟨projected,span,width⟩

end RegexRel.SourceMatch.Trust.NativeQuantBounds
