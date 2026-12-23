module

public import RegexRel.SourceMatch.Trust.LeafErrorExec

/-! Recovered brace parser. The helper definitions and the first cases of
the limit proof are reconstructed. The raw readback is in recovery/. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.QuantBraceFrames

open MatchRelA4Unsupported (FrontendError)
open RustParserRepeat (Bounds)
open RustParserStream (Entry peek sourceSpan)
open RustParserRecursive (nextChar)
open RegexSourceLanguage (Policy)
open ParserFrames (Image)
variable {mir : String}

def raw (x : ParserSites.Result α) : Except FrontendError α :=
  x.mapError fun e => MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e)

def cursor (im : Image mir) := im.base.charset.norm.classes.sh.esc.cls.cursor
def brace (im : Image mir) := im.base.number.grammar.brace

theorem brace_exact (im : Image mir) : brace im = Repetition.brace := by
  rw [brace,(Repetition.decode_iff.mp im.base.number.grammarChecked).2.1]
  rfl

theorem digits_exact (im : Image mir) : im.base.number.grammar.digits = Repetition.decimal := by
  rw [(Repetition.decode_iff.mp im.base.number.grammarChecked).2.1]
  rfl

def diagnosed (im : Image mir) (r : MatchCLI.Rejection) : Option (Except FrontendError α) :=
  ((LeafErrorExec.run im.faults r).map LeafErrorExec.Receipt.output).map Except.error

theorem diagnosed_exact (im : Image mir) (f : ParserSites.Fault) :
    diagnosed (α := α) im f.report = some (raw (.error f)) := by
  rw [diagnosed,LeafErrorExec.run_exact,FaultReturn.before_default_exact]
  rfl

def number (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :=
  (NumberClosure.number im.base.number p s.state.input i).map raw

theorem number_exact (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    number im p s i = some (raw (Repetition.number Repetition.decimal p s.state.input i)) := by
  rw [number,NumberClosure.number_exact _ _ _ _ s.width]
  rfl

def resume (code : Repetition.Jump) (ok failure : Nat)
    (x : Except FrontendError α) (next : α → Option (Except FrontendError β)) :
    Option (Except FrontendError β) :=
  match x with
  | .ok a => if code.zero = ok then next a else none
  | .error e => if code.one = failure then some (.error e) else none

theorem resume_exact (ok failure : Nat) (x : Except FrontendError α)
    (next : α → Option (Except FrontendError β)) :
    resume ⟨ok,failure⟩ ok failure x next =
    match x with
    | .ok a => next a
    | .error e => some (.error e) := by
  cases x <;> simp [resume]

def delimiterFailure (im : Image mir) (s : ClassRoute.Ready) (i j : Nat) (comma : Bool) :
    Option (Except FrontendError α) := do
  match ← CursorRoute.peek (cursor im).program {s.state with pos := j} with
  | none =>
    let start ← CursorRoute.offset (cursor im).program {s.state with pos := i}
    diagnosed im (.invalid ⟨⟨start,s.state.input.utf8ByteSize⟩,"unterminated repetition",.general⟩)
  | some e =>
    let span ← CursorRoute.atomExtent (cursor im).program e
    diagnosed im (.invalid ⟨MatchCLI.place span,MatchCLI.wrongClose comma e.character,.general⟩)

theorem delimiter_failure_exact (im : Image mir) (s : ClassRoute.Ready) (i j : Nat) (comma : Bool) :
    delimiterFailure (α := α) im s i j comma =
      some (raw (.error (ParserSites.delim s.state.input i j comma))) := by
  simp only [delimiterFailure, CursorRoute.peek_exact _ _ s.entries, Bind.bind, Option.bind_some]
  cases read : peek s.state.input j with
  | none =>
    have report := ParserSites.delim_end s.state.input i j comma ((RustParserStream.end_of_input _ _).mp read)
    simp only [CursorRoute.offset_exact _ _ s.entries, Option.bind_some]
    rw [← report]
    exact diagnosed_exact im _
  | some e =>
    have report := ParserSites.delim_char s.state.input i j comma e.character
      (show (peek s.state.input j).map Entry.character = some e.character by rw [read]; rfl)
    simp only [CursorRoute.atom_extent_exact (cursor im) s.state.input j e s.width read, Option.bind_some]
    rw [← report]
    exact diagnosed_exact im _

def lower (im : Image mir) (s : ClassRoute.Ready) (i j : Nat) :
    Option Nat → Option (Except FrontendError Nat)
  | some value => some (.ok value)
  | none => do
    let span ← CursorRoute.span (cursor im).program s.state i j
    diagnosed im (.invalid ⟨MatchCLI.place span,"expected a decimal lower bound after '{'",.lower⟩)

theorem lower_exact (im : Image mir) (s : ClassRoute.Ready) (i j : Nat) (value : Option Nat) :
    lower im s i j value =
      some (raw (match value with
        | none => .error (ParserSites.bad .malformedCount (sourceSpan s.state.input i j)
            "expected a decimal lower bound after '{'" .lower)
        | some k => .ok k)) := by
  cases value with
  | some k => rfl
  | none =>
    simp only [lower, CursorRoute.span_exact _ _ s.entries, Bind.bind, Option.bind_some]
    exact diagnosed_exact im (ParserSites.bad .malformedCount (sourceSpan s.state.input i j)
      "expected a decimal lower bound after '{'" .lower)

def enforce (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i stop lo : Nat)
    (hi : Option Nat) : Option (Except FrontendError Bounds) :=
  let b := brace im
  let pc :=
    match hi with
    | none =>
      if b.finite.zero = 50 then
        if p.maxRepeat < lo then b.lowerLimit.one else b.lowerLimit.zero
      else 5
    | some k =>
      if b.finite.one = 51 then
        let side := if k < lo then b.reversed.one else b.reversed.zero
        if side = 56 then
          if p.maxRepeat < k then b.upperLimit.one else b.upperLimit.zero
        else side
      else 5
  match pc with
  | 75 => some (.ok ⟨lo,hi,stop,true⟩)
  | 52 => do
    let span ← CursorRoute.span (cursor im).program s.state i stop
    diagnosed im (.invalid ⟨MatchCLI.place span,"repetition upper bound is smaller than lower bound",.general⟩)
  | 57 | 66 => do
    let span ← CursorRoute.span (cursor im).program s.state i stop
    diagnosed im (.declined ⟨MatchCLI.limitText p.maxRepeat lo hi,MatchCLI.place span,.general⟩)
  | _ => none

theorem enforce_exact (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i j lo : Nat)
    (hi : Option Nat) :
    enforce im p s i (j+1) lo hi =
      some (raw (Repetition.enforce (brace im) p s.state.input i j lo hi)) := by
  have span := CursorRoute.span_exact (cursor im) s.state s.entries i (j+1)
  cases hi with
  | none =>
    by_cases big : p.maxRepeat < lo
    · simp only [enforce, Repetition.enforce, brace_exact, Repetition.brace, ↓reduceIte, big,
        span, Bind.bind, Option.bind_some]
      exact diagnosed_exact im (ParserSites.decline .repeatLimit (sourceSpan s.state.input i (j+1))
        (MatchCLI.limitText p.maxRepeat lo none))
    · simp only [enforce, Repetition.enforce, brace_exact, Repetition.brace, ↓reduceIte, big]
      rfl
  | some hi =>
    by_cases reversed : hi < lo
    · simp only [enforce, Repetition.enforce, brace_exact, Repetition.brace, ↓reduceIte, reversed,
        span, Bind.bind, Option.bind_some]
      exact diagnosed_exact im (ParserSites.bad .reversedCount (sourceSpan s.state.input i (j+1))
        "repetition upper bound is smaller than lower bound")
    · by_cases big : p.maxRepeat < hi
      · simp only [enforce, Repetition.enforce, brace_exact, Repetition.brace, ↓reduceIte, reversed, big,
          span, Bind.bind, Option.bind_some]
        exact diagnosed_exact im (ParserSites.decline .repeatLimit (sourceSpan s.state.input i (j+1))
          (MatchCLI.limitText p.maxRepeat lo (some hi)))
      · simp only [enforce, Repetition.enforce, brace_exact, Repetition.brace, ↓reduceIte, reversed, big]
        rfl

def close (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i j lo : Nat) (hi : Option Nat) :
    Option (Except FrontendError Bounds) := do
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
      enforce im p s i taken.next lo hi
    else
      guard (b.closing.one == 40)
      delimiterFailure im s i j true

theorem close_exact (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i j lo : Nat) (hi : Option Nat) :
    close im p s i j lo hi =
      some (raw (Repetition.closeBrace (brace im) p s.state.input i j lo hi)) := by
  simp only [close, Repetition.closeBrace, brace_exact, CursorRoute.bump_exact _ _ s.entries s.width, nextChar]
  cases seen : peek s.state.input j with
  | none =>
    simp only [Bind.bind, Option.bind_some, delimiter_failure_exact, Repetition.brace, guard, Pure.pure]
    rfl
  | some e =>
    by_cases good : e.character = '}'
    · simp only [Bind.bind, Option.bind_some, Option.map_some, Repetition.brace, guard, Pure.pure,
        good, ↓reduceIte]
      simpa [brace_exact, Repetition.brace] using enforce_exact im p s i j lo hi
    · simp only [Bind.bind, Option.bind_some, Option.map_some, Repetition.brace, guard, Pure.pure,
        good, ↓reduceIte]
      simpa [good] using delimiter_failure_exact im s i j true

def readAfterOpen (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i first : Nat) :
    Option (Except FrontendError Bounds) := do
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

theorem read_exact (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    readAfterOpen im p s i (i+1) =
      (NumberClosure.braces im.base.number p s.state.input i).map raw := by
  rw [NumberClosure.braces_exact _ _ _ _ s.width]
  have cfg : im.base.number.grammar.brace = Repetition.brace := brace_exact im
  simp only [readAfterOpen, Repetition.braces, number_exact, brace_exact, cfg, digits_exact, Bind.bind, Option.bind_some,
    show Repetition.brace.minimum = ⟨6,7⟩ from rfl, Repetition.resumed_pair, resume_exact]
  cases Repetition.number Repetition.decimal p s.state.input (i+1) with
  | error fault => rfl
  | ok value =>
    rcases value with ⟨minimum,j⟩
    simp only [raw, Except.mapError, lower_exact, Option.bind_some,
      show Repetition.brace.present = ⟨10,11⟩ from rfl, Repetition.resumed_pair, resume_exact]
    cases minimum with
    | none => rfl
    | some lo =>
      simp only [Except.bind, Option.map_some]
      rw [CursorRoute.character_exact _ _ s.entries]
      simp only [Repetition.delimiter_exact, nextChar]
      cases seen : peek s.state.input j with
      | none =>
        change delimiterFailure im s i j false = _
        rw [delimiter_failure_exact]
        rfl
      | some e =>
        simp only [Option.map_some, Option.some.injEq, Option.isSome_some]
        by_cases closing : e.character = '}'
        · simp only [closing, ↓reduceIte, close_exact, brace_exact]
        · by_cases comma : e.character = ','
          · simp only [ite_eq_right closing, ite_eq_left comma, CursorRoute.bump_exact _ _ s.entries s.width,
              seen, Option.bind_some,
              show Repetition.brace.maximum = ⟨21,22⟩ from rfl, Repetition.resumed_pair, resume_exact]
            cases Repetition.number Repetition.decimal p s.state.input (j+1) with
            | error fault => rfl
            | ok value =>
              rcases value with ⟨hi,stop⟩
              dsimp only [raw, Except.mapError, Except.bind]
              rw [close_exact, brace_exact]
              rfl
          · simp only [ite_eq_right closing, ite_eq_right comma, ↓reduceIte, delimiter_failure_exact]
            rfl


/-- bb0 consumes the tuple selected by repeat's opening-brace arm and
passes the returned cursor to the lower number callback. -/
def enter (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Option (Except FrontendError Bounds) := do
  let ⟨some _, next, _⟩ ← CursorRoute.bump (cursor im).program {s.state with pos := i} | none
  readAfterOpen im p s i next

theorem enter_exact (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (e : Entry)
    (read : peek s.state.input i = some e) :
    enter im p s i = (NumberClosure.braces im.base.number p s.state.input i).map raw := by
  simp only [enter, CursorRoute.bump_exact _ _ s.entries s.width, read, Bind.bind, Option.bind_some]
  exact read_exact im p s i

end RegexRel.SourceMatch.Trust.QuantBraceFrames
