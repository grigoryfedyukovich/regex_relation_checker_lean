module

public import RegexRel.SourceMatch.Trust.EdgeRoute

/-!
The pinned `Nfa::matches` body borrows its character iterator at bb4,
dispatches on the returned Option tag and copies the payload on the Some
branch. The scalar loop below executes this schedule on an immutable UTF-8
slice and records which subset is released at each emitted drop. A failed
call stops at its call site. Drop, vector borrows and the initial iterator
move use their ordinary normal-return contracts.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.IterationRoute

open Artifact (rows)
open Representatives (selectUnique)
open _root_.RegexRel.SourceMatch.Trust.Parser (uniqueLine)
open RustNfaArena (Nfa)
open RustParserStream (currentOffset)
open RustPublicParsedMatch (sourceWord)
open MatchRelA4Matches (Methods Result resultOf scanMethods replayMethods pinnedMatches)
open MatchRelA4 (Observation)

structure Program where
  iterator : OptionFork
  empty : BoolEdges
  earlyBit : Bool
  deriving DecidableEq, Repr

def canonical : Program := ⟨⟨8,7,6⟩, ⟨4,13⟩, false⟩

def Program.body (p : Program) : NfaPin.Body :=
  let body := NfaPin.body6
  let code := body.code.mapIdx fun i b =>
    match i with
    | 5 =>
      {b with exit := .tag "move _9" false p.iterator.absent p.iterator.present p.iterator.invalid}
    | 12 => {b with exit := .boolean "move _14" p.empty.whenFalse p.empty.whenTrue}
    | 13 => {b with locals := ["_0 = const " ++ toString p.earlyBit ++ ";"]}
    | _ => b
  {body with code := code}

def Program.render (p : Program) : String := p.body.render

def readSwitch (lines : List String) (register : Nat) : Option String := do
  let line ← uniqueLine lines ("        switchInt(move _" ++ toString register ++ ")")
  stripPrefix "        " line

def readOperands (body : String) : Option Program := do
  let lines := rows body
  let cursor ← decodeOptionFork 9 (← readSwitch lines 9)
  let empty ← decodeBoolEdges 14 (← readSwitch lines 14)
  let early ← Closure.bit lines "_0 = const " ";"
  guard ([6,7,8].contains cursor.absent && [6,7,8].contains cursor.present && cursor.invalid == 6)
  guard ([4,13].contains empty.whenFalse && [4,13].contains empty.whenTrue)
  return ⟨cursor, empty, early⟩

def readBody (body : String) : Option Program := do
  let p ← readOperands body
  guard (p.render == body)
  return p

def candidate (mir : String) : Option Program := do
  let body ← selectUnique (rows mir) NfaPin.body6.signature
  readBody body

theorem readBody_sound {body : String} {p : Program} (read : readBody body = some p) :
    p.render = body := by
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, test, output⟩ := Option.bind_eq_some_iff.mp tail
  cases output
  simpa [guard] using test

theorem candidate_sound {mir : String} {p : Program} (read : candidate mir = some p) :
    selectUnique (rows mir) NfaPin.body6.signature = some p.render := by
  obtain ⟨body, selected, decoded⟩ := Option.bind_eq_some_iff.mp read
  rw [readBody_sound decoded]
  exact selected

set_option maxRecDepth 4096 in
theorem render_canonical : canonical.render = NfaPin.body6.render :=
  congrArg NfaPin.Body.render (show canonical.body = NfaPin.body6 from rfl)

structure Certificate (mir : String) where
  validator : MatchesCertificate (rows mir)
  edges : EdgeRoute.Certificate mir
  program : Program
  decoded : candidate mir = some program
  canonicalProgram : program = canonical

def decode (mir : String) : Option (Certificate mir) := do
  match h : candidate mir with
  | none => none
  | some p =>
    if eq : p = canonical then
      let validator ← readMatches mir
      let edges ← EdgeRoute.decode mir
      return ⟨validator, edges, p, h, eq⟩
    else none

theorem checked_body {mir : String} (c : Certificate mir) :
    selectUnique (rows mir) NfaPin.body6.signature = some NfaPin.body6.render := by
  rw [candidate_sound c.decoded, c.canonicalProgram, render_canonical]

structure Poll where
  before : Nat
  scalar : Option Scalar
  after : Nat
  deriving DecidableEq, Repr

def next (bytes : ByteArray) (offset : Nat) : Option Poll :=
  (Subject.read bytes offset).map fun
    | none => ⟨offset, none, offset⟩
    | some (c, stop) => ⟨offset, some c, stop⟩

theorem next_progress {bytes : ByteArray} {off after : Nat} {c : Scalar}
    (read : next bytes off = some ⟨off, some c, after⟩) :
    after = off + (RustDebugChar.toChar c).utf8Size ∧ off < after ∧ after ≤ bytes.size := by
  unfold next at read
  obtain ⟨entry, found, equal⟩ := Option.map_eq_some_iff.mp read
  cases entry with
  | none => cases equal
  | some pair =>
    rcases pair with ⟨ch, stop⟩
    cases equal
    exact Subject.read_progress found

inductive Event where
  | block (pc : Nat)
  | poll (read : Poll)
  | drop (pc : Nat) (ids : List Nat)
  | install (ids : List Nat)
  deriving DecidableEq, Repr

inductive Fault where
  | start
  | cursor (offset : Nat)
  | payload
  | advance
  | accept
  | dispatch (target : Nat)
  | fuel
  deriving DecidableEq, Repr

structure Path where
  events : List Event
  finish : Except Fault Result
  deriving Repr

def Path.result (p : Path) : Option Result := p.finish.toOption

def Path.prepend (events : List Event) (p : Path) : Path :=
  ⟨events ++ p.events, p.finish⟩

@[simp] theorem result_prepend (events : List Event) (p : Path) :
    (p.prepend events).result = p.result := rfl

/-- On the EOF arm the borrowed slice remains live through acceptance.
Only a returning acceptance call reaches the final drop. -/
def acceptExit (m : Methods) (g : Nfa) (visits : Nat) (ids : List Nat) : Path :=
  match m.accept g ids with
  | none => ⟨[.block 8, .block 14], .error .accept⟩
  | some answer =>
    ⟨[.block 8, .block 14, .block 15, .drop 15 ids, .block 16],
      .ok ⟨answer, .acceptance, visits⟩⟩

def earlyExit (p : Program) (visits : Nat) (ids : List Nat) : Path :=
  ⟨[.block 13, .drop 13 ids, .block 16], .ok ⟨p.earlyBit, .literal, visits⟩⟩

/-- The move into the subset local follows the old vector's drop. Both
events refer to the corresponding value, even if the subsets compare equal. -/
def advanceEvents (old new : List Nat) : List Event :=
  [.block 10, .drop 10 old, .block 11, .install new, .block 12]

def Program.loop (p : Program) (m : Methods) (g : Nfa) (slots : Nat) (bytes : ByteArray) :
    Nat → Nat → Nat → List Nat → Path
  | 0, _, _, _ => ⟨[], .error .fuel⟩
  | fuel + 1, offset, visits, ids =>
    match next bytes offset with
    | none => ⟨[.block 4], .error (.cursor offset)⟩
    | some read =>
      let prefixEvents : List Event := [.block 4, .poll read, .block 5]
      let visits := visits + if read.scalar.isSome then 1 else 0
      let target := if read.scalar.isSome then p.iterator.present else p.iterator.absent
      (match target with
      | 8 => acceptExit m g visits ids
      | 7 =>
        match read.scalar with
        | none => Path.mk [.block 7] (.error .payload)
        | some ch =>
          (match m.advance g slots ids ch with
          | none => Path.mk [] (.error .advance)
          | some new =>
            (match p.empty.select new.isEmpty with
            | 4 => p.loop m g slots bytes fuel read.after visits new
            | 13 => earlyExit p visits new
            | other => Path.mk [.block other] (.error (.dispatch other))).prepend
              (advanceEvents ids new)).prepend [.block 7, .block 9]
      | other => Path.mk [.block other] (.error (.dispatch other))).prepend prefixEvents

/-- Empty input still performs start and one EOF poll. The iterator move
at bb3 precedes the first mutable borrow at bb4. The byte length bounds
the number of calls without a preliminary scan of the scalars. -/
def execute (p : Program) (m : Methods) (g : Nfa) (slots : Nat) (subject : String) : Path :=
  match m.start g slots with
  | none => ⟨[.block 0], .error .start⟩
  | some ids =>
    (p.loop m g slots subject.toByteArray (subject.utf8ByteSize + 1) 0 0 ids).prepend
      [.block 0, .block 1, .block 2, .block 3]

theorem eof_path (m : Methods) (g : Nfa) (slots : Nat) (bytes : ByteArray)
    (fuel offset visits : Nat) (ids : List Nat)
    (atEnd : Subject.read bytes offset = some none) :
    canonical.loop m g slots bytes (fuel + 1) offset visits ids =
      (acceptExit m g visits ids).prepend [.block 4, .poll ⟨offset, none, offset⟩, .block 5] := by
  simp [Program.loop, next, atEnd, canonical]

theorem scalar_path (m : Methods) (g : Nfa) (slots : Nat) (bytes : ByteArray)
    (fuel offset visits : Nat) (ids : List Nat) (ch : Scalar) (after : Nat)
    (read : Subject.read bytes offset = some (some (ch, after))) :
    canonical.loop m g slots bytes (fuel + 1) offset visits ids =
      ((match m.advance g slots ids ch with
      | none => Path.mk [] (.error .advance)
      | some new =>
        (if new.isEmpty then earlyExit canonical (visits + 1) new
          else canonical.loop m g slots bytes fuel after (visits + 1) new).prepend
          (advanceEvents ids new)).prepend [.block 7, .block 9]).prepend
        [.block 4, .poll ⟨offset, some ch, after⟩, .block 5] := by
  rw [Program.loop]
  simp only [next, read, Option.map_some, Option.isSome_some, ↓reduceIte, canonical]
  cases step : m.advance g slots ids ch with
  | none => rfl
  | some new =>
    cases new <;> rfl

theorem failed_read (p : Program) (m : Methods) (g : Nfa) (slots : Nat)
    (bytes : ByteArray) (fuel offset visits : Nat) (ids : List Nat)
    (read : Subject.read bytes offset = none) :
    p.loop m g slots bytes (fuel + 1) offset visits ids = ⟨[.block 4], .error (.cursor offset)⟩ := by
  simp [Program.loop, next, read]


def Event.dropBlock : Event → Option Nat
  | .drop pc _ => some pc
  | _ => none

def Path.dropOrder (p : Path) : List Nat := p.events.filterMap Event.dropBlock

@[simp] theorem dropOrder_prepend (events : List Event) (p : Path) :
    (p.prepend events).dropOrder = events.filterMap Event.dropBlock ++ p.dropOrder :=
  List.filterMap_append

def finalDrop (result : Result) : Nat :=
  match result.origin with
  | .literal => 13
  | .acceptance => 15

/-- Every processed scalar on a returning path replaces one live subset.
The terminal arm releases the last live subset exactly once. -/
theorem loop_drop_order (m : Methods) (g : Nfa) (slots : Nat) (bytes : ByteArray)
    (fuel offset visits : Nat) (ids : List Nat) (result : Result)
    (returned : (canonical.loop m g slots bytes fuel offset visits ids).result = some result) :
    visits ≤ result.visits ∧
    (canonical.loop m g slots bytes fuel offset visits ids).dropOrder =
      List.replicate (result.visits - visits) 10 ++ [finalDrop result] := by
  induction fuel generalizing offset visits ids with
  | zero => cases returned
  | succ fuel ih =>
    cases read : Subject.read bytes offset with
    | none =>
      rw [failed_read canonical m g slots bytes fuel offset visits ids read] at returned
      cases returned
    | some entry =>
      cases entry with
      | none =>
        rw [eof_path m g slots bytes fuel offset visits ids read] at returned ⊢
        cases tested : m.accept g ids with
        | none =>
          simp [acceptExit, tested, Path.result, Path.prepend, Except.toOption] at returned
        | some answer =>
          simp [acceptExit, tested, Path.result, Path.prepend, Except.toOption] at returned
          subst result
          simp [Path.dropOrder, Path.prepend, List.filterMap, Event.dropBlock, acceptExit, tested, finalDrop]
      | some pair =>
        rcases pair with ⟨ch, after⟩
        rw [scalar_path m g slots bytes fuel offset visits ids ch after read] at returned ⊢
        cases stepped : m.advance g slots ids ch with
        | none =>
          simp [stepped, Path.result, Path.prepend, Except.toOption] at returned
        | some new =>
          cases new with
          | nil =>
            simp [stepped, earlyExit, canonical, Path.result, Path.prepend, Except.toOption] at returned
            subst result
            simp [advanceEvents, earlyExit, List.filterMap, Event.dropBlock, Path.dropOrder,
              Path.prepend, finalDrop]
          | cons id rest =>
            simp only [stepped, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              result_prepend] at returned
            obtain ⟨lower, schedule⟩ := ih after (visits + 1) (id :: rest) returned
            have tally : result.visits - visits = result.visits - (visits + 1) + 1 := by omega
            refine ⟨by omega, ?_⟩
            change 10 :: (canonical.loop m g slots bytes fuel after (visits + 1) (id :: rest)).dropOrder = _
            simp only [schedule, tally, List.replicate_succ, List.cons_append]

private theorem visits_tick (visits : Nat) (o : Observation) :
    resultOf visits o.tick = resultOf (visits + 1) o := by
  rcases o with ⟨exit, seen⟩
  cases exit <;> simp [resultOf, Observation.tick, Nat.add_comm, Nat.add_left_comm]

theorem loop_exact (m : Methods) (g : Nfa) (slots : Nat) (s : String)
    (word : List Scalar) (fuel i visits : Nat) (ids : List Nat)
    (remaining : (sourceWord s).drop i = word) (room : word.length < fuel) :
    (canonical.loop m g slots s.toByteArray fuel (currentOffset s i) visits ids).result =
      (scanMethods m g slots word ids).map (resultOf visits) := by
  induction word generalizing fuel i visits ids with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [eof_path m g slots _ fuel _ _ _ (Subject.read_nil remaining), result_prepend]
      cases tested : m.accept g ids <;>
        simp [acceptExit, Path.result, Except.toOption, scanMethods, resultOf, tested]
  | cons ch rest ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [scalar_path m g slots _ fuel _ _ _ _ _ (Subject.read_cons remaining), result_prepend,
        result_prepend, scanMethods]
      cases stepped : m.advance g slots ids ch with
      | none => rfl
      | some new =>
        cases new with
        | nil => rfl
        | cons id more =>
          have later : (sourceWord s).drop (i + 1) = rest := by
            rw [← List.drop_drop, remaining]
            rfl
          have room' : rest.length < fuel := by simp at room; omega
          change (canonical.loop m g slots s.toByteArray fuel (currentOffset s (i + 1))
              (visits + 1) (id :: more)).result = _
          rw [ih fuel (i + 1) (visits + 1) (id :: more) later room']
          cases ran : scanMethods m g slots rest (id :: more) <;> simp [ran, visits_tick]

theorem execute_exact (m : Methods) (g : Nfa) (slots : Nat) (s : String) :
    (execute canonical m g slots s).result =
      MatchRelA4Matches.execute pinnedMatches m g slots (sourceWord s) := by
  rw [MatchRelA4Matches.execute_matches_refines, replayMethods, execute]
  cases m.start g slots with
  | none => rfl
  | some ids =>
    rw [result_prepend]
    have room : (sourceWord s).length < s.utf8ByteSize + 1 :=
      Nat.lt_succ_of_le (MatchRelA3Counters.scalar_count_le_utf8_bytes s)
    have progress := loop_exact m g slots s (sourceWord s) (s.utf8ByteSize + 1) 0 0 ids
      List.drop_zero room
    simpa only [(MatchRelA3ValidatorCalls.chars_start s).1, Option.bind_some] using progress

def checked {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat) (s : String) : Path :=
  execute c.program (EdgeRoute.methods c.edges) g slots s

theorem checked_matches {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat) (s : String) :
    (checked c g slots s).result =
      MatchRelA4Matches.execute c.validator.program (EdgeRoute.methods c.edges) g slots (sourceWord s) := by
  rw [checked, c.canonicalProgram, certified_program c.validator]
  exact execute_exact (EdgeRoute.methods c.edges) g slots s

theorem checked_drop_order {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat)
    (s : String) (result : Result) (returned : (checked c g slots s).result = some result) :
    (checked c g slots s).dropOrder = List.replicate result.visits 10 ++ [finalDrop result] := by
  rw [checked, c.canonicalProgram, execute] at returned ⊢
  cases started : (EdgeRoute.methods c.edges).start g slots with
  | none => simp [started, Path.result, Except.toOption] at returned
  | some ids =>
    simp only [started, result_prepend] at returned
    exact (loop_drop_order (EdgeRoute.methods c.edges) g slots s.toByteArray
      (s.utf8ByteSize + 1) 0 0 ids result returned).2

def replay {mir : String} (c : Certificate mir) (slots : Nat) : MatchRelA4ValidateDecode.Matches :=
  fun g subject => ((checked c g slots subject).result.bind Result.observe).map (·.exit.bit)

theorem replay_exact {mir : String} (c : Certificate mir) (slots : Nat) :
    replay c slots = replayFromMatches c.validator (EdgeRoute.methods c.edges) slots := by
  funext g subject
  simp only [replay, replayFromMatches, checked_matches]

/-- Replay substitution retains the full report update and its error path. -/
theorem report_validation {mir : String} (c : Certificate mir)
    (slots : Nat) (timing : MatchJSON.Measured) (record : MatchReport.Record)
    (g : Nfa) (subject : String) :
    MatchRelA4ValidateRefine.checkRecordWithDebug MatchRelG3Diagnostic.debugString
      (replay c slots) timing.validationMs record g subject =
      Report.validate (EdgeRoute.methods c.edges) timing g slots subject record := by
  rw [replay_exact]
  exact certified_report_validation c.validator (EdgeRoute.methods c.edges) slots timing record g subject


/-- The prepared worker and the report replay use the same checked NFA
methods. A refusal before report construction propagates through Option. -/
def analyzePrepared {files : PublicPin.Files} (cert : MatchExecution.Certificate files)
    (c : Certificate cert.base.report.text) (rs : RustNfaArena.Resources)
    (time : Public.Time) (cfg : MatchRelG3RawNfa.NativeConfig) (g : Nfa) (subject : String) :
    Option MatchPipeline.Analyzed := do
  let x := Public.invocation rs time.worker cfg g subject
  let actual ← (MatchExecution.execute cert.program (Seen.calls Public.collisions)
    (EdgeRoute.methods c.edges) x).toOption
  let validation : Option (MatchReport.Record × Except MatchRelA4ValidateDecode.Error Unit) := do
    let draft ← Report.draft cfg time.measured g subject actual.live.report
    let report := cert.base.report
    (decodedValidation report.report (replay c x.slots)
      (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
      (MatchRelA4ValidateRefine.ofRecord draft) g subject).map
        (fun updated => (MatchRelA4ValidateRefine.toRecord updated.1, updated.2))
  validation.map Except.ok

theorem analyze_prepared_exact {files : PublicPin.Files} (cert : MatchExecution.Certificate files)
    (c : Certificate cert.base.report.text) (rs : RustNfaArena.Resources)
    (time : Public.Time) (cfg : MatchRelG3RawNfa.NativeConfig) (g : Nfa) (subject : String) :
    analyzePrepared cert c rs time cfg g subject =
      MatchExecution.analyzePrepared cert (EdgeRoute.methods c.edges) rs time cfg g subject := by
  have same : replayFromMatches c.validator (EdgeRoute.methods c.edges) rs.stateSlots =
      replayFromMatches cert.base.report.validator (EdgeRoute.methods c.edges) rs.stateSlots := by
    funext graph text
    simp only [replayFromMatches, certified_program]
  unfold analyzePrepared MatchExecution.analyzePrepared MatchExecution.validate
  simp only [replay_exact, Public.invocation, same]

theorem prepared_agrees {files : PublicPin.Files} (cert : MatchExecution.Certificate files)
    (c : Certificate cert.base.report.text) (rs : RustNfaArena.Resources)
    (time : Public.Time) (cfg : MatchRelG3RawNfa.NativeConfig) (g : Nfa) (subject : String)
    (wf : RustNfaArena.NfaWF rs g) (room : g.states.length ≤ rs.stateSlots)
    (width : (sourceWord subject).length < 2^64) :
    analyzePrepared cert c rs time cfg g subject =
      MatchExecution.analyzePrepared cert cert.base.link rs time cfg g subject := by
  rw [analyze_prepared_exact]
  exact EdgeRoute.prepared_agrees cert c.edges rs time cfg g subject wf room width

end RegexRel.SourceMatch.Trust.IterationRoute
