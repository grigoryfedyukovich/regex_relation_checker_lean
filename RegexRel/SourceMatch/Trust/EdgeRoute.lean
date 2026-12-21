module

public import RegexRel.SourceMatch.Trust.GraphRoute

/-!
Execute the emitted `Nfa::step` bitmap initialization, the three target
operands, and the bitmap store. Each index is evaluated at its own call
site. Preserve the caller block prefix through a failed read, write,
capacity check or nested call. The model still uses the checked label and
closure calls, plus the ordinary vector, iterator and drop contracts.
Capacity refusal is a model resource stop at the push site.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.EdgeRoute

open RustNfaArena (Nfa Transition)
open RustNfaClosure (Worklist)
open Representatives (selectUnique)
open Artifact (rows)
open _root_.RegexRel.SourceMatch.Trust.Parser (literalBetween uniqueLine)
open GraphRoute (Input)

structure Program where
  fill : Bool
  lookupIndex : Input Nat
  writeIndex : Input Nat
  pushValue : Input Nat
  mark : Bool
  deriving DecidableEq, Repr

def canonical : Program := ⟨false, .loaded, .loaded, .loaded, true⟩

def field := "copy ((*_23).1: usize)"
def fillLead := "_4 = std::vec::from_elem::<bool>(const "
def fillTail := ", move _5) -> [return: bb2, unwind unreachable];"
def storeLead := "(*_30) = const "

def operand : Input Nat → String
  | .loaded => field
  | .constant n => "const " ++ toString n ++ "_usize"

def Program.body (p : Program) : NfaPin.Body :=
  let body := NfaPin.body3
  let code := body.code.mapIdx fun i b =>
    match i with
    | 1 => {b with exit := .call (fillLead ++ toString p.fill ++ ", move _5)") 2}
    | 16 => {b with locals := ["_28 = &_4;", "_29 = " ++ operand p.lookupIndex ++ ";"]}
    | 18 => {b with locals := ["_31 = &mut _4;", "_32 = " ++ operand p.writeIndex ++ ";"]}
    | 19 => {b with locals := [storeLead ++ toString p.mark ++ ";",
        "_34 = &mut _7;", "_35 = " ++ operand p.pushValue ++ ";"]}
    | _ => b
  {body with code := code}

def Program.render (p : Program) : String := p.body.render

def readOperand (text : String) : Option (Input Nat) :=
  if text = field then some .loaded
  else do
    let literal ← literalBetween text "const " "_usize"
    let index ← literal.toNat?
    guard (index < 2^64)
    return .constant index

def readIndex (lines : List String) (dst : String) : Option (Input Nat) := do
  let lead := "        " ++ dst ++ " = "
  readOperand (← literalBetween (← uniqueLine lines lead) lead ";")

def readOperands (body : String) : Option Program := do
  let ls := rows body
  return ⟨← Closure.bit ls fillLead fillTail, ← readIndex ls "_29",
    ← readIndex ls "_32", ← readIndex ls "_35", ← Closure.bit ls storeLead ";"⟩

def readBody (body : String) : Option Program := do
  let p ← readOperands body
  guard (p.render == body)
  return p

def candidate (mir : String) : Option Program := do
  let body ← selectUnique (rows mir) NfaPin.body3.signature
  readBody body

theorem readBody_sound {body : String} {p : Program} (read : readBody body = some p) :
    p.render = body := by
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, test, output⟩ := Option.bind_eq_some_iff.mp tail
  cases output
  simpa [guard] using test

theorem candidate_sound {mir : String} {p : Program} (read : candidate mir = some p) :
    selectUnique (rows mir) NfaPin.body3.signature = some p.render := by
  obtain ⟨body, selected, decoded⟩ := Option.bind_eq_some_iff.mp read
  rw [readBody_sound decoded]
  exact selected

set_option maxRecDepth 4096 in
theorem render_canonical : canonical.render = NfaPin.body3.render :=
  congrArg NfaPin.Body.render (show canonical.body = NfaPin.body3 from rfl)

structure Certificate (mir : String) where
  graph : GraphRoute.Certificate mir
  program : Program
  decoded : candidate mir = some program
  canonicalProgram : program = canonical

def decode (mir : String) : Option (Certificate mir) := do
  match read : candidate mir with
  | none => none
  | some program =>
    if eq : program = canonical then
      let graph ← GraphRoute.decode mir
      return ⟨graph, program, read, eq⟩
    else none

theorem checked_body {mir : String} (c : Certificate mir) :
    selectUnique (rows mir) NfaPin.body3.signature = some NfaPin.body3.render := by
  rw [candidate_sound c.decoded, c.canonicalProgram, render_canonical]

inductive Fault where
  | origin (id : Nat)
  | label
  | readFlag (id : Nat)
  | writeFlag (id : Nat)
  | pushCapacity (slots : Nat)
  | closure
  deriving DecidableEq, Repr

structure Path (α : Type) where
  blocks : List Nat
  outcome : Except Fault α
  deriving Repr

def Path.result (p : Path α) : Option α := p.outcome.toOption

def Path.prepend (blocks : List Nat) (p : Path α) : Path α :=
  ⟨blocks ++ p.blocks, p.outcome⟩

def Path.follow (p : Path α) (next : α → Path β) : Path β :=
  match p.outcome with
  | .ok value => (next value).prepend p.blocks
  | .error reason => ⟨p.blocks, .error reason⟩

@[simp] private theorem result_prepend (p : Path α) (blocks : List Nat) :
    (p.prepend blocks).result = p.result := rfl

@[simp] private theorem result_follow (p : Path α) (next : α → Path β) :
    (p.follow next).result = p.result.bind (fun value => (next value).result) := by
  cases p with
  | mk blocks outcome => cases outcome <;> rfl

/-- Entry at bb14 after the inner iterator supplied a transition. A label
miss stops before any bitmap indexing. Both distinct index calls precede
the assignment and the vector push at bb19. Pending targets are reversed. -/
def Program.visit (p : Program) (calls : AdvanceCalls) (slots : Nat)
    (scalar : Scalar) (edge : Transition) (frame : Worklist) : Path Worklist :=
  match calls.contains edge.label scalar with
  | none => ⟨[14], .error .label⟩
  | some false => ⟨[14,15], .ok frame⟩
  | some true =>
    let read := p.lookupIndex.read edge.target
    match frame.marks[read]? with
    | none => ⟨[14,15,16], .error (.readFlag read)⟩
    | some true => ⟨[14,15,16,17], .ok frame⟩
    | some false =>
      let write := p.writeIndex.read edge.target
      match frame.marks[write]? with
      | none => ⟨[14,15,16,17,18], .error (.writeFlag write)⟩
      | some _ =>
        let marked := frame.marks.set write p.mark
        let value := p.pushValue.read edge.target
        if frame.pending.length < slots then
          ⟨[14,15,16,17,18,19], .ok ⟨marked, value :: frame.pending⟩⟩
        else ⟨[14,15,16,17,18,19], .error (.pushCapacity slots)⟩

def Program.scan (p : Program) (calls : AdvanceCalls) (slots : Nat) (scalar : Scalar) :
    List Transition → Worklist → Path Worklist
  | [], frame => ⟨[12,13], .ok frame⟩
  | edge :: rest, frame =>
    ((p.visit calls slots scalar edge frame).follow (p.scan calls slots scalar rest)).prepend [12,13]

def Program.collect (p : Program) (calls : AdvanceCalls) (g : Nfa) (slots : Nat) (scalar : Scalar) :
    List Nat → Worklist → Path Worklist
  | [], frame => ⟨[5,6], .ok frame⟩
  | origin :: rest, frame =>
    match g.states[origin]? with
    | none => ⟨[5,6,8], .error (.origin origin)⟩
    | some row =>
      ((p.scan calls slots scalar row.transitions frame).follow
        (p.collect calls g slots scalar rest)).prepend [5,6,8,10,11]

/-- The owned target list is moved to closure in push order. Drop and return
are reached only when that call returns. The trace is local to the caller. -/
def execute (p : Program) (calls : AdvanceCalls) (g : Nfa) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) : Path (List Nat) :=
  let collected := p.collect calls g slots scalar ids ⟨List.replicate g.states.length p.fill, []⟩
  let finished := collected.follow fun frame =>
    match calls.close g slots frame.pending.reverse with
    | none => ⟨[9], .error .closure⟩
    | some ids => ⟨[9,20,21], .ok ids⟩
  finished.prepend [0,1,2,3,4]


/-- Adjacency against the emitted exit table. A prefix may finish at a
call that failed before its normal continuation. -/
def follows : Nat → List Nat → Nat → Bool
  | first, [], last => first == last
  | first, next :: rest, last =>
    (NfaPin.succ 3 first).contains next && follows next rest last

private theorem follows_append {first mid last : Nat} {xs ys : List Nat}
    (before : follows first xs mid = true) (after : follows mid ys last = true) :
    follows first (xs ++ ys) last = true := by
  induction xs generalizing first with
  | nil =>
    have eq : first = mid := by simpa [follows] using before
    subst first
    exact after
  | cons next rest ih =>
    obtain ⟨edge, tail⟩ := Bool.and_eq_true_iff.mp before
    exact Bool.and_eq_true_iff.mpr ⟨edge, ih tail⟩

private def Ends (p : Path α) (start : Nat) (resume : α → Nat → Prop) : Prop :=
  ∃ last, follows start p.blocks last = true ∧
    ∀ value, p.outcome = .ok value → resume value last

private theorem Ends.prepend {p : Path α} {start mid : Nat}
    {resume : α → Nat → Prop} {tr : List Nat}
    (prefixPath : follows start tr mid = true) (tail : Ends p mid resume) :
    Ends (p.prepend tr) start resume := by
  obtain ⟨last, arrived, success⟩ := tail
  exact ⟨last, follows_append prefixPath arrived, success⟩

private theorem Ends.follow {p : Path α} {next : α → Path β} {start : Nat}
    {resume : α → Nat → Prop} {done : β → Nat → Prop}
    (earlier : Ends p start resume) (later : ∀ value mid, resume value mid → Ends (next value) mid done) :
    Ends (p.follow next) start done := by
  obtain ⟨mid, arrived, success⟩ := earlier
  cases outcome : p.outcome with
  | error err =>
    refine ⟨mid, ?_, ?_⟩
    · simpa [Path.follow, outcome] using arrived
    · simp [Path.follow, outcome]
  | ok value =>
    have completed := Ends.prepend arrived (later value mid (success value (by simp only [outcome])))
    simpa only [Path.follow, outcome] using completed

private def toward (next : Nat) (_ : α) (last : Nat) : Prop :=
  (NfaPin.succ 3 last).contains next = true

private theorem visit_ends (p : Program) (calls : AdvanceCalls) (slots : Nat)
    (scalar : Scalar) (edge : Transition) (frame : Worklist) :
    Ends (p.visit calls slots scalar edge frame) 13 (toward 12) := by
  unfold Program.visit
  cases hit : calls.contains edge.label scalar with
  | none => exact ⟨14, rfl, by simp⟩
  | some answer =>
    cases answer with
    | false => exact ⟨15, rfl, fun _ _ => rfl⟩
    | true =>
      cases seen : frame.marks[p.lookupIndex.read edge.target]? with
      | none =>
        simp only [seen]
        exact ⟨16, rfl, by simp⟩
      | some marked =>
        simp only [seen]
        cases marked with
        | true => exact ⟨17, rfl, fun _ _ => rfl⟩
        | false =>
          cases write : frame.marks[p.writeIndex.read edge.target]? with
          | none => exact ⟨18, rfl, by simp⟩
          | some _ =>
            by_cases room : frame.pending.length < slots
            · simp only [room, ↓reduceIte]
              exact ⟨19, rfl, fun _ _ => rfl⟩
            · simp only [room, ↓reduceIte]
              exact ⟨19, rfl, by simp⟩

private theorem scan_ends (p : Program) (calls : AdvanceCalls) (slots : Nat)
    (scalar : Scalar) (edges : List Transition) (frame : Worklist)
    (prev : Nat) (entered : (NfaPin.succ 3 prev).contains 12 = true) :
    Ends (p.scan calls slots scalar edges frame) prev (toward 5) := by
  induction edges generalizing frame prev with
  | nil =>
    exact ⟨13, Bool.and_eq_true_iff.mpr ⟨entered, rfl⟩, fun _ _ => rfl⟩
  | cons edge rest ih =>
    rw [Program.scan]
    have poll : follows prev [12,13] 13 = true := Bool.and_eq_true_iff.mpr ⟨entered, rfl⟩
    refine Ends.prepend poll (Ends.follow (visit_ends p calls slots scalar edge frame) ?_)
    exact ih

private theorem collect_ends (p : Program) (calls : AdvanceCalls) (g : Nfa) (slots : Nat)
    (scalar : Scalar) (ids : List Nat) (frame : Worklist)
    (prev : Nat) (entered : (NfaPin.succ 3 prev).contains 5 = true) :
    Ends (p.collect calls g slots scalar ids frame) prev (toward 9) := by
  induction ids generalizing frame prev with
  | nil =>
    exact ⟨6, Bool.and_eq_true_iff.mpr ⟨entered, rfl⟩, fun _ _ => rfl⟩
  | cons origin rest ih =>
    rw [Program.collect]
    cases read : g.states[origin]? with
    | none =>
      exact ⟨8, Bool.and_eq_true_iff.mpr ⟨entered, rfl⟩, by simp⟩
    | some row =>
      have enterRow : follows prev [5,6,8,10,11] 11 = true :=
        Bool.and_eq_true_iff.mpr ⟨entered, rfl⟩
      refine Ends.prepend enterRow (Ends.follow (scan_ends p calls slots scalar row.transitions frame 11 rfl) ?_)
      exact ih

/-- The caller trace follows admitted block successors up to its final
entered block. When the caller returns, the trace ends at bb21. -/
theorem follows_caller (p : Program) (calls : AdvanceCalls) (g : Nfa) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) :
    ∃ last, follows 0 (execute p calls g slots ids scalar).blocks.tail last = true ∧
      ((execute p calls g slots ids scalar).result.isSome = true → last = 21) := by
  have route : Ends
      (((p.collect calls g slots scalar ids ⟨List.replicate g.states.length p.fill, []⟩).follow
        (fun frame =>
          match calls.close g slots frame.pending.reverse with
          | none => ⟨[9], .error .closure⟩
          | some result => ⟨[9,20,21], .ok result⟩)).prepend [1,2,3,4])
      0 (fun (_ : List Nat) last => last = 21) := by
    refine Ends.prepend rfl (Ends.follow (collect_ends p calls g slots scalar ids _ 4 rfl) ?_)
    intro frame prev resume
    cases closed : calls.close g slots frame.pending.reverse with
    | none =>
      exact ⟨9, Bool.and_eq_true_iff.mpr ⟨resume, rfl⟩, by simp⟩
    | some result =>
      exact ⟨21, Bool.and_eq_true_iff.mpr ⟨resume, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨last, walked, success⟩ := route
  refine ⟨last, walked, ?_⟩
  cases result : (execute p calls g slots ids scalar).outcome with
  | error err => simp [Path.result, result, Except.toOption]
  | ok value => exact fun _ => success value result

theorem visit_exact (calls : AdvanceCalls) (slots : Nat)
    (scalar : Scalar) (edge : Transition) (frame : Worklist) :
    (canonical.visit calls slots scalar edge frame).result =
      pinnedAdvance.visit calls slots scalar edge frame := by
  cases hit : calls.contains edge.label scalar with
  | none => simp [Program.visit, AdvancePlan.visit, hit, Path.result, Except.toOption]
  | some answer =>
    cases answer with
    | false =>
      simp [Program.visit, AdvancePlan.visit, hit, Path.result, Except.toOption, pinnedAdvance, BoolEdges.select]
    | true =>
      cases seen : frame.marks[edge.target]? with
      | none =>
        simp [Program.visit, AdvancePlan.visit, hit, Path.result, Except.toOption, pinnedAdvance,
          BoolEdges.select, canonical, Input.read, seen]
      | some marked =>
        cases marked <;> by_cases room : frame.pending.length < slots <;>
          simp [Program.visit, AdvancePlan.visit, hit, Path.result, Except.toOption, pinnedAdvance,
            BoolEdges.select, canonical, Input.read, seen, guard, room]

theorem scan_exact (calls : AdvanceCalls) (slots : Nat) (scalar : Scalar)
    (edges : List Transition) (frame : Worklist) :
    (canonical.scan calls slots scalar edges frame).result =
      pinnedAdvance.scan calls slots scalar edges frame := by
  induction edges generalizing frame with
  | nil => rfl
  | cons edge rest ih =>
    rw [Program.scan, result_prepend, result_follow, visit_exact]
    simp only [ih]
    rfl

theorem collect_exact (calls : AdvanceCalls) (g : Nfa) (slots : Nat) (scalar : Scalar)
    (ids : List Nat) (frame : Worklist) :
    (canonical.collect calls g slots scalar ids frame).result =
      pinnedAdvance.collect calls g slots scalar ids frame := by
  induction ids generalizing frame with
  | nil => rfl
  | cons origin rest ih =>
    rw [Program.collect, AdvancePlan.collect]
    cases read : g.states[origin]? with
    | none => simp [Path.result, Except.toOption, pinnedAdvance, guard]
    | some row => simp [scan_exact, ih, pinnedAdvance, guard]

theorem execute_exact {source} (cert : AdvanceCertificate source) (calls : AdvanceCalls)
    (g : Nfa) (slots : Nat) (ids : List Nat) (scalar : Scalar) :
    (execute canonical calls g slots ids scalar).result =
      checkedAdvance cert calls g slots ids scalar := by
  unfold execute checkedAdvance AdvancePlan.seeds
  rw [result_prepend, result_follow, collect_exact, cert.plan_eq]
  simp only [canonical]
  cases pinnedAdvance.collect calls g slots scalar ids ⟨List.replicate g.states.length false, []⟩ with
  | none => rfl
  | some frame =>
    simp only [Option.bind_some, Option.map_some]
    cases calls.close g slots frame.pending.reverse <;> rfl

def checked {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) : Path (List Nat) :=
  execute c.program (GraphRoute.calls c.graph) g slots ids scalar

theorem checked_step {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) :
    (checked c g slots ids scalar).result = GraphRoute.step c.graph g slots ids scalar := by
  unfold checked GraphRoute.step
  rw [c.canonicalProgram]
  exact execute_exact c.graph.methods.advance (GraphRoute.calls c.graph) g slots ids scalar

def methods {mir : String} (c : Certificate mir) : MatchRelA4Matches.Methods :=
  ⟨GraphRoute.start c.graph, fun g slots ids scalar => (checked c g slots ids scalar).result,
    NfaServices.accept c.graph.methods⟩

theorem methods_equal {mir : String} (c : Certificate mir) : methods c = GraphRoute.methods c.graph := by
  have run : (fun g slots ids scalar => (checked c g slots ids scalar).result) = GraphRoute.step c.graph :=
    funext fun g => funext fun slots => funext fun ids => funext fun scalar => checked_step c g slots ids scalar
  simp only [methods, GraphRoute.methods, run]

theorem methods_agree {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat) :
    MatchRelC3Timed.CallsAgree (methods c) g slots := by
  rw [methods_equal]
  exact GraphRoute.methods_agree c.graph g slots

/-- Substitute the checked caller at every step of the prepared Match
worker and validator on the same admitted library image. -/
theorem prepared_agrees {files : PublicPin.Files} (cert : MatchExecution.Certificate files)
    (c : Certificate cert.base.report.text) (rs : RustNfaArena.Resources) (time : Public.Time)
    (cfg : MatchRelG3RawNfa.NativeConfig) (g : Nfa) (input : String)
    (wf : RustNfaArena.NfaWF rs g) (room : g.states.length ≤ rs.stateSlots)
    (width : (RustPublicParsedMatch.sourceWord input).length < 2^64) :
    MatchExecution.analyzePrepared cert (methods c) rs time cfg g input =
      MatchExecution.analyzePrepared cert cert.base.link rs time cfg g input := by
  rw [methods_equal]
  exact GraphRoute.prepared_agrees cert c.graph rs time cfg g input wf room width

end RegexRel.SourceMatch.Trust.EdgeRoute
