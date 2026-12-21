module

public import RegexRel.SourceMatch.Trust.Closure
public import RegexRel.SourceMatch.Trust.MatchExecution

/-!
The epsilon worklist's output iterator consumes the visited vector. Its first-party
callback loads the fields of the enumerated pair, then passes the Boolean and index
to `bool::then_some`. Interpret those operands and substitute the callback into both
the singleton and owned-target paths. Vec moves, enumerate, filter_map and collect
have their ordinary forward-iteration contracts. Allocation, machine representation
of the bitmap and indices, and execution inside the standard library remain external.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.GraphRoute

open Artifact (rows)
open Epsilon (Frame Initial)
open RustNfaArena (Nfa NfaWF)
open Closure (Path)
open Representatives (selectUnique)
open _root_.RegexRel.SourceMatch.Trust.Parser (literalBetween)
open MatchRelC3Timed (CallsAgree)

inductive Input (α : Type) where
  | loaded
  | constant (value : α)
  deriving DecidableEq, Repr

def Input.read (input : Input α) (value : α) : α :=
  match input with
  | .loaded => value
  | .constant other => other

structure Callback where
  included : Input Bool
  state : Input Nat
  deriving DecidableEq, Repr

namespace Callback

def canonical : Callback := ⟨.loaded, .loaded⟩

def boolOperand : Input Bool → String
  | .loaded => "copy _4"
  | .constant b => "const " ++ toString b

def indexOperand : Input Nat → String
  | .loaded => "copy _3"
  | .constant n => "const " ++ toString n ++ "_usize"

def callPrefix := "_0 = core::bool::<impl bool>::then_some::<usize>("
def returnSuffix := ") -> [return: bb1, unwind unreachable];"

def render (p : Callback) : String :=
  let body := NfaPin.body2
  let call := callPrefix ++ boolOperand p.included ++ ", " ++ indexOperand p.state ++ ")"
  let updated : NfaPin.Body := {body with code := body.code.mapIdx (fun i block =>
    if i = 0 then {block with exit := .call call 1} else block)}
  updated.render

def readBool : String → Option (Input Bool)
  | "copy _4" => some .loaded
  | "const true" => some (.constant true)
  | "const false" => some (.constant false)
  | _ => none

def readIndex (operand : String) : Option (Input Nat) :=
  if operand = "copy _3" then some .loaded
  else do
    let n ← literalBetween operand "const " "_usize"
    let value ← n.toNat?
    guard (value < 2^64)
    pure (.constant value)

/-- Field types, tuple projections and both local destinations are fixed by
the round trip. Only the two typed arguments of the call may vary. -/
def readBody (body : String) : Option Callback := do
  let lead := "        " ++ callPrefix
  let call ← _root_.RegexRel.SourceMatch.Trust.Parser.uniqueLine (rows body) lead
  let text ← literalBetween call lead returnSuffix
  let [included, state] := text.splitOn ", " | none
  let p : Callback := ⟨← readBool included, ← readIndex state⟩
  guard (render p == body)
  return p

def read (mir : String) : Option Callback := do
  let body ← selectUnique (rows mir) NfaPin.body2.signature
  readBody body

theorem readBody_sound {body : String} {p : Callback} (parsed : readBody body = some p) :
    p.render = body := by
  unfold readBody at parsed
  obtain ⟨line, _, rest⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨text, _, decoded⟩ := Option.bind_eq_some_iff.mp rest
  generalize text.splitOn ", " = fields at decoded
  rcases fields with _ | ⟨a, _ | ⟨b, _ | ⟨c, more⟩⟩⟩ <;> try contradiction
  obtain ⟨included, _, more⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨state, _, more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_, check, same⟩ := Option.bind_eq_some_iff.mp more
  cases same
  simpa [guard] using check

theorem read_sound {mir : String} {p : Callback} (parsed : read mir = some p) :
    selectUnique (rows mir) NfaPin.body2.signature = some p.render := by
  obtain ⟨body, selected, decoded⟩ := Option.bind_eq_some_iff.mp parsed
  rw [readBody_sound decoded]
  exact selected

set_option maxRecDepth 4096 in
theorem render_canonical : render canonical = NfaPin.body2.render := rfl

/-- Keep the decoded Boolean and state separate. Reading the first pair
field into _3 and the second into _4 precedes the call at bb0. -/
def invoke (p : Callback) (pair : Nat × Bool) : Option Nat :=
  let state := pair.1
  let included := pair.2
  if p.included.read included then some (p.state.read state) else none

theorem invoke_canonical (id : Nat) (bit : Bool) :
    invoke canonical (id, bit) = Epsilon.keep (id, bit) := rfl

end Callback

structure Event where
  state : Nat
  flag : Bool
  result : Option Nat
  deriving DecidableEq, Repr

/-- The callback entry and return both occur on each item, including a
false flag. These labels are local to the callback body. -/
def Event.blocks (_ : Event) : List Nat := [0, 1]

def enumerate (p : Callback) (id : Nat) : List Bool → List Event
  | [] => []
  | bit :: rest => ⟨id, bit, p.invoke (id, bit)⟩ :: enumerate p (id + 1) rest

theorem enumerate_flags (p : Callback) (base : Nat) (flags : List Bool) :
    (enumerate p base flags).map (fun e => (e.flag, e.state)) = flags.zipIdx base := by
  induction flags generalizing base with
  | nil => rfl
  | cons bit rest ih => simp [enumerate, List.zipIdx_cons, ih]

theorem enumerate_exact (base : Nat) (flags : List Bool) :
    (enumerate Callback.canonical base flags).filterMap Event.result =
      Epsilon.enumerate base flags := by
  induction flags generalizing base with
  | nil => rfl
  | cons bit rest ih =>
    rw [enumerate, List.filterMap_cons, Callback.invoke_canonical, ih]
    have eq : Epsilon.enumerate base (bit :: rest) =
        List.filterMap (fun pair => Epsilon.keep (pair.2, pair.1))
          ((bit, base) :: rest.zipIdx (base + 1)) := by
      unfold Epsilon.enumerate
      rw [List.zipIdx_cons]
    rw [eq, List.filterMap_cons]
    rfl

theorem enumerate_block_count (p : Callback) (base : Nat) (flags : List Bool) :
    ((enumerate p base flags).flatMap Event.blocks).length = 2 * flags.length := by
  induction flags generalizing base with
  | nil => rfl
  | cons bit rest ih =>
    simp only [enumerate, List.flatMap_cons, List.length_append, Event.blocks, List.length_cons,
      List.length_nil, ih]
    omega

/-- Keep the callback trace alongside the output. The path's own labels
belong to the enclosing closure body and retain their original numbering. -/
structure Collected where
  ids : List Nat
  calls : List Event
  deriving DecidableEq, Repr

def finish (p : Callback) (w : Frame) : Path Collected :=
  let trace := enumerate p 0 w.flags.toList
  .done [25,26,27,28,29] ⟨trace.filterMap Event.result, trace⟩

def project : Path Collected → Path (List Nat)
  | .done tr result => .done tr result.ids
  | .fault tr block e => .fault tr block e
  | .unsupported => .unsupported

theorem project_prepend (r : Path Collected) (tr : List Nat) :
    project (r.prepend tr) = (project r).prepend tr := by cases r <;> rfl

theorem project_continue (r : Path α) (f : α → Path Collected) :
    project (r.continueWith f) = r.continueWith (fun x => project (f x)) := by
  cases r with
  | done tr x => exact project_prepend (f x) tr
  | fault => rfl
  | unsupported => rfl

theorem finish_exact (w : Frame) :
    project (finish Callback.canonical w) = Closure.finish w := by
  rw [Closure.finish_exact]
  simp only [finish, project, enumerate_exact]
  rfl

structure Program where
  closure : Closure.Program
  callback : Callback
  deriving DecidableEq, Repr

/-- The admission procedure below binds canonical MIR. This separate reader
permits comparing edited operands through the same executable projection. -/
def candidate (mir : String) : Option Program := do
  let source := rows mir
  let closure ← selectUnique source NfaPin.body1.signature
  return ⟨← Closure.readProgram closure, ← Callback.read mir⟩

def execute (p : Program) (g : Nfa) (slots : Nat) (initial : Initial) : Path Collected :=
  let n := g.states.toArray.size
  let fresh : Frame := ⟨Array.replicate n p.closure.fill, #[]⟩
  let seeded := Closure.scan p.closure .seed slots initial.iter fresh
  ((seeded.continueWith (Closure.drain p.closure g slots n)).continueWith (finish p.callback)).prepend
    [1,2,3,4,5]

def run (p : Program) (g : Nfa) (slots : Nat) (initial : Initial) : Option (List Nat) :=
  (project (execute p g slots initial)).result

structure Certificate (mir : String) where
  methods : NfaServices.Certificate mir
  program : Program
  closureDecoded : Closure.decode mir = some program.closure
  callbackDecoded : Callback.read mir = some program.callback
  callbackCanonical : program.callback = Callback.canonical

/-- Decode the NFA methods and closure body on one image, and read the
callback instructions from that image. -/
def decode (mir : String) : Option (Certificate mir) := do
  let methods ← NfaServices.decode mir
  match h : Closure.decode mir with
  | none => none
  | some closure =>
    match cb : Callback.read mir with
    | none => none
    | some p =>
      if eq : p = Callback.canonical then
        return ⟨methods, ⟨closure, p⟩, h, cb, eq⟩
      else none

theorem execute_project {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat)
    (initial : Initial) :
    project (execute c.program g slots initial) = Closure.execute c.program.closure g slots initial := by
  simp only [execute, Closure.execute, project_prepend, project_continue, c.callbackCanonical,
    finish_exact]

/-- Faults and the caller's basic-block trace agree, as well as the
normally collected subset. -/
theorem execute_exact {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat)
    (initial : Initial) :
    project (execute c.program g slots initial) = Closure.erase (Epsilon.call g slots initial) :=
  (execute_project c g slots initial).trans (Closure.execute_exact c.closureDecoded g slots initial)

theorem run_exact {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat)
    (initial : Initial) :
    run c.program g slots initial = RustNfaSubset.closureSubset g slots initial.iter := by
  rw [run, execute_project c]
  exact Closure.run_exact c.closureDecoded g slots initial

private theorem visit_size (site : Epsilon.Site) {slots id : Nat} {w v : Frame}
    (h : (Epsilon.visit site slots id w).result = some v) : v.flags.size = w.flags.size := by
  cases read : w.flags[id]? with
  | none => simp [Epsilon.visit, read, Epsilon.Run.result] at h
  | some bit =>
    cases bit with
    | true =>
      simp [Epsilon.visit, read, Epsilon.Run.result] at h
      subst v
      rfl
    | false =>
      by_cases room : w.pending.size < slots
      · simp [Epsilon.visit, read, room, Epsilon.Run.result] at h
        subst v
        simp
      · simp [Epsilon.visit, read, room, Epsilon.Run.result] at h

private theorem scan_size (site : Epsilon.Site) {slots : Nat} {ids : List Nat} {w v : Frame}
    (h : (Epsilon.scan site slots ids w).result = some v) : v.flags.size = w.flags.size := by
  induction ids generalizing w with
  | nil =>
    have eq : w = v := Option.some.inj h
    rw [eq]
  | cons id rest ih =>
    rw [Epsilon.scan] at h
    obtain ⟨middle, here, tail, _⟩ := Epsilon.Run.split_success h
    exact (ih tail).trans (visit_size site here)

private theorem drain_size (g : Nfa) {slots fuel : Nat} {w v : Frame}
    (h : (Epsilon.drain g slots fuel w).result = some v) : v.flags.size = w.flags.size := by
  induction fuel generalizing w with
  | zero =>
    by_cases empty : w.pending.size = 0
    · simp [Epsilon.drain, empty, Epsilon.Run.result] at h
      subst v
      rfl
    · simp [Epsilon.drain, empty, Epsilon.Run.result] at h
  | succ fuel ih =>
    rw [Epsilon.drain] at h
    cases popped : MatchRelA4ClosureStorage.arrayPop w.pending with
    | none =>
      simp [popped, Epsilon.Run.result] at h
      subst v
      rfl
    | some pair =>
      obtain ⟨id, rest⟩ := pair
      rw [popped] at h
      cases rowAt : g.states.toArray[id]? with
      | none => simp [rowAt, Epsilon.Run.result] at h
      | some row =>
        simp only [rowAt] at h
        erw [Epsilon.Run.prepend_result] at h
        obtain ⟨middle, scanned, drained, _⟩ := Epsilon.Run.split_success h
        have preserved := scan_size .target scanned
        exact (ih drained).trans preserved

/-- In a completed call the consumed bitmap still spans exactly the arena.
A callback is supplied once for each of its entries in increasing index
order, even when no state survives the filter. -/
theorem completed_bitmap {mir : String} (c : Certificate mir) {g : Nfa} {slots : Nat}
    {initial : Initial} {tr : List Nat} {out : Collected}
    (done : execute c.program g slots initial = .done tr out) :
    ∃ flags : List Bool, flags.length = g.states.length ∧
      out.calls = enumerate Callback.canonical 0 flags ∧
      out.ids = Epsilon.enumerate 0 flags := by
  have prog := (Closure.decode_exact c.closureDecoded).1
  let n := g.states.toArray.size
  let fresh : Frame := ⟨Array.replicate n c.program.closure.fill, #[]⟩
  change (((Closure.scan c.program.closure .seed slots initial.iter fresh).continueWith
    (Closure.drain c.program.closure g slots n)).continueWith (finish c.program.callback)).prepend
    [1,2,3,4,5] = _ at done
  cases scanned : Closure.scan c.program.closure .seed slots initial.iter fresh with
  | unsupported => simp [scanned, Path.continueWith, Path.prepend] at done
  | fault => simp [scanned, Path.continueWith, Path.prepend] at done
  | done seedTrace seeded =>
    cases drained : Closure.drain c.program.closure g slots n seeded with
    | unsupported => simp [scanned, drained, Path.continueWith, Path.prepend] at done
    | fault => simp [scanned, drained, Path.continueWith, Path.prepend] at done
    | done drainTrace completed =>
      have scannedResult : (Epsilon.scan .seed slots initial.iter fresh).result = some seeded := by
        rw [prog, Closure.scan_exact] at scanned
        rw [← Closure.erase_result, scanned]
        rfl
      have drainedResult : (Epsilon.drain g slots n seeded).result = some completed := by
        rw [prog, Closure.drain_exact] at drained
        rw [← Closure.erase_result, drained]
        rfl
      have size : completed.flags.toList.length = g.states.length := by
        rw [Array.length_toList, drain_size g drainedResult, scan_size .seed scannedResult]
        simp [fresh, n]
      simp only [scanned, drained, Path.continueWith, Path.prepend, finish, c.callbackCanonical,
        Path.done.injEq] at done
      obtain ⟨_, rfl⟩ := done
      exact ⟨completed.flags.toList, size, rfl, enumerate_exact _ _⟩

theorem callback_indices {mir : String} (c : Certificate mir) {g : Nfa} {slots : Nat}
    {initial : Initial} {tr : List Nat} {out : Collected}
    (done : execute c.program g slots initial = .done tr out) :
    out.calls.map Event.state = List.range g.states.length := by
  obtain ⟨bits, size, provided, _⟩ := completed_bitmap c done
  rw [provided]
  have order := congrArg (List.map Prod.snd) (enumerate_flags Callback.canonical 0 bits)
  simpa only [List.map_map, Function.comp_def, List.zipIdx_map_snd, size, ← List.range_eq_range']
    using order

/-- Extend the inherited projected cost with the callback's two blocks per
arena row. The main-body trace and the local callback trace use separate
body labels. The equality charges no library-internal blocks. -/
theorem callback_cost {mir : String} (c : Certificate mir) {g : Nfa} {slots : Nat}
    {initial : Initial} {tr : List Nat} {out : Collected}
    (done : execute c.program g slots initial = .done tr out) :
    tr.length + (out.calls.flatMap Event.blocks).length =
      15 + 4 * initial.iter.length + 9 * out.ids.length +
        4 * Closure.edgesFrom g out.ids + 2 * g.states.length := by
  obtain ⟨flags, size, trace, _⟩ := completed_bitmap c done
  have projected := execute_project c g slots initial
  rw [done] at projected
  have success : Closure.run c.program.closure g slots initial = some out.ids :=
    congrArg Path.result projected.symm
  have mainTrace : (Closure.execute c.program.closure g slots initial).trace = tr :=
    congrArg Path.trace projected.symm
  obtain ⟨_, cost⟩ := Closure.exact_cost c.closureDecoded success
  rw [trace, enumerate_block_count, size, ← mainTrace, cost]

def start {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat) :=
  c.methods.start.program.run (fun graph cap seed =>
    run c.program graph cap (.singleton seed)) g slots

def calls {mir : String} (c : Certificate mir) : AdvanceCalls where
  contains := NfaServices.intervalLookup Representatives.canonical.lookup
  close := fun graph slots seeds => run c.program graph slots (.owned seeds.toArray)

def step {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat)
    (ids : List Nat) (letter : Scalar) :=
  checkedAdvance c.methods.advance (calls c) g slots ids letter

theorem start_exact {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat) :
    start c g slots = RustNfaStep.startSubset g slots := by
  rw [start, certified_start_primitive, run_exact c]
  rfl

theorem calls_exact {mir : String} (c : Certificate mir) : (calls c).Agree := by
  refine ⟨(NfaServices.calls_exact c.methods).contains, ?_⟩
  intro g slots seeds
  change run c.program g slots (.owned seeds.toArray) = _
  rw [run_exact c]
  simp [Initial.iter]

theorem step_exact {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat)
    (ids : List Nat) (letter : Scalar) :
    step c g slots ids letter = RustNfaStep.step g slots ids letter :=
  checked_advance_eq c.methods.advance (calls c) (calls_exact c) g slots ids letter

theorem start_semantic {mir : String} (c : Certificate mir) {rs : RustNfaArena.Resources}
    {g : Nfa} (wf : NfaWF rs g) (slots : Nat) (room : g.states.length ≤ slots) :
    ∃ ids, start c g slots = some ids ∧ RustNfaSubset.Canonical g.states.length ids ∧
      RustNfaStep.represented g ids = (RustNfaArena.interpret g wf).toMathlib.eval [] := by
  rw [start_exact]
  exact RustNfaStep.start_semantic wf slots room

theorem step_semantic {mir : String} (c : Certificate mir) {rs : RustNfaArena.Resources}
    {g : Nfa} (wf : NfaWF rs g) (slots : Nat) (room : g.states.length ≤ slots)
    (ids : List Nat) (letter : Scalar) (ordered : RustNfaSubset.Canonical g.states.length ids) :
    ∃ next, step c g slots ids letter = some next ∧ RustNfaSubset.Canonical g.states.length next ∧
      RustNfaStep.represented g next =
        (RustNfaArena.interpret g wf).toMathlib.stepSet (RustNfaStep.represented g ids) letter := by
  rw [step_exact]
  exact RustNfaStep.step_semantic wf slots room ids letter ordered

def methods {mir : String} (c : Certificate mir) : MatchRelA4Matches.Methods :=
  ⟨start c, step c, NfaServices.accept c.methods⟩

theorem methods_agree {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat) :
    CallsAgree (methods c) g slots :=
  ⟨start_exact c g slots, fun ids letter _ => step_exact c g slots ids letter,
    fun ids ordered => NfaServices.accept_exact c.methods g ids ordered⟩

/-- Use the same library image for the worker and validator. The worker
uses these graph methods at startup and on every processed scalar. -/
theorem prepared_agrees {files : PublicPin.Files} (cert : MatchExecution.Certificate files)
    (c : Certificate cert.base.report.text) (rs : RustNfaArena.Resources) (time : Public.Time)
    (cfg : MatchRelG3RawNfa.NativeConfig) (g : Nfa) (s : String) (wf : NfaWF rs g)
    (room : g.states.length ≤ rs.stateSlots)
    (width : (RustPublicParsedMatch.sourceWord s).length < 2^64) :
    MatchExecution.analyzePrepared cert (methods c) rs time cfg g s =
      MatchExecution.analyzePrepared cert cert.base.link rs time cfg g s :=
  MatchExecution.prepared_agreement cert rs time cfg g s wf room width
    (methods c) (methods_agree c g rs.stateSlots)

end RegexRel.SourceMatch.Trust.GraphRoute
