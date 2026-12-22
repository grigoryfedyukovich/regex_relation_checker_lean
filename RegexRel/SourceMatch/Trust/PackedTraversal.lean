module

public import RegexRel.SourceMatch.BuildWrites
public import RegexRel.SourceMatch.Trust.EdgeRoute

/-! The decoded closure and scalar-step loops borrow the replayed array of
rows. The transition and epsilon iterators read the selected row only.
The packed graph is shared across every worker and validation step. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.PackedArena

open RustNfaArena (Nfa)
open Build (Row packRow unpackRow)

structure Graph where
  rows : Array Row
  entry : Nat
  exit : Nat

def Graph.pack (g : Nfa) : Graph := ⟨Build.pack g.states,g.start,g.accept⟩

def Graph.unpack (g : Graph) : Nfa := ⟨g.rows.toList.map unpackRow,g.entry,g.exit⟩

theorem Graph.unpack_pack (g : Nfa) : (Graph.pack g).unpack = g := by
  cases g
  simp [Graph.unpack, Graph.pack, Build.unpack_pack]

theorem Graph.pack_unpack_row (row : Row) : packRow (unpackRow row) = row := by
  cases row
  simp [packRow, unpackRow]

theorem Graph.pack_unpack (g : Graph) : Graph.pack g.unpack = g := by
  cases g with
  | mk rows entry exit =>
    have inverse : packRow ∘ unpackRow = id := funext Graph.pack_unpack_row
    simp [Graph.unpack, Graph.pack, Build.pack, List.map_map, inverse]

end RegexRel.SourceMatch.Trust.PackedArena

namespace RegexRel.SourceMatch.Trust.PackedTraversal

open RustNfaArena (Nfa State Transition)
open Epsilon (Frame Initial)
open Closure (Path)
open PackedArena (Graph)
open RustNfaClosure (Worklist)
open MatchRelA4Matches (Methods)

theorem row_at (g : Nfa) (id : Nat) :
    (Graph.pack g).rows[id]? = g.states[id]?.map Build.packRow := by
  simp [Graph.pack, Build.pack]

def drain (p : Closure.Program) (g : Graph) (slots : Nat) : Nat → Frame → Path Frame
  | 0,w =>
    if w.pending.size = 0 then Closure.popEnd p w else .fault [] 13 .popBudget
  | fuel+1,w =>
    match MatchRelA4ClosureStorage.arrayPop w.pending with
    | none => Closure.popEnd p w
    | some (id,rest) =>
      if Parser.branchTarget p.pop "1" = some 15 then
        match g.rows[id]? with
        | none => .fault [14,15] 15 (.row id)
        | some row =>
          let inner := Closure.scan p .target slots row.epsilon.toList ⟨w.flags,rest⟩
          (inner.continueWith (drain p g slots fuel)).prepend [14,15,16,17,18]
      else .unsupported

theorem drain_exact (p : Closure.Program) (g : Nfa) (slots fuel : Nat) (w : Frame) :
    drain p (Graph.pack g) slots fuel w = Closure.drain p g slots fuel w := by
  induction fuel generalizing w with
  | zero => rfl
  | succ fuel ih =>
    unfold drain Closure.drain
    cases MatchRelA4ClosureStorage.arrayPop w.pending with
    | none => rfl
    | some pair =>
      obtain ⟨id,rest⟩ := pair
      have read : g.states.toArray[id]? = g.states[id]? := by simp
      dsimp only
      rw [row_at, read]
      have tail : drain p (Graph.pack g) slots fuel = Closure.drain p g slots fuel := funext ih
      rw [tail]
      cases g.states[id]? <;> simp [Build.packRow]

def closeTrace (p : GraphRoute.Program) (g : Graph) (slots : Nat)
    (initial : Initial) : Path GraphRoute.Collected :=
  let fresh : Frame := ⟨Array.replicate g.rows.size p.closure.fill,#[]⟩
  let seeded := Closure.scan p.closure .seed slots initial.iter fresh
  ((seeded.continueWith (drain p.closure g slots g.rows.size)).continueWith
    (GraphRoute.finish p.callback)).prepend [1,2,3,4,5]

theorem close_trace_exact (p : GraphRoute.Program) (g : Nfa) (slots : Nat) (initial : Initial) :
    closeTrace p (Graph.pack g) slots initial = GraphRoute.execute p g slots initial := by
  have size : (Graph.pack g).rows.size = g.states.toArray.size := by simp [Graph.pack, Build.pack]
  unfold closeTrace GraphRoute.execute
  rw [size, show drain p.closure (Graph.pack g) slots g.states.toArray.size =
    Closure.drain p.closure g slots g.states.toArray.size by funext w; exact drain_exact ..]

def close (p : GraphRoute.Program) (g : Graph) (slots : Nat) (initial : Initial) : Option (List Nat) :=
  (GraphRoute.project (closeTrace p g slots initial)).result

def scanRows (p : EdgeRoute.Program) (calls : AdvanceCalls) (g : Graph) (slots : Nat)
    (scalar : Scalar) : List Nat → Worklist → EdgeRoute.Path Worklist
  | [], frame => ⟨[5,6], .ok frame⟩
  | origin :: rest, frame =>
    match g.rows[origin]? with
    | none => ⟨[5,6,8], .error (.origin origin)⟩
    | some row =>
      ((p.scan calls slots scalar row.transitions.toList frame).follow
        (scanRows p calls g slots scalar rest)).prepend [5,6,8,10,11]

theorem scan_rows_exact (p : EdgeRoute.Program) (calls : AdvanceCalls) (g : Nfa)
    (slots : Nat) (scalar : Scalar) (ids : List Nat) (frame : Worklist) :
    scanRows p calls (Graph.pack g) slots scalar ids frame = p.collect calls g slots scalar ids frame := by
  induction ids generalizing frame with
  | nil => rfl
  | cons id ids ih =>
    unfold scanRows EdgeRoute.Program.collect
    rw [row_at, show scanRows p calls (Graph.pack g) slots scalar ids =
      p.collect calls g slots scalar ids from funext ih]
    cases g.states[id]? <;> simp [Build.packRow]

def advanceTrace {mir : String} (c : EdgeRoute.Certificate mir) (g : Graph) (slots : Nat)
    (ids : List Nat) (scalar : Scalar) : EdgeRoute.Path (List Nat) :=
  let calls := GraphRoute.calls c.graph
  let scanned := scanRows c.program calls g slots scalar ids ⟨List.replicate g.rows.size c.program.fill, []⟩
  let finished := scanned.follow fun frame =>
    match close c.graph.program g slots (.owned frame.pending.reverse.toArray) with
    | none => ⟨[9], .error .closure⟩
    | some ids => ⟨[9,20,21], .ok ids⟩
  finished.prepend [0,1,2,3,4]

theorem advance_trace_exact {mir : String} (c : EdgeRoute.Certificate mir) (g : Nfa)
    (slots : Nat) (ids : List Nat) (scalar : Scalar) :
    advanceTrace c (Graph.pack g) slots ids scalar = EdgeRoute.checked c g slots ids scalar := by
  have size : (Graph.pack g).rows.size = g.states.length := by simp [Graph.pack, Build.pack]
  simp only [advanceTrace, EdgeRoute.checked, EdgeRoute.execute, size, scan_rows_exact,
    close, close_trace_exact, GraphRoute.calls, GraphRoute.run]
  rfl

/-- The receiver and the start seed are decoded by the same start body.
Only its closure service changes. -/
def start {mir : String} (c : EdgeRoute.Certificate mir) (g : Graph) (slots : Nat) :
    Option (List Nat) :=
  close c.graph.program g slots (.singleton g.entry)

theorem start_exact {mir : String} (c : EdgeRoute.Certificate mir) (g : Nfa) (slots : Nat) :
    start c (Graph.pack g) slots = GraphRoute.start c.graph g slots := by
  unfold start GraphRoute.start
  rw [certified_start_primitive]
  simp [close, GraphRoute.run, close_trace_exact]
  rfl

def methods {mir : String} (c : EdgeRoute.Certificate mir) (g : Graph) : Methods :=
  ⟨fun _ slots => start c g slots, fun _ slots ids scalar => (advanceTrace c g slots ids scalar).result,
    NfaServices.accept c.graph.methods⟩

/-- Agreement is local to one published receiver. The worker and replay
each receive one immutable graph, so no conversion occurs at a loop edge. -/
structure AgreeAt (left right : Methods) (g : Nfa) : Prop where
  start : ∀ slots, left.start g slots = right.start g slots
  advance : ∀ slots ids scalar, left.advance g slots ids scalar = right.advance g slots ids scalar
  accept : ∀ ids, left.accept g ids = right.accept g ids

theorem methods_agree {mir : String} (c : EdgeRoute.Certificate mir) (g : Graph) :
    AgreeAt (methods c g) (EdgeRoute.methods c) g.unpack := by
  have packed := Graph.pack_unpack g
  refine ⟨?_,?_,?_⟩
  · intro slots
    change start c g slots = GraphRoute.start c.graph g.unpack slots
    rw [← packed, start_exact, Graph.unpack_pack]
  · intro slots ids scalar
    change (advanceTrace c g slots ids scalar).result = (EdgeRoute.checked c g.unpack slots ids scalar).result
    rw [← packed, advance_trace_exact, Graph.unpack_pack]
  · intro ids
    rfl

end RegexRel.SourceMatch.Trust.PackedTraversal
