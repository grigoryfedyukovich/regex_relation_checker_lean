module

public import RegexRel.SourceMatch.Trust.PackedCursor

/-! The two live vectors in the admitted scalar-step body. The seen
bitmap is read and updated by index in the logical array model.
The target vector grows in push order, then moves into closure at bb9.
A model denial at bb19 preserves the preceding bitmap store. No later
operation or drop is included in that failed prefix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.PackedStepState

open PackedArena (Graph)
open RustNfaArena (Transition)
open RustNfaClosure (Worklist)
open EdgeRoute (Program Fault)
open PackedCursor (walk listWalk)

abbrev Contains := RustAstAdapter.CheckedSet → Scalar → Option Bool

structure Frame where
  seen : Array Bool
  targets : Array Nat
  deriving DecidableEq, Repr

def Frame.project (f : Frame) : Worklist := ⟨f.seen.toList, f.targets.toList.reverse⟩

structure Scan where
  blocks : List Nat
  value : Except (Fault × Frame) Frame
  deriving Repr

def Scan.project (r : Scan) : EdgeRoute.Path Worklist :=
  ⟨r.blocks, match r.value with
    | .ok value => .ok value.project
    | .error (fault,_) => .error fault⟩

def Scan.prepend (blocks : List Nat) (r : Scan) : Scan := ⟨blocks ++ r.blocks, r.value⟩

def Scan.follow (r : Scan) (next : Frame → Scan) : Scan :=
  match r.value with
  | .ok value => (next value).prepend r.blocks
  | .error reason => ⟨r.blocks, .error reason⟩

theorem Scan.project_prepend (blocks : List Nat) (r : Scan) :
    (r.prepend blocks).project = r.project.prepend blocks := rfl

theorem Scan.project_follow (r : Scan) (next : Frame → Scan) (spec : Worklist → EdgeRoute.Path Worklist)
    (same : ∀ frame, (next frame).project = spec frame.project) :
    (r.follow next).project = r.project.follow spec := by
  obtain ⟨blocks, value⟩ := r
  cases value with
  | error why =>
    rcases why with ⟨reason, frame⟩
    rfl
  | ok frame =>
    change ((next frame).prepend blocks).project = (spec frame.project).prepend blocks
    rw [Scan.project_prepend, same]

def visit (p : Program) (contains : Contains) (slots : Nat) (scalar : Scalar)
    (edge : Transition) (f : Frame) : Scan :=
  match contains edge.label scalar with
  | none => ⟨[14], .error (.label,f)⟩
  | some false => ⟨[14,15], .ok f⟩
  | some true =>
    let read := p.lookupIndex.read edge.target
    match f.seen[read]? with
    | none => ⟨[14,15,16], .error (.readFlag read,f)⟩
    | some true => ⟨[14,15,16,17], .ok f⟩
    | some false =>
      let write := p.writeIndex.read edge.target
      match f.seen[write]? with
      | none => ⟨[14,15,16,17,18], .error (.writeFlag write,f)⟩
      | some _ =>
        let afterStore := {f with seen := f.seen.setIfInBounds write p.mark}
        let pushed := p.pushValue.read edge.target
        if f.targets.size < slots then
          ⟨[14,15,16,17,18,19], .ok {afterStore with targets := f.targets.push pushed}⟩
        else ⟨[14,15,16,17,18,19], .error (.pushCapacity slots,afterStore)⟩

theorem visit_exact (p : Program) (calls : AdvanceCalls) (slots : Nat) (scalar : Scalar)
    (edge : Transition) (f : Frame) :
    (visit p calls.contains slots scalar edge f).project = p.visit calls slots scalar edge f.project := by
  unfold visit EdgeRoute.Program.visit
  cases hit : calls.contains edge.label scalar with
  | none => rfl
  | some hitBit =>
    cases hitBit with
    | false => rfl
    | true =>
      dsimp only [Frame.project]
      simp only [Array.getElem?_toList]
      cases read : f.seen[p.lookupIndex.read edge.target]? with
      | none => rfl
      | some marked =>
        cases marked with
        | true => rfl
        | false =>
          cases write : f.seen[p.writeIndex.read edge.target]? with
          | none => rfl
          | some previous =>
            simp only [List.length_reverse, Array.length_toList]
            split
            · simp [Scan.project, Frame.project]
            · rfl

theorem denied_push_keeps_store (p : Program) (contains : Contains) (slots : Nat)
    (scalar : Scalar) (edge : Transition) (f : Frame)
    (hit : contains edge.label scalar = some true)
    (read : f.seen[p.lookupIndex.read edge.target]? = some false)
    {previous : Bool} (write : f.seen[p.writeIndex.read edge.target]? = some previous)
    (denied : slots ≤ f.targets.size) :
    visit p contains slots scalar edge f = ⟨[14,15,16,17,18,19],
      .error (.pushCapacity slots,
        {f with seen := f.seen.setIfInBounds (p.writeIndex.read edge.target) p.mark})⟩ := by
  simp [visit, hit, read, write, Nat.not_lt.mpr denied]

def scan (p : Program) (contains : Contains) (slots : Nat) (scalar : Scalar)
    (edges : Array Transition) : Frame → Scan :=
  walk edges (fun _ (f : Frame) => (⟨[12,13], .ok f⟩ : Scan))
    (fun _ edge next f => ((visit p contains slots scalar edge f).follow
      (fun frame => next () frame)).prepend [12,13]) edges.size 0

theorem scan_exact (p : Program) (calls : AdvanceCalls) (slots : Nat) (scalar : Scalar)
    (edges : Array Transition) (f : Frame) :
    (scan p calls.contains slots scalar edges f).project = p.scan calls slots scalar edges.toList f.project := by
  unfold scan
  rw [PackedCursor.walk_suffix _ _ _ _ _ (by simp), List.drop_zero]
  suffices ∀ (items : List Transition) (index : Nat) (frame : Frame),
      (listWalk (fun _ (f : Frame) => (⟨[12,13], .ok f⟩ : Scan))
        (fun _ edge next f => ((visit p calls.contains slots scalar edge f).follow
          (fun after => next () after)).prepend [12,13]) items index frame).project =
        p.scan calls slots scalar items frame.project by exact this _ _ _
  intro items
  induction items with
  | nil => intro index frame; rfl
  | cons edge tail ih =>
    intro index frame
    rw [listWalk, EdgeRoute.Program.scan, Scan.project_prepend, Scan.project_follow, visit_exact]
    exact ih (index + 1)

def collect (p : Program) (contains : Contains) (g : Graph) (slots : Nat) (scalar : Scalar)
    (origins : Array Nat) : Frame → Scan :=
  walk origins (fun _ (f : Frame) => (⟨[5,6], .ok f⟩ : Scan))
    (fun _ origin next f =>
      match g.rows[origin]? with
      | none => ⟨[5,6,8], .error (.origin origin,f)⟩
      | some row => ((scan p contains slots scalar row.transitions f).follow
          (fun frame => next () frame)).prepend [5,6,8,10,11]) origins.size 0

theorem collect_exact (p : Program) (calls : AdvanceCalls) (g : Graph) (slots : Nat)
    (scalar : Scalar) (origins : Array Nat) (f : Frame) :
    (collect p calls.contains g slots scalar origins f).project =
      PackedTraversal.scanRows p calls g slots scalar origins.toList f.project := by
  unfold collect
  rw [PackedCursor.walk_suffix _ _ _ _ _ (by simp), List.drop_zero]
  suffices ∀ (items : List Nat) (index : Nat) (frame : Frame),
      (listWalk (fun _ (f : Frame) => (⟨[5,6], .ok f⟩ : Scan))
        (fun _ origin next f =>
          match g.rows[origin]? with
          | none => ⟨[5,6,8], .error (.origin origin,f)⟩
          | some row => ((scan p calls.contains slots scalar row.transitions f).follow
              (fun after => next () after)).prepend [5,6,8,10,11])
        items index frame).project =
        PackedTraversal.scanRows p calls g slots scalar items frame.project by exact this _ _ _
  intro items
  induction items with
  | nil => intro index frame; rfl
  | cons origin tail ih =>
    intro index frame
    rw [listWalk, PackedTraversal.scanRows]
    dsimp only
    cases read : g.rows[origin]? with
    | none => rfl
    | some row =>
      rw [Scan.project_prepend, Scan.project_follow, scan_exact]
      exact ih (index + 1)

/-- Locals at the three possible exits of the model. The failed callee
leaves the caller bitmap live after the targets have moved. A normal
return has passed the bitmap drop. -/
inductive Exit where
  | scanStopped (fault : Fault) (live : Frame)
  | closureStopped (liveSeen : Array Bool) (stopped : Closure.Path GraphRoute.Collected)
  | returned (closureBlocks : List Nat) (result : GraphRoute.Collected)

structure Execution where
  blocks : List Nat
  exit : Exit

def Execution.project (e : Execution) : EdgeRoute.Path (List Nat) :=
  ⟨e.blocks, match e.exit with
    | .scanStopped fault _ => .error fault
    | .closureStopped .. => .error .closure
    | .returned _ answer => .ok answer.ids⟩

def execute (p : Program) (graph : GraphRoute.Program) (contains : Contains) (g : Graph) (slots : Nat)
    (ids : Array Nat) (scalar : Scalar) : Execution :=
  let scanned := collect p contains g slots scalar ids ⟨Array.replicate g.rows.size p.fill, #[]⟩
  let entered := [0,1,2,3,4] ++ scanned.blocks
  match scanned.value with
  | .error (fault,frame) => ⟨entered, .scanStopped fault frame⟩
  | .ok frame =>
    let closed := PackedCursor.closeTrace graph g slots (.owned frame.targets)
    match closed with
    | .done blocks result => ⟨entered ++ [9,20,21], .returned blocks result⟩
    | stopped => ⟨entered ++ [9], .closureStopped frame.seen stopped⟩

theorem execute_exact {mir : String} (c : EdgeRoute.Certificate mir) (g : Graph) (slots : Nat)
    (ids : Array Nat) (scalar : Scalar) :
    (execute c.program c.graph.program (GraphRoute.calls c.graph).contains g slots ids scalar).project =
      PackedTraversal.advanceTrace c g slots ids.toList scalar := by
  unfold execute PackedTraversal.advanceTrace
  dsimp only
  have same := collect_exact c.program (GraphRoute.calls c.graph) g slots scalar ids
    ⟨Array.replicate g.rows.size c.program.fill, #[]⟩
  have fresh : (Frame.mk (Array.replicate g.rows.size c.program.fill) #[]).project =
      ⟨List.replicate g.rows.size c.program.fill, []⟩ := by simp [Frame.project]
  rw [fresh] at same
  rw [← same]
  generalize collect c.program (GraphRoute.calls c.graph).contains g slots scalar ids _ = scans
  rcases scans with ⟨blocks, value⟩
  cases value with
  | error why =>
    rcases why with ⟨reason,frame⟩
    rfl
  | ok frame =>
    have ordered : frame.project.pending.reverse.toArray = frame.targets := by
      simp [Frame.project]
    simp only [Scan.project, EdgeRoute.Path.follow, ordered, PackedTraversal.close,
      ← PackedCursor.close_trace_exact]
    cases PackedCursor.closeTrace c.graph.program g slots (.owned frame.targets) <;>
      simp [Execution.project, GraphRoute.project, Closure.Path.result, EdgeRoute.Path.prepend]

end RegexRel.SourceMatch.Trust.PackedStepState
