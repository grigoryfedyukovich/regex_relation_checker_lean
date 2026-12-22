module

public import RegexRel.SourceMatch.Trust.PackedStepState
public import RegexRel.SourceMatch.Trust.ArenaReachability

/-! If a scalar step starts from IDs in a closed graph, every origin and
both bitmap operands are in bounds. A fully scanned target vector is
also a valid seed input for the closure. These invariants are carried
through the stored frame on a label stop or denied push. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.PackedStepState

open PackedArena (Graph)
open RustNfaArena (Transition)
open ArenaReachability (TargetsWithin)

def Frame.Valid (size : Nat) (frame : Frame) : Prop :=
  frame.seen.size = size ∧ ∀ target ∈ frame.targets, target < size

def Scan.Safe (size : Nat) (scan : Scan) : Prop :=
  match scan.value with
  | .ok after => Frame.Valid size after
  | .error (.label,after) | .error (.pushCapacity _,after) => Frame.Valid size after
  | .error _ => False

theorem Scan.safe_follow {size : Nat} {scan : Scan} {next : Frame → Scan}
    (earlier : scan.Safe size) (later : ∀ f, Frame.Valid size f → (next f).Safe size) :
    (scan.follow next).Safe size := by
  rcases scan with ⟨blocks, value⟩
  cases value with
  | error failure => exact earlier
  | ok f => exact later f earlier

theorem visit_safe (contains : Contains) (slots : Nat) (scalar : Scalar)
    (edge : Transition) (size : Nat) (f : Frame) (valid : f.Valid size) (target : edge.target < size) :
    (visit EdgeRoute.canonical contains slots scalar edge f).Safe size := by
  unfold visit
  cases hit : contains edge.label scalar with
  | none => exact valid
  | some hitBit =>
    cases hitBit with
    | false => exact valid
    | true =>
      have inside : edge.target < f.seen.size := by rw [valid.1]; exact target
      have read := getElem?_pos f.seen edge.target inside
      simp only [EdgeRoute.canonical, GraphRoute.Input.read, read]
      cases f.seen[edge.target] with
      | true => exact valid
      | false =>
        by_cases room : f.targets.size < slots
        · simp only [room, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · simpa using valid.1
          · intro j member
            rcases Array.mem_push.mp member with old | equal
            · exact valid.2 j old
            · exact equal ▸ target
        · simp only [room, ↓reduceIte]
          exact ⟨by simpa using valid.1, valid.2⟩

theorem scan_safe (contains : Contains) (slots : Nat) (scalar : Scalar)
    (edges : Array Transition) (size : Nat) (f : Frame) (valid : f.Valid size)
    (targets : ∀ edge ∈ edges, edge.target < size) :
    (scan EdgeRoute.canonical contains slots scalar edges f).Safe size := by
  unfold scan
  have safe := PackedCursor.walk_property edges
    (fun _ (f : Frame) => (⟨[12,13], .ok f⟩ : Scan))
    (fun _ edge next f => ((visit EdgeRoute.canonical contains slots scalar edge f).follow
      (fun after => next () after)).prepend [12,13])
    (fun iter => ∀ f, Frame.Valid size f → (iter f).Safe size)
    (fun _ _ valid => valid) ?_ edges.size 0
  · exact safe f valid
  · intro index edge next member continuation before bounded
    exact Scan.safe_follow (visit_safe contains slots scalar edge size before bounded (targets edge member))
      continuation

theorem collect_safe (contains : Contains) (g : Graph) (slots : Nat) (scalar : Scalar)
    (origins : Array Nat) (f : Frame) (valid : f.Valid g.rows.size)
    (closed : TargetsWithin g.rows) (bounded : ∀ id ∈ origins, id < g.rows.size) :
    (collect EdgeRoute.canonical contains g slots scalar origins f).Safe g.rows.size := by
  unfold collect
  have safe := PackedCursor.walk_property origins
    (fun _ (f : Frame) => (⟨[5,6], .ok f⟩ : Scan))
    (fun _ origin next f =>
      match g.rows[origin]? with
      | none => ⟨[5,6,8], .error (.origin origin,f)⟩
      | some row => ((scan EdgeRoute.canonical contains slots scalar row.transitions f).follow
          (fun after => next () after)).prepend [5,6,8,10,11])
    (fun iter => ∀ f, Frame.Valid g.rows.size f → (iter f).Safe g.rows.size)
    (fun _ _ valid => valid) ?_ origins.size 0
  · exact safe f valid
  · intro index origin next member continuation before valid
    obtain ⟨row, found⟩ := ArenaReachability.row_exists g.rows (bounded origin member)
    simp only [found]
    exact Scan.safe_follow (scan_safe contains slots scalar row.transitions g.rows.size before valid
      (closed origin row found).2) continuation

/-- A stopped closure returns no result, so the caller's bitmap remains
live. The moved seed vector is absent from the caller frame in this arm. -/
def Exit.Safe (size : Nat) : Exit → Prop
  | .scanStopped .label f | .scanStopped (.pushCapacity _) f => f.Valid size
  | .scanStopped _ _ => False
  | .closureStopped liveSeen path =>
      liveSeen.size = size ∧ ArenaReachability.Safe (fun _ => True) path
  | .returned _ out => ∀ id ∈ out.ids, id < size

theorem execute_safe {mir : String} (c : EdgeRoute.Certificate mir) (g : Graph) (slots : Nat)
    (ids : Array Nat) (scalar : Scalar) (closed : TargetsWithin g.rows)
    (bounded : ∀ id ∈ ids, id < g.rows.size) :
    (execute c.program c.graph.program (NfaServices.intervalLookup Representatives.canonical.lookup) g slots ids scalar).exit.Safe
      g.rows.size := by
  rw [c.canonicalProgram]
  let fresh : Frame := ⟨Array.replicate g.rows.size EdgeRoute.canonical.fill, #[]⟩
  have valid : fresh.Valid g.rows.size := by simp [fresh, Frame.Valid]
  have safe := collect_safe (NfaServices.intervalLookup Representatives.canonical.lookup) g slots scalar ids fresh valid closed bounded
  unfold execute
  rw [show (⟨Array.replicate g.rows.size EdgeRoute.canonical.fill, #[]⟩ : Frame) = fresh from rfl]
  dsimp only
  generalize collected : collect EdgeRoute.canonical (NfaServices.intervalLookup Representatives.canonical.lookup) g slots scalar ids fresh =
    scans at safe ⊢
  rcases scans with ⟨trace, value⟩
  cases value with
  | error why =>
    obtain ⟨fault, frame⟩ := why
    cases fault <;> exact safe
  | ok f =>
    have seeds : ∀ id ∈ (Epsilon.Initial.owned f.targets).iter, id < g.rows.size :=
      fun id member => safe.2 id (by simpa [Epsilon.Initial.iter] using member)
    have path := ArenaReachability.close_safe c.graph.program g slots _ closed seeds
    rw [← PackedCursor.close_trace_exact] at path
    dsimp only
    generalize ran : PackedCursor.closeTrace c.graph.program g slots (.owned f.targets) = out at path ⊢
    cases out with
    | done blocks out =>
      exact PackedCursor.completed_ids_within c.graph g slots (.owned f.targets) ran
    | fault => exact ⟨safe.1, path⟩
    | unsupported => exact ⟨safe.1, path⟩

end RegexRel.SourceMatch.Trust.PackedStepState
