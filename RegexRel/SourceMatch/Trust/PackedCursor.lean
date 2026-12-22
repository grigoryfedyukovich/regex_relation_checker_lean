module

public import RegexRel.SourceMatch.Trust.PackedTraversal

/-! Numeric cursors execute the admitted forward slice loops against the
published arrays. The list suffix occurs only in the specification. Each
successful poll advances the cursor exactly once. A failed visit controls
whether the tail runs, just as the captured calls do. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.PackedCursor

open PackedArena (Graph)
open Epsilon (Frame Initial Site)

variable {Item Result : Type}

def walk (items : Array Item) (stop : Nat → Result)
    (visit : Nat → Item → (Unit → Result) → Result) : Nat → Nat → Result
  | 0, index => stop index
  | fuel + 1, index =>
    match items[index]? with
    | none => stop index
    | some item => visit index item (fun _ => walk items stop visit fuel (index + 1))

def listWalk (stop : Nat → Result) (visit : Nat → Item → (Unit → Result) → Result) :
    List Item → Nat → Result
  | [], index => stop index
  | item :: tail, index => visit index item (fun _ => listWalk stop visit tail (index + 1))

theorem walk_suffix (items : Array Item) (stop : Nat → Result)
    (visit : Nat → Item → (Unit → Result) → Result) (fuel index : Nat)
    (remaining : fuel = items.size - index) :
    walk items stop visit fuel index = listWalk stop visit (items.toList.drop index) index := by
  induction fuel generalizing index with
  | zero =>
    have nil : items.toList.drop index = [] := List.drop_eq_nil_iff.mpr (by
      simp only [Array.length_toList]
      omega)
    simp [walk, nil, listWalk]
  | succ fuel ih =>
    have inside : index < items.size := by omega
    have listInside : index < items.toList.length := by simpa using inside
    rw [walk, getElem?_pos items index inside, List.drop_eq_getElem_cons listInside, listWalk]
    have tail := ih (index + 1) (by omega)
    simp only [Array.getElem_toList, tail]

theorem walk_property (items : Array Item) (stop : Nat → Result)
    (visit : Nat → Item → (Unit → Result) → Result) (property : Result → Prop)
    (halt : ∀ index, property (stop index))
    (step : ∀ index item next, item ∈ items → property (next ()) →
      property (visit index item next))
    (fuel index : Nat) : property (walk items stop visit fuel index) := by
  induction fuel generalizing index with
  | zero => exact halt index
  | succ fuel ih =>
    rw [walk]
    cases found : items[index]? with
    | none => exact halt index
    | some item =>
      apply step
      · exact Array.mem_of_getElem? found
      · exact ih (index + 1)

def scanEnd (p : Closure.Program) (site : Site) (w : Frame) : Closure.Path Frame :=
  match site, Parser.branchTarget (Closure.programAt p site).next "0" with
  | .seed,some 9 => .done [6,9,13] w
  | .target,some 13 => .done [19,13] w
  | _,_ => .unsupported

def scan (p : Closure.Program) (site : Site) (slots : Nat) (items : Array Nat) :
    Frame → Closure.Path Frame :=
  walk items (fun _ => scanEnd p site)
    (fun _ id next w => (Closure.visit p site slots id w).continueWith (fun frame => next () frame))
    items.size 0

theorem scan_exact (p : Closure.Program) (site : Site) (slots : Nat) (items : Array Nat) :
    scan p site slots items = Closure.scan p site slots items.toList := by
  unfold scan
  rw [walk_suffix _ _ _ _ _ (by simp), List.drop_zero]
  suffices ∀ (ids : List Nat) (index : Nat),
      listWalk (fun _ => scanEnd p site)
        (fun _ id next w => (Closure.visit p site slots id w).continueWith
          (fun frame => next () frame)) ids index = Closure.scan p site slots ids by exact this _ _
  intro ids
  induction ids with
  | nil => intro index; rfl
  | cons id rest ih =>
    intro index
    funext w
    simp only [listWalk, Closure.scan, ih]

def drain (p : Closure.Program) (g : Graph) (slots : Nat) : Nat → Frame → Closure.Path Frame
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
          let inner := scan p .target slots row.epsilon ⟨w.flags,rest⟩
          (inner.continueWith (drain p g slots fuel)).prepend [14,15,16,17,18]
      else .unsupported

theorem drain_exact (p : Closure.Program) (g : Graph) (slots fuel : Nat) :
    drain p g slots fuel = PackedTraversal.drain p g slots fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext w
    simp only [drain, PackedTraversal.drain, ih, scan_exact]
    rfl

def initialArray : Initial → Array Nat
  | .singleton id => #[id]
  | .owned targets => targets

theorem initial_exact (initial : Initial) : (initialArray initial).toList = initial.iter := by
  cases initial <;> rfl

def callbacks (p : GraphRoute.Callback) (flags : Array Bool) : List GraphRoute.Event :=
  walk flags (fun _ => []) (fun i bit next => ⟨i, bit, p.invoke (i, bit)⟩ :: next ())
    flags.size 0

theorem callbacks_exact (p : GraphRoute.Callback) (flags : Array Bool) :
    callbacks p flags = GraphRoute.enumerate p 0 flags.toList := by
  unfold callbacks
  rw [walk_suffix _ _ _ _ _ (by simp), List.drop_zero]
  suffices ∀ (items : List Bool) (i : Nat),
      listWalk (fun _ => []) (fun i bit next => ⟨i, bit, p.invoke (i, bit)⟩ :: next ())
        items i = GraphRoute.enumerate p i items by exact this _ _
  intro items
  induction items with
  | nil => intro i; rfl
  | cons bit items ih => intro i; simp [listWalk, GraphRoute.enumerate, ih]

def finish (p : GraphRoute.Callback) (w : Frame) : Closure.Path GraphRoute.Collected :=
  let called := callbacks p w.flags
  .done [25,26,27,28,29] ⟨called.filterMap GraphRoute.Event.result, called⟩

theorem finish_exact (p : GraphRoute.Callback) (w : Frame) :
    finish p w = GraphRoute.finish p w := by simp [finish, GraphRoute.finish, callbacks_exact]

def closeTrace (p : GraphRoute.Program) (g : Graph) (slots : Nat)
    (initial : Initial) : Closure.Path GraphRoute.Collected :=
  let fresh : Frame := ⟨Array.replicate g.rows.size p.closure.fill,#[]⟩
  let seeded := scan p.closure .seed slots (initialArray initial) fresh
  ((seeded.continueWith (drain p.closure g slots g.rows.size)).continueWith
    (finish p.callback)).prepend [1,2,3,4,5]

theorem close_trace_exact (p : GraphRoute.Program) (g : Graph) (slots : Nat) (initial : Initial) :
    closeTrace p g slots initial = PackedTraversal.closeTrace p g slots initial := by
  have sameFinish : finish p.callback = GraphRoute.finish p.callback := funext (finish_exact p.callback)
  simp only [closeTrace, PackedTraversal.closeTrace, scan_exact, initial_exact, drain_exact, sameFinish]

def close (p : GraphRoute.Program) (g : Graph) (slots : Nat) (initial : Initial) : Option (List Nat) :=
  (GraphRoute.project (closeTrace p g slots initial)).result

theorem close_exact (p : GraphRoute.Program) (g : Graph) (slots : Nat) (initial : Initial) :
    close p g slots initial = PackedTraversal.close p g slots initial := by
  simp only [close, PackedTraversal.close, close_trace_exact]

/-- The admitted bitmap callback may return only the numeric cursor it
receives. Consequently every collected ID is a legal row index. -/
theorem completed_ids_within {mir : String} (c : GraphRoute.Certificate mir) (g : Graph)
    (slots : Nat) (initial : Initial) {blocks : List Nat} {out : GraphRoute.Collected}
    (done : closeTrace c.program g slots initial = .done blocks out) :
    ∀ id ∈ out.ids, id < g.rows.size := by
  have executed : GraphRoute.execute c.program g.unpack slots initial = .done blocks out := by
    rw [← PackedTraversal.close_trace_exact, PackedArena.Graph.pack_unpack, ← close_trace_exact]
    exact done
  obtain ⟨flags, _, invoked, ids⟩ := GraphRoute.completed_bitmap c executed
  have exactIds : (out.calls.filterMap GraphRoute.Event.result) = out.ids := by
    rw [invoked, GraphRoute.enumerate_exact, ids]
  have callbackOrder := GraphRoute.callback_indices c executed
  have loaded : ∀ (id : Nat) (event : GraphRoute.Event),
      event ∈ GraphRoute.enumerate GraphRoute.Callback.canonical 0 flags →
      event.result = some id → event.state = id := by
    intro id event member yielded
    suffices ∀ (bits : List Bool) (base : Nat),
        event ∈ GraphRoute.enumerate GraphRoute.Callback.canonical base bits →
        event.state = id by exact this _ _ member
    intro bits
    induction bits with
    | nil => intro base impossible; simp [GraphRoute.enumerate] at impossible
    | cons flag rest ih =>
      intro base present
      rw [GraphRoute.enumerate, List.mem_cons] at present
      rcases present with rfl | tail
      · cases flag <;> simp [GraphRoute.Callback.invoke_canonical, Epsilon.keep] at yielded ⊢
        exact yielded
      · exact ih (base + 1) tail
  intro id member
  rw [← exactIds] at member
  obtain ⟨event, reached, accepted⟩ := List.mem_filterMap.mp member
  have eventId := loaded id event (by simpa only [invoked] using reached) accepted
  have inside : id ∈ List.range g.unpack.states.length := by
    rw [← callbackOrder, ← eventId]
    exact List.mem_map_of_mem reached
  simpa [PackedArena.Graph.unpack] using inside

end RegexRel.SourceMatch.Trust.PackedCursor
