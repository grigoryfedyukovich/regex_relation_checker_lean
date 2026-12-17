module

public import RegexRel.RustOwnedStorage
public import RegexRel.RustOwnedWindow
public import RegexRel.RustOwnedBulk
public import RegexRel.RustVecDedup

@[expose] public section

namespace RegexRel.RustOwnedVecDedup

open RustOwnedStorage
open RustOwnedWindow (Window)
open RustVecDedup (GapState)

universe u
variable {T : Type u}

structure LocalResult (T : Type u) where
  buffer : Buffer T
  length : Nat
  discarded : List T

/-- The comparator reads the current owner and the last retained owner. A
vacant source or destination cannot become a second owner. -/
def scan (same : T → T → Bool) :
    Nat → Nat → Nat → Buffer T → List T → Option (LocalResult T)
  | 0, _, write, buffer, retired => some ⟨buffer, write, retired.reverse⟩
  | fuel + 1, read, write, buffer, retired =>
    match buffer.input[read]?, buffer.input[write - 1]? with
    | some (.live current), some (.live previous) =>
      if same current previous then
        scan same fuel (read + 1) write
          {buffer with input := buffer.input.set read (.vacant (some current))} (current :: retired)
      else if read = write then
        scan same fuel (read + 1) (write + 1) buffer retired
      else
        (buffer.moveInput read write).bind fun compacted =>
          scan same fuel (read + 1) (write + 1) compacted retired
    | _, _ => none

def runWindow (window : Window) (same : T → T → Bool) (buffer : Buffer T) :
    Option (LocalResult T) :=
  if window.base + window.width ≤ buffer.input.length then
    if window.width = 0 then some ⟨buffer, 0, []⟩
    else (scan same (window.width - 1) 1 1 ⟨window.slice buffer.input, []⟩ []).map fun result =>
      {result with buffer :=
        ⟨buffer.input.take window.base ++ result.buffer.input ++ buffer.input.drop (window.base + window.width),
          buffer.scratch⟩}
  else none

def Layout (before : List T) (previous : T) (holes : Nat) (unread : List T) : List (Option T) :=
  (before ++ [previous]).map some ++ List.replicate holes none ++ unread.map some

private theorem live_at (cells : List (Cell T)) (i : Nat) (owner : T)
    (live : (projectSlots cells)[i]? = some (some owner)) :
    cells[i]? = some (.live owner) := by
  rw [projectSlots_get] at live
  cases observed : cells[i]? with
  | none => simp [observed] at live
  | some cell =>
    cases cell with
    | vacant _ => simp [observed, Cell.owned] at live
    | live x =>
      simp only [observed, Option.map_some, Cell.owned, Option.some.injEq] at live
      rw [live]

private theorem vacant_at (cells : List (Cell T)) (i : Nat)
    (empty : (projectSlots cells)[i]? = some none) :
    ∃ stale, cells[i]? = some (.vacant stale) := by
  rw [projectSlots_get] at empty
  cases observed : cells[i]? with
  | none => simp [observed] at empty
  | some cell =>
    cases cell with
    | vacant stale => exact ⟨stale, rfl⟩
    | live _ => simp [observed, Cell.owned] at empty

private theorem previous_read (before : List T) (previous : T) (holes : Nat) (unread : List T) :
    (Layout before previous holes unread)[before.length]? = some (some previous) := by
  simp [Layout, List.map_append, List.append_assoc]

private theorem current_read (before : List T) (previous current : T) (holes : Nat) (rest : List T) :
    (Layout before previous holes (current :: rest))[before.length + 1 + holes]? =
      some (some current) := by
  let front := (before ++ [previous]).map some ++ List.replicate holes (none : Option T)
  have size : front.length = before.length + 1 + holes := by simp [front]; omega
  rw [← size]
  exact GapState.get_at_append_head front (some current) (rest.map some)

private theorem discard_layout (before : List T) (previous current : T) (holes : Nat) (rest : List T) :
    (Layout before previous holes (current :: rest)).set (before.length + 1 + holes) none =
      Layout before previous (holes + 1) rest := by
  let front := (before ++ [previous]).map some ++ List.replicate holes (none : Option T)
  have size : front.length = before.length + 1 + holes := by simp [front]; omega
  change (front ++ some current :: rest.map some).set _ _ = _
  rw [← size, GapState.set_at_append_head]
  simp [front, Layout, List.replicate_succ', List.append_assoc]

private theorem no_gap_retains (before : List T) (previous current : T) (rest : List T) :
    Layout before previous 0 (current :: rest) = Layout (before ++ [previous]) current 0 rest := by
  simp [Layout, List.map_append, List.append_assoc]

private theorem retire_at_read (buffer : Buffer T) (i : Nat) (owner : T) :
    projectSlots (buffer.input.set i (.vacant (some owner))) = (projectSlots buffer.input).set i none := by
  simp [projectSlots, List.map_set, Cell.owned]

private theorem scan_selected (same : T → T → Bool) (fuel read write : Nat)
    (buffer : Buffer T) (retired : List T) (current previous : T)
    (loaded : buffer.input[read]? = some (.live current))
    (preceding : buffer.input[write - 1]? = some (.live previous)) :
    scan same (fuel + 1) read write buffer retired =
      (if same current previous then
        scan same fuel (read + 1) write
          {buffer with input := buffer.input.set read (.vacant (some current))} (current :: retired)
      else if read = write then
        scan same fuel (read + 1) (write + 1) buffer retired
      else
        (buffer.moveInput read write).bind fun compacted =>
          scan same fuel (read + 1) (write + 1) compacted retired) := by
  rw [scan, loaded, preceding]

theorem scan_contract (same : T → T → Bool) (unread before : List T) (previous : T)
    (holes : Nat) (buffer : Buffer T) (retired : List T)
    (layout : projectSlots buffer.input = Layout before previous holes unread) :
    let kept := before ++ previous :: RustNormalization.dedupTail same previous unread
    ∃ result, scan same unread.length (before.length + 1 + holes) (before.length + 1) buffer retired =
      some result ∧
      result.length = kept.length ∧
      projectSlots result.buffer.input =
        kept.map some ++ List.replicate (buffer.input.length - kept.length) none ∧
      result.buffer.input.length = buffer.input.length ∧ result.buffer.scratch = buffer.scratch ∧
      (kept ++ result.discarded).Perm (before ++ previous :: unread ++ retired.reverse) := by
  induction unread generalizing before previous holes buffer retired with
  | nil =>
    let kept := before ++ [previous]
    have mass : kept.length + holes = buffer.input.length := by
      have size := congrArg List.length layout
      simp only [Layout, projectSlots, kept, List.length_map, List.length_append, List.length_cons,
        List.length_replicate, List.length_nil, Nat.add_zero] at size ⊢
      omega
    refine ⟨⟨buffer, before.length + 1, retired.reverse⟩, rfl, by simp [RustNormalization.dedupTail],
      ?_, rfl, rfl, ?_⟩
    · have exact : buffer.input.length - kept.length = holes := by omega
      change projectSlots buffer.input =
        kept.map some ++ List.replicate (buffer.input.length - kept.length) none
      rw [exact]
      simpa [Layout, kept] using layout
    · simp [RustNormalization.dedupTail, List.append_assoc]
  | cons current rest ih =>
    let read := before.length + 1 + holes
    let write := before.length + 1
    have currentAt : buffer.input[read]? = some (.live current) :=
      live_at _ _ _ (by rw [layout]; exact current_read before previous current holes rest)
    have previousAt : buffer.input[write - 1]? = some (.live previous) := by
      apply live_at
      rw [layout]
      exact previous_read before previous holes (current :: rest)
    by_cases sameKey : same current previous = true
    · let next : Buffer T := {buffer with input := buffer.input.set read (.vacant (some current))}
      have nextLayout : projectSlots next.input = Layout before previous (holes + 1) rest := by
        change projectSlots (buffer.input.set read (.vacant (some current))) = _
        rw [retire_at_read, layout, discard_layout]
      obtain ⟨result, ran, length, contents, capacity, scratch, accounted⟩ :=
        ih before previous (holes + 1) next (current :: retired) nextLayout
      have count : next.input.length = buffer.input.length := by simp [next]
      have advanced : before.length + 1 + (holes + 1) = read + 1 := by omega
      refine ⟨result, ?_, ?_, ?_, capacity.trans count, scratch, ?_⟩
      · rw [List.length_cons, scan_selected _ _ _ _ _ _ _ _ currentAt previousAt, ite_eq_left sameKey]
        rw [advanced] at ran
        exact ran
      · simpa [RustNormalization.dedupTail, sameKey] using length
      · simpa [RustNormalization.dedupTail, sameKey, count] using contents
      · have rotated := List.Perm.append_left (before ++ [previous])
          (List.perm_append_singleton current (rest ++ retired.reverse))
        have reorder : (before ++ previous :: rest ++ (current :: retired).reverse).Perm
            (before ++ previous :: current :: rest ++ retired.reverse) := by
          simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using rotated
        simpa [RustNormalization.dedupTail, sameKey] using accounted.trans reorder
    · cases holes with
      | zero =>
        obtain ⟨result, ran, length, contents, capacity, scratch, accounted⟩ :=
          ih (before ++ [previous]) current 0 buffer retired
            (layout.trans (no_gap_retains before previous current rest))
        refine ⟨result, ?_, ?_, ?_, capacity, scratch, ?_⟩
        · rw [List.length_cons, scan_selected _ _ _ _ _ _ _ _ currentAt previousAt, ite_eq_right sameKey]
          have adjacent : read = write := rfl
          rw [ite_eq_left adjacent]
          simpa [read, write, List.length_append] using ran
        · simpa [RustNormalization.dedupTail, sameKey, List.append_assoc] using length
        · simpa [RustNormalization.dedupTail, sameKey, List.append_assoc] using contents
        · simpa [RustNormalization.dedupTail, sameKey, List.append_assoc] using accounted
      | succ holes =>
        let gap : GapState T := ⟨before, previous, holes, current :: rest⟩
        have projection : projectSlots buffer.input = gap.slots := layout
        have empty : (projectSlots buffer.input)[write]? = some none := by
          rw [projection]
          exact gap.slots_write
        obtain ⟨stale, atWrite⟩ := vacant_at buffer.input write empty
        let next := buffer.inputTransfer read write current
        have moved : buffer.moveInput read write = some next :=
          (Buffer.moveInput_success_iff _ _ _ _).mpr ⟨current, stale, currentAt, atWrite, rfl⟩
        have effect := Buffer.moveInput_contract buffer next read write moved
        have nextLayout : projectSlots next.input = Layout (before ++ [previous]) current (holes + 1) rest := by
          have inputs := congrArg RustMergeSlots.Buffer.input effect.1
          have value : (projectSlots buffer.input)[read]? = some (some current) := by
            rw [projectSlots_get, currentAt]
            rfl
          change projectSlots next.input = ((projectSlots buffer.input).set read none).set write
            ((projectSlots buffer.input)[read]?.join) at inputs
          rw [value] at inputs
          change projectSlots next.input =
            ((projectSlots buffer.input).set read none).set write (some current) at inputs
          rw [projection] at inputs
          rw [inputs]
          exact (gap.retain_slots current rest rfl).symm
        obtain ⟨result, ran, length, contents, capacity, scratch, accounted⟩ :=
          ih (before ++ [previous]) current (holes + 1) next retired nextLayout
        have counters : (before ++ [previous]).length + 1 + (holes + 1) = read + 1 ∧
            (before ++ [previous]).length + 1 = write + 1 := by simp [read, write]; omega
        refine ⟨result, ?_, ?_, ?_, capacity.trans effect.2.1, scratch, ?_⟩
        · have apart : read ≠ write := by unfold read write; omega
          rw [List.length_cons, scan_selected _ _ _ _ _ _ _ _ currentAt previousAt,
            ite_eq_right sameKey, ite_eq_right apart, moved, Option.bind_some]
          rwa [← counters.1, ← counters.2]
        · simpa [RustNormalization.dedupTail, sameKey, List.append_assoc] using length
        · simpa [RustNormalization.dedupTail, sameKey, List.append_assoc, effect.2.1] using contents
        · simpa [RustNormalization.dedupTail, sameKey, List.append_assoc] using accounted

private theorem patch_frame (window : Window) (cells replacement : List (Cell T))
    (fits : window.Fits cells) (exact : replacement.length = window.width) :
    let result := cells.take window.base ++ replacement ++ cells.drop (window.base + window.width)
    result.length = cells.length ∧ window.Exterior cells result ∧ window.slice result = replacement := by
  let left := cells.take window.base
  let right := cells.drop (window.base + window.width)
  have base : left.length = window.base := by
    have room : window.base + window.width ≤ cells.length := fits
    simp [left, List.length_take, Nat.min_eq_left (by omega : window.base ≤ cells.length)]
  have endAt : (left ++ replacement).length = window.base + window.width := by
    rw [List.length_append, base, exact]
  refine ⟨?_, ?_, ?_⟩
  · change (left ++ replacement ++ right).length = cells.length
    rw [List.length_append, endAt, show right.length = cells.length - (window.base + window.width) by
      simp [right]]
    have room : window.base + window.width ≤ cells.length := fits
    omega
  · intro i exterior
    change (left ++ replacement ++ right)[i]? = _
    rcases exterior with early | late
    · rw [List.append_assoc, List.getElem?_append_left (by rwa [base])]
      exact List.getElem?_take_of_lt early
    · rw [List.getElem?_append_right (by rwa [endAt]), endAt]
      simp [right, Nat.add_sub_of_le late]
  · change window.slice (left ++ replacement ++ right) = _
    unfold Window.slice
    rw [List.append_assoc, ← base, List.drop_append_length, ← exact, List.take_append_length]

theorem runWindow_contract (window : Window) (same : T → T → Bool)
    (entries : List T) (buffer : Buffer T)
    (fits : window.Fits buffer.input)
    (live : projectSlots (window.slice buffer.input) = entries.map some) :
    let kept := RustVecDedup.run same entries
    ∃ result, runWindow window same buffer = some result ∧ result.length = kept.length ∧
      projectSlots (window.slice result.buffer.input) =
        kept.map some ++ List.replicate (window.width - kept.length) none ∧
      result.buffer.input.length = buffer.input.length ∧
      window.Exterior buffer.input result.buffer.input ∧
      result.buffer.scratch = buffer.scratch ∧
      (kept ++ result.discarded).Perm entries := by
  let windowCells := window.slice buffer.input
  have localLength : windowCells.length = window.width := window.slice_length _ fits
  have width : window.width = entries.length := by
    have length := congrArg List.length live
    simpa only [projectSlots, List.length_map, window.slice_length _ fits] using length
  have bound : window.base + window.width ≤ buffer.input.length := fits
  cases entries with
  | nil =>
    have empty : window.width = 0 := width
    have base : window.base ≤ buffer.input.length := by omega
    refine ⟨⟨buffer, 0, []⟩, by simp [runWindow, base, empty], rfl, ?_, rfl, ?_, rfl, ?_⟩
    · simpa [RustVecDedup.run, RustVecDedup.execute, empty] using live
    · intro i exterior
      rfl
    · exact List.Perm.refl []
  | cons previous rest =>
    have length : window.width - 1 = rest.length := by rw [width]; simp
    have nonempty : window.width ≠ 0 := by rw [width]; simp
    let start : Buffer T := ⟨windowCells, []⟩
    have shape : projectSlots start.input = Layout [] previous 0 rest := by
      simpa [Layout] using live
    obtain ⟨localResult, executed, logical, cells, capacity, scratch, accounted⟩ :=
      scan_contract same rest [] previous 0 start [] shape
    have outputLength : localResult.buffer.input.length = window.width := capacity.trans localLength
    let output : Buffer T :=
      ⟨buffer.input.take window.base ++ localResult.buffer.input ++ buffer.input.drop (window.base + window.width),
        buffer.scratch⟩
    let result : LocalResult T := {localResult with buffer := output}
    have ran : runWindow window same buffer = some result := by
      unfold runWindow
      rw [ite_eq_left bound, ite_eq_right nonempty, length]
      change (scan same rest.length 1 1 start []).map _ = _
      change scan same rest.length 1 1 start [] = some localResult at executed
      rw [executed]
      rfl
    obtain ⟨count, exterior, region⟩ := patch_frame window buffer.input localResult.buffer.input fits outputLength
    have outputModel : RustVecDedup.run same (previous :: rest) =
        previous :: RustNormalization.dedupTail same previous rest :=
      RustVecDedup.run_eq_dedupAdjacent same (previous :: rest)
    refine ⟨result, ran, ?_, ?_, count, exterior, rfl, ?_⟩
    · rw [outputModel]
      exact logical
    · rw [outputModel]
      change projectSlots (window.slice output.input) = _
      rw [region]
      simpa only [List.nil_append, show start.input.length = window.width from localLength] using cells
    · rw [outputModel]
      simpa only [List.nil_append, List.reverse_nil, List.append_nil] using accounted

namespace Controls

def runList (same : Nat → Nat → Bool) (values : List Nat) :
    Option (List (Option Nat) × Nat × List Nat) :=
  let buffer := Buffer.ofList (41 :: values ++ [42]) 3
  (runWindow ⟨1, values.length⟩ same buffer).map fun result =>
    (projectSlots result.buffer.input, result.length, result.discarded)

theorem identity_on_empty : runList (· == ·) [] = some ([some 41, some 42], 0, []) := by decide +kernel

theorem retains_distinct : runList (· == ·) [1, 2, 3] =
    some ([some 41, some 1, some 2, some 3, some 42], 3, []) := by decide +kernel

theorem records_duplicate_occurrences :
    runList (· == ·) [1, 1, 2, 2, 3, 3] =
      some ([some 41, some 1, some 2, some 3, none, none, none, some 42], 3, [1, 2, 3]) := by
  decide +kernel

theorem uses_current_then_previous :
    runList (fun current previous => decide (current < previous)) [3, 1, 5, 2] =
      some ([some 41, some 3, some 5, none, none, some 42], 2, [1, 2]) := by
  decide +kernel

end Controls

end RegexRel.RustOwnedVecDedup
