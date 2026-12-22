module

public import RegexRel.SourceMatch.Trust.PackedArena

/-! Each stored edge stays inside the current array. The replay checks
an edge's source and target against the array before executing its write.
The checked builder history establishes these conditions at every prefix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ArenaReachability

open RustNfaArena (Arena State Nfa Resources Transition ArenaWF NfaWF readState)
open RustNfaBuilderPrimitives (allocate appendEpsilon appendTransition)
open RustAstAdapter (Expr CheckedSet)
open MatchRelC2Compile.Trace (History)
open Build (Row Write)
open PackedArena (Graph)

def TargetsWithin (rows : Array Row) : Prop :=
  ∀ (i : Nat) (row : Row), rows[i]? = some row →
    (∀ j ∈ row.epsilon, j < rows.size) ∧
    (∀ edge, edge ∈ row.transitions → edge.target < rows.size)

structure Closed (g : Graph) : Prop where
  entry : g.entry < g.rows.size
  exit : g.exit < g.rows.size
  targets : TargetsWithin g.rows

theorem pack_size (arena : Arena) : (Build.pack arena).size = arena.length := by
  simp [Build.pack]

theorem targets_pack {rs : Resources} {arena : Arena} (wf : ArenaWF rs arena) :
    TargetsWithin (Build.pack arena) := by
  intro index row found
  simp only [Build.pack, List.getElem?_toArray, List.getElem?_map] at found
  obtain ⟨state, read, rfl⟩ := Option.map_eq_some_iff.mp found
  have member := List.mem_of_getElem? read
  constructor
  · intro j present
    rw [pack_size]
    exact wf.epsilonTargets state member j (by simpa [Build.packRow] using present)
  · intro edge present
    rw [pack_size]
    exact wf.labeledTargets state member edge (by simpa [Build.packRow] using present)

theorem packed_closed {rs : Resources} {g : Nfa} (wf : NfaWF rs g) :
    Closed (Graph.pack g) := by
  refine ⟨?_, ?_, targets_pack wf.toArenaWF⟩
  · simpa [Graph.pack, pack_size] using wf.startValid
  · simpa [Graph.pack, pack_size] using wf.acceptValid

theorem unpack_closed {rs : Resources} {g : Graph} (wf : NfaWF rs g.unpack) : Closed g := by
  simpa only [Graph.pack_unpack] using packed_closed wf

theorem row_exists (rows : Array Row) {i : Nat} (inside : i < rows.size) :
    ∃ (row : Row), rows[i]? = some row :=
  ⟨getElem rows i inside, (@getElem?_pos (Array Row) Nat Row _ _ _ rows i inside)⟩

theorem entry_row {g : Graph} (closed : Closed g) : ∃ row, g.rows[g.entry]? = some row :=
  row_exists g.rows closed.entry

theorem exit_row {g : Graph} (closed : Closed g) : ∃ row, g.rows[g.exit]? = some row :=
  row_exists g.rows closed.exit

theorem epsilon_row {rows : Array Row} (closed : TargetsWithin rows) {i j : Nat} {row : Row}
    (source : rows[i]? = some row) (target : j ∈ row.epsilon) : ∃ next, rows[j]? = some next :=
  row_exists rows ((closed i row source).1 j target)

theorem transition_row {rows : Array Row} (closed : TargetsWithin rows) {i : Nat} {row : Row}
    {edge : Transition} (source : rows[i]? = some row) (target : edge ∈ row.transitions) :
    ∃ next, rows[edge.target]? = some next :=
  row_exists rows ((closed i row source).2 edge target)

def ready (rows : Array Row) (write : Write) : Prop :=
  match write with
  | .state id => rows.size = id
  | .epsilon source target | .transition source target _ => source < rows.size ∧ target < rows.size

instance (rows : Array Row) (write : Write) : Decidable (ready rows write) := by
  cases write <;> unfold ready <;> infer_instance

def checkedWrite (p : PackedArena.Program) (rows : Array Row) (write : Write) : Option (Array Row) :=
  if ready rows write then PackedArena.applyWrite p rows write else none

def replay (p : PackedArena.Program) : List Write → Option (Array Row)
  | [] => PackedArena.replay p []
  | write :: prior => (replay p prior).bind fun rows => checkedWrite p rows write

theorem checked_write_ready {p : PackedArena.Program} {rows after : Array Row} {write : Write}
    (accepted : checkedWrite p rows write = some after) : ready rows write := by
  unfold checkedWrite at accepted
  split at accepted
  · assumption
  · contradiction

private theorem state_ready {rs : Resources} {before after : Arena} {i : Nat}
    (ran : allocate rs before = some (i, after)) : ready (Build.pack before) (.state i) := by
  unfold allocate at ran
  split at ran
  · exact (pack_size before).trans (congrArg Prod.fst (Option.some.inj ran))
  · contradiction

private theorem original_row {before : Arena} {source : Nat} {row : State}
    (found : readState before source = some row) : source < before.length := by
  exact List.getElem?_eq_some_iff.mp found |>.1

private theorem epsilon_ready {rs : Resources} {before after : Arena} {i j : Nat}
    (ran : appendEpsilon rs before i j = some after) : ready (Build.pack before) (.epsilon i j) := by
  obtain ⟨row, found, inside, _⟩ := RustNfaBuilderPrimitives.epsilon_effect ran
  unfold ready
  rw [pack_size]
  exact ⟨original_row found, inside⟩

private theorem transition_ready {rs : Resources} {before after : Arena} {i j : Nat}
    {label : CheckedSet} (ran : appendTransition rs before i j label = some after) :
    ready (Build.pack before) (.transition i j label) := by
  cases found : readState before i with
  | none => simp [appendTransition, found] at ran
  | some row =>
    have check : j < before.length ∧ RustNfaArena.labelAdmitted label = true := by
      by_contra refused
      simp [appendTransition, found, refused] at ran
    unfold ready
    rw [pack_size]
    exact ⟨original_row found, check.1⟩

theorem replay_exact {rs : Resources} {arena : Arena} (h : History rs arena) :
    replay PackedArena.canonical (Build.writes h) = some (Build.pack arena) := by
  induction h with
  | start => rfl
  | state prior id ran ih =>
    rw [Build.writes, replay, ih, Option.bind_some, checkedWrite, ite_eq_left (state_ready ran)]
    simp [PackedArena.applyWrite, PackedArena.canonical, PackedArena.state_canonical,
      Build.applyWrite, Build.state_eq ran]
  | epsilon prior i j ran ih =>
    rw [Build.writes, replay, ih, Option.bind_some, checkedWrite, ite_eq_left (epsilon_ready ran)]
    exact Build.epsilon_eq ran
  | transition prior i j label ran ih =>
    rw [Build.writes, replay, ih, Option.bind_some, checkedWrite, ite_eq_left (transition_ready ran)]
    simp [PackedArena.applyWrite, PackedArena.canonical, PackedArena.transition_canonical, (Build.transition_eq ran).1]

private theorem replace_preserves {rows : Array Row} (closed : TargetsWithin rows) {i : Nat}
    {row : Row} (inside : i < rows.size)
    (eps : ∀ j ∈ row.epsilon, j < rows.size)
    (labeled : ∀ edge, edge ∈ row.transitions → edge.target < rows.size) :
    TargetsWithin (rows.setIfInBounds i row) := by
  intro j other read
  simp only [Array.size_setIfInBounds]
  by_cases same : j = i
  · subst j
    rw [Array.getElem?_setIfInBounds_self_of_lt inside] at read
    cases read
    exact ⟨eps, labeled⟩
  · rw [Array.getElem?_setIfInBounds_ne (Ne.symm same)] at read
    exact closed j other read

private theorem push_preserves {rows : Array Row} (closed : TargetsWithin rows) :
    TargetsWithin (rows.push ⟨#[], #[]⟩) := by
  intro i row read
  rw [Array.getElem?_push] at read
  simp only [Array.size_push]
  by_cases fresh : i = rows.size
  · rw [ite_eq_left fresh] at read
    cases read
    simp
  · rw [ite_eq_right fresh] at read
    obtain ⟨eps, labeled⟩ := closed i row read
    exact ⟨fun j h => Nat.lt_succ_of_lt (eps j h), fun edge h => Nat.lt_succ_of_lt (labeled edge h)⟩

private theorem canonical_write (rows : Array Row) (w : Write) :
    PackedArena.applyWrite PackedArena.canonical rows w = Build.applyWrite rows w := by
  cases w <;> simp [PackedArena.applyWrite, PackedArena.canonical, PackedArena.state_canonical,
    PackedArena.epsilon_canonical, PackedArena.transition_canonical, Build.applyWrite]

/-- Every successful write preserves closure on the actual array, even for
a tape that was supplied independently of the compiler. -/
theorem write_preserves {rows after : Array Row} {w : Write} (closed : TargetsWithin rows)
    (ran : checkedWrite PackedArena.canonical rows w = some after) : TargetsWithin after := by
  have valid := checked_write_ready ran
  rw [checkedWrite, ite_eq_left valid, canonical_write] at ran
  cases w with
  | state id =>
    have eq : rows.size = id := valid
    simp [Build.applyWrite, Build.newState, eq] at ran
    subst after
    exact push_preserves closed
  | epsilon i j =>
    obtain ⟨row, read⟩ := row_exists rows valid.1
    obtain ⟨eps, labeled⟩ := closed i row read
    simp [Build.applyWrite, Build.insertEpsilon, read] at ran
    subst after
    refine replace_preserves closed valid.1 ?_ labeled
    intro target member
    rcases Array.mem_push.mp member with prior | rfl
    · exact eps target prior
    · exact valid.2
  | transition i j label =>
    by_cases empty : label.val.toArray.isEmpty = true
    · simp [Build.applyWrite, Build.insertTransition, empty] at ran
      subst after
      exact closed
    · obtain ⟨row, read⟩ := row_exists rows valid.1
      obtain ⟨eps, labeled⟩ := closed i row read
      simp [Build.applyWrite, Build.insertTransition, empty, read] at ran
      subst after
      refine replace_preserves closed valid.1 eps ?_
      intro edge member
      rcases Array.mem_push.mp member with prior | rfl
      · exact labeled edge prior
      · exact valid.2

theorem replay_targets {writes : List Write} {rows : Array Row}
    (ran : replay PackedArena.canonical writes = some rows) : TargetsWithin rows := by
  induction writes generalizing rows with
  | nil =>
    change some #[] = some rows at ran
    cases ran
    intro i row read
    simp at read
  | cons write prior ih =>
    obtain ⟨before, prefixRun, current⟩ := Option.bind_eq_some_iff.mp ran
    exact write_preserves (ih prefixRun) current

theorem history_targets {rs : Resources} {arena : Arena} (h : History rs arena)
    {rows : Array Row} (ran : replay PackedArena.canonical (Build.writes h) = some rows) :
    TargetsWithin rows := by
  rw [replay_exact h] at ran
  cases ran
  exact targets_pack (MatchRelC1NfaResource.builder_prefix_wf h.certified)

theorem prefix_targets {rs : Resources} {arena : Arena} (h : History rs arena)
    {snapshot : Arena} (member : snapshot ∈ h.snapshots) : TargetsWithin (Build.pack snapshot) :=
  targets_pack (MatchRelC1NfaResource.builder_prefix_wf (h.certifies_snapshots snapshot member))

def materialize (p : PackedArena.Program) {rs : Resources}
    (fragment : MatchRelC2Compile.Trace.Fragment rs) : Option Graph := do
  let rows ← replay p (Build.writes fragment.storage.history)
  guard (fragment.start < rows.size && fragment.accept < rows.size)
  PackedArena.publish p.owners rows fragment.start fragment.accept

def fromExpr (p : PackedArena.Program) (rs : Resources) (expr : Expr) : Option Graph :=
  (Build.invoke Build.witness (RustNfaCompile.plan rs.wordMax expr).depth rs (.initial rs) expr).bind
    (materialize p)

theorem materialize_exact {rs : Resources} {fragment : MatchRelC2Compile.Trace.Fragment rs}
    (closed : Closed (Graph.pack fragment.graph)) :
    materialize PackedArena.canonical fragment = PackedArena.materialize PackedArena.canonical fragment := by
  have entry : fragment.start < (Build.pack fragment.storage.arena).size := closed.entry
  have exit : fragment.accept < (Build.pack fragment.storage.arena).size := closed.exit
  simp [materialize, PackedArena.materialize, replay_exact, PackedArena.replay_canonical,
    Build.replay_exact, entry, exit, Bind.bind, guard]

theorem from_expr_exact (rs : Resources) (expr : Expr) :
    fromExpr PackedArena.canonical rs expr = PackedArena.fromExpr PackedArena.canonical rs expr := by
  unfold fromExpr PackedArena.fromExpr
  cases ran : Build.invoke Build.witness (RustNfaCompile.plan rs.wordMax expr).depth rs
    (.initial rs) expr with
  | none => rfl
  | some fragment =>
    have built : RustNfaCompile.fromExpr rs expr = some fragment.graph := by
      rw [← Build.fromExpr_eq Build.witness, Build.fromExpr, ran, Option.bind_some, Build.materialize_eq]
    exact materialize_exact (packed_closed (MatchArena.built built).1)

open Epsilon (Frame Initial Site)

def PendingWithin (size : Nat) (frame : Frame) : Prop :=
  ∀ j ∈ frame.pending, j < size

def Safe (property : α → Prop) : Closure.Path α → Prop
  | .done _ value => property value
  | .fault _ _ (.row _) => False
  | _ => True

private theorem safe_prepend (p : Closure.Path α) (blocks : List Nat)
    (ok : Safe property p) : Safe property (p.prepend blocks) := by
  cases p with
  | done => exact ok
  | unsupported => exact ok
  | fault tr pc cause => cases cause <;> exact ok

private theorem safe_continue {p : Closure.Path α} {f : α → Closure.Path β}
    (ok : Safe property p) (next : ∀ value, property value → Safe target (f value)) :
    Safe target (p.continueWith f) := by
  cases p with
  | done tr value => exact safe_prepend _ tr (next value ok)
  | unsupported => exact True.intro
  | fault tr pc cause => cases cause <;> exact ok

private theorem visit_safe (p : Closure.Program) (site : Site) (slots id size : Nat)
    (frame : Frame) (prior : PendingWithin size frame) (inside : id < size) :
    Safe (PendingWithin size) (Closure.visit p site slots id frame) := by
  unfold Closure.visit
  dsimp only
  split
  · cases read : frame.flags[id]? with
    | none => exact True.intro
    | some seen =>
      dsimp only
      let branch := Parser.branchTarget (Closure.programAt p site).marked
        (if seen then "otherwise" else "0")
      by_cases unchanged : branch = some site.next
      · rw [ite_eq_left unchanged]
        exact prior
      · by_cases mark : branch = some (site.push - 2 + 1)
        · rw [ite_eq_right unchanged, ite_eq_left mark]
          split
          · intro j member
            rcases Array.mem_push.mp member with previous | rfl
            · exact prior j previous
            · exact inside
          · exact True.intro
        · rw [ite_eq_right unchanged, ite_eq_right mark]
          exact True.intro
  · exact True.intro


private theorem scan_safe (p : Closure.Program) (site : Site) (slots size : Nat) (ids : List Nat)
    (frame : Frame) (prior : PendingWithin size frame) (inside : ∀ id ∈ ids, id < size) :
    Safe (PendingWithin size) (Closure.scan p site slots ids frame) := by
  induction ids generalizing frame with
  | nil =>
    cases site <;> simp only [Closure.scan] <;> split <;> first | exact prior | exact True.intro
  | cons id rest ih =>
    rw [Closure.scan]
    apply safe_continue (visit_safe p site slots id size frame prior (inside id (by simp)))
    intro next safe
    exact ih next safe (fun j member => inside j (List.mem_cons_of_mem _ member))

private theorem pop_safe {size : Nat} {frame : Frame} {id : Nat} {rest : Array Nat}
    (prior : PendingWithin size frame)
    (ran : MatchRelA4ClosureStorage.arrayPop frame.pending = some (id,rest)) :
    id < size ∧ PendingWithin size ⟨frame.flags,rest⟩ := by
  unfold MatchRelA4ClosureStorage.arrayPop at ran
  obtain ⟨last, found, equal⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨prefixRows, split⟩ := Array.back?_eq_some_iff.mp found
  have ids : last = id := congrArg Prod.fst equal
  have tail : prefixRows = rest := by simpa [split] using congrArg Prod.snd equal
  subst last
  subst prefixRows
  refine ⟨prior id (by simp [split]), ?_⟩
  exact fun j member => prior j (by simpa only [split] using Array.mem_push_of_mem id member)

private theorem pop_end_safe (p : Closure.Program) (frame : Frame) :
    Safe (fun _ => True) (Closure.popEnd p frame) := by
  unfold Closure.popEnd
  split <;> exact True.intro

/-- Each concrete pop reads its selected array row. Seeding the worklist
with bounded indices and restricting every epsilon target to the array
prevents the row fault along the entire drain, including cycles. -/
theorem drain_safe (p : Closure.Program) (g : Graph) (slots fuel : Nat) (frame : Frame)
    (closed : TargetsWithin g.rows) (prior : PendingWithin g.rows.size frame) :
    Safe (fun _ => True) (PackedTraversal.drain p g slots fuel frame) := by
  induction fuel generalizing frame with
  | zero =>
    rw [PackedTraversal.drain]
    split
    · apply pop_end_safe
    · exact True.intro
  | succ fuel ih =>
    rw [PackedTraversal.drain]
    cases popped : MatchRelA4ClosureStorage.arrayPop frame.pending with
    | none => apply pop_end_safe
    | some pair =>
      obtain ⟨id, rest⟩ := pair
      obtain ⟨inside, tail⟩ := pop_safe prior popped
      obtain ⟨row, read⟩ := row_exists g.rows inside
      dsimp only
      split
      · rw [read]
        apply safe_prepend
        apply safe_continue (scan_safe p .target slots g.rows.size row.epsilon.toList
          ⟨frame.flags,rest⟩ tail _)
        · exact ih
        · exact fun j member => (closed id row read).1 j (by simpa using member)
      · exact True.intro

theorem close_safe (p : GraphRoute.Program) (g : Graph) (slots : Nat) (initial : Initial)
    (closed : TargetsWithin g.rows) (seeds : ∀ i ∈ initial.iter, i < g.rows.size) :
    Safe (fun _ => True) (PackedTraversal.closeTrace p g slots initial) := by
  unfold PackedTraversal.closeTrace
  dsimp only
  apply safe_prepend
  apply safe_continue
  · apply safe_continue (scan_safe p.closure .seed slots g.rows.size initial.iter _ _ seeds)
    · exact fun frame bounded => drain_safe p.closure g slots g.rows.size frame closed bounded
    · simp [PendingWithin]
  · intro frame _
    exact True.intro

theorem start_safe (p : GraphRoute.Program) (g : Graph) (slots : Nat) (closed : Closed g) :
    Safe (fun _ => True) (PackedTraversal.closeTrace p g slots (.singleton g.entry)) := by
  apply close_safe p g slots _ closed.targets
  intro id member
  have eq : id = g.entry := by simpa [Epsilon.Initial.iter] using member
  exact eq.symm ▸ closed.entry

end RegexRel.SourceMatch.Trust.ArenaReachability
