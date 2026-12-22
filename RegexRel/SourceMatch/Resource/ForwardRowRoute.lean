module

public import RegexRel.SourceMatch.Resource.ForwardRows
public import RegexRel.SourceMatch.Resource.JoinedBlocks

/-! A joined accepted receipt fixes the store transitions that drive the
allocation history. The queue capacity uses the greatest queue occupancy
actually reached. Row charges are bounded within the existing worker
reserve without changing the admission threshold of the joined reader. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardRowRoute

open SourceRelation SourceRelation.Checked
open ForwardRows
open BudgetedHeaders (Limit Ran)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open RelationEvidence
open RustSearchDriver (Report)
open RustSearchInit (rootStore)
open RouteEnvelope (env)
open OutputStorage (charged)

def occupancies (f : Frame) : List Action → List Nat
  | [] => [f.queued]
  | op :: rest => f.queued :: occupancies (f.next op) rest

theorem next_water {cap : Nat} {f : Frame} {op : Action}
    (bound : f.Bounded cap) :
    (f.next op).water = max f.water (f.next op).queued := by
  have queue := bound.queued
  cases op with
  | pop => exact (max_eq_left ((Nat.sub_le _ _).trans queue)).symm
  | duplicate | refusal => exact (max_eq_left queue).symm
  | enqueue => rfl

/-- No externally supplied high water is needed. A pop preserves capacity
and only a push can exceed the previous greatest occupancy. -/
theorem high_water {cap : Nat} {f : Frame} {ops : List Action}
    (bound : f.Bounded cap) (good : History cap f ops) :
    (replay f ops).1.water = max f.water ((occupancies f ops).foldr max 0) := by
  induction good with
  | nil =>
    simpa only [replay, occupancies, List.foldr_cons, List.foldr_nil, Nat.max_zero] using
      (max_eq_left bound.queued).symm
  | @cons f op ops legal good ih =>
    have nextBound := next_bounded bound legal
    simp only [replay, occupancies, List.foldr_cons]
    rw [ih nextBound, next_water bound, max_assoc]
    have seen : (f.next op).queued ≤ (occupancies (f.next op) ops).foldr max 0 := by
      cases ops <;> exact le_max_left _ _
    rw [max_eq_right seen, ← max_assoc f.water f.queued, max_eq_left bound.queued]

theorem seeded_water {cap : Nat} {ops : List Action} (positive : 0 < cap)
    (good : History cap seed ops) :
    (replay seed ops).1.water = ((occupancies seed ops).foldr max 0) := by
  rw [high_water (seed_bounded positive) good]
  have seen : seed.water ≤ (occupancies seed ops).foldr max 0 := by
    cases ops <;> exact le_max_left _ _
  exact max_eq_right seen

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    {a : Limit} {early : Bool} {l : Launch} {p : Price} {lim : Schema.Limits}
    {raw : List ClockSites.Reading} {pk : CommandTrace.Packet}

structure Covered (pin : Canonical.Capture) (early : Bool) (a : Limit)
    (l : Launch) (p : Price) (lim : Schema.Limits) (pk : CommandTrace.Packet) : Prop where
  joined : JoinedBlocks.Covered (pg := pg) pin early a l p lim pk
  rows : let f := (JoinedBlocks.limit pin a l).fees
    let cap := (env pin l.route).cfg.cap.toNat
    let binary := NativeStorage.binary p.graphs.query
    ∃ trace : Clock.Trace, ∃ report : Report p.graphs.query, ∃ root ops,
      pk.clock = trace ∧ pk.result.reply = RustNfaBackend.project p.graphs.profile report ∧
      History cap seed ops ∧ Recorded p.graphs.profile cap (rootStore root) ops report.after.store ∧
      (replay seed ops).1.Matches report.after.store ∧
      (replay seed ops).1.water = (occupancies seed ops).foldr max 0 ∧
      ForwardRows.check f binary ops (JoinedBlocks.worker pin a l p) = true ∧
      ∀ c ∈ seed.resident :: (replay seed ops).2,
        NativeStorage.Reachable cap c ∧ (cells binary c).sum ≤ SearchStorage.tables NativeStorage.policy cap ∧
        WalkBudget.bill f (PhaseBudget.kept p.input p.graphs.query ++ cells binary c) ≤
          JoinedBlocks.worker pin a l p ∧
        ∀ n ∈ PhaseBudget.live (cells binary c), n ≤ charged f n ∧ charged f n < 2^63

theorem bounded (price : FrontendBlocks.quote pg l a.fees = some p)
    (ok : JoinedBlocks.permits pin early a l p = true) (ran : Ran pg lim l raw pk) :
    Covered (pg := pg) pin early a l p lim pk := by
  have quoted : MeteredRoute.quote pg l (JoinedBlocks.limit pin a l).fees = some p := price
  obtain ⟨positive, trace, report, root, ops, clock, reply, good, recorded, final, cuts⟩ :=
    packet_rows quoted rfl ran
  have bounds := JoinedBlocks.rooms ok
  have room : JoinedBlocks.worker pin a l p ≤ a.heap := by
    have fit := bounds.after
    omega
  have paid : ForwardRows.check (JoinedBlocks.limit pin a l).fees (NativeStorage.binary p.graphs.query)
      ops (JoinedBlocks.worker pin a l p) = true :=
    decide_eq_true ⟨bounds.aligned, threshold_le_reserve _ _ _ bounds.aligned positive good,
      room.trans_lt bounds.heapWidth⟩
  refine ⟨JoinedBlocks.bounded price ok ran, trace, report, root, ops, clock, reply, good, recorded,
    final, seeded_water positive good, paid, ?_⟩
  intro c seen
  exact ⟨(cuts c seen).1, (cuts c seen).2,
    retained_cut _ _ _ bounds.aligned positive good seen, signed paid seen⟩

theorem verify_sound {io : Emit.Service} {file : ByteArray} {claim : Delivery.Seen}
    (price : FrontendBlocks.quote pg l a.fees = some p)
    (ok : JoinedBlocks.verify pg early a lim l p io raw file claim = true) :
    ∃ pk, Ran pg lim l raw pk ∧ file = pk.file ∧ IntegratedRoute.delivered pin early l io pk = claim ∧
      Covered (pg := pg) pin early a l p lim pk := by
  obtain ⟨allowed, _, pk, ran, bytes, delivered⟩ := JoinedBlocks.verify_iff.mp ok
  exact ⟨pk, ran, bytes, delivered, bounded price allowed ran⟩


section ConcreteRows

open RustSearchMachine
open RustSearchStorage
open RustSearchInit (State)
open RustSearchDriver (HeadVisit)
open RustSearchSuccessor (Attempt attempt)
open RustSearchExpand (poll)

variable {q : Query} {profile : Profile q} {cap : Nat}

def lengths (s : Store q) : Nat × Nat :=
  (s.nodes.length, s.visited.length)

def nextLengths (rows : Nat × Nat) : Action → Nat × Nat
  | .pop | .duplicate => rows
  | .enqueue => (rows.1 + 1, rows.2 + 1)
  | .refusal => (rows.1, rows.2 + 1)

private theorem attempt_lengths {before : State q} {parent : Nat} {letter : Scalar} {out : Attempt q}
    (ran : attempt profile cap (poll before) parent letter = some out) :
    match out with
    | .duplicate after => lengths after.store = nextLengths (lengths before.store) .duplicate
    | .limit after => lengths after.store = nextLengths (lengths before.store) .refusal
    | .queued _ after => lengths after.store = nextLengths (lengths before.store) .enqueue := by
  unfold attempt at ran
  obtain ⟨node, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨key, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨fresh, visited⟩, insert, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases fresh with
  | false =>
    cases Option.some.inj ran
    rfl
  | true =>
    change visitedInsert (forCap cap) before.store key = some (true, visited) at insert
    unfold visitedInsert at insert
    split at insert
    · simp at insert
    split at insert
    · cases insert
      let staged := {before.store with visited := before.store.visited ++ [key]}
      let advanced := fun store : Store q => {poll before with store, generated := before.generated + 1}
      change (if cap ≤ before.store.nodes.length then some (.limit (advanced staged))
        else do
          let (id, allocated) ← nodeAppend (forCap cap) staged ⟨key, some (parent, letter)⟩
          let queued ← queuePush (forCap cap) allocated id
          some (.queued id (advanced queued))) = some out at ran
      by_cases full : cap ≤ before.store.nodes.length
      · rw [ite_eq_left full] at ran
        cases Option.some.inj ran
        simp [lengths, nextLengths, advanced, staged]
      · rw [ite_eq_right full] at ran
        obtain ⟨⟨id, allocated⟩, made, ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨queued, pushed, ran⟩ := Option.bind_eq_some_iff.mp ran
        cases Option.some.inj ran
        unfold nodeAppend at made
        split at made
        · cases made
          unfold queuePush at pushed
          split at pushed
          · cases pushed
            simp [lengths, nextLengths, advanced, staged]
          · contradiction
        · contradiction
    · contradiction

/-- Each boundary records the concrete store, including the pending key on
a refusal. Row lengths count initialized entries. Allocated capacities
remain the separate backing-array calculation. -/
inductive StoreStep (profile : Profile q) (cap : Nat) : Store q → Action → Store q → Prop where
  | pop {s active : State q} {next : Nat} (visit : HeadVisit profile cap next s active) :
      StoreStep profile cap s.store .pop active.store
  | duplicate {s after : State q} {parent : Nat} {letter : Scalar}
      (ran : attempt profile cap (poll s) parent letter = some (.duplicate after)) :
      StoreStep profile cap s.store .duplicate after.store
  | enqueue {s after : State q} {parent id : Nat} {letter : Scalar}
      (ran : attempt profile cap (poll s) parent letter = some (.queued id after)) :
      StoreStep profile cap s.store .enqueue after.store
  | refusal {s after : State q} {parent : Nat} {letter : Scalar}
      (ran : attempt profile cap (poll s) parent letter = some (.limit after)) :
      StoreStep profile cap s.store .refusal after.store

theorem StoreStep.lengths_eq {before after : Store q} {op : Action}
    (observed : StoreStep profile cap before op after) :
    lengths after = nextLengths (lengths before) op := by
  cases observed with
  | pop visit => rw [visit.popped]; rfl
  | duplicate ran | enqueue ran | refusal ran => exact attempt_lengths ran

inductive StoreCuts (profile : Profile q) (cap : Nat) :
    Store q → List Action → Store q → List (Store q) → Prop where
  | done (s : Store q) : StoreCuts profile cap s [] s [s]
  | step {s after last : Store q} {op : Action} {ops : List Action} {tail : List (Store q)}
      (first : StoreStep profile cap s op after) (rest : StoreCuts profile cap after ops last tail) :
      StoreCuts profile cap s (op :: ops) last (s :: tail)

theorem concrete_cuts {s last : Store q} {ops : List Action}
    (trace : Recorded profile cap s ops last) : ∃ cuts, StoreCuts profile cap s ops last cuts := by
  induction trace with
  | done => exact ⟨[_], .done _⟩
  | pop step _ ih => obtain ⟨_, rest⟩ := ih; exact ⟨_, .step (.pop step) rest⟩
  | duplicate step _ ih => obtain ⟨_, rest⟩ := ih; exact ⟨_, .step (.duplicate step) rest⟩
  | enqueue step _ ih => obtain ⟨_, rest⟩ := ih; exact ⟨_, .step (.enqueue step) rest⟩
  | refusal step _ ih => obtain ⟨_, rest⟩ := ih; exact ⟨_, .step (.refusal step) rest⟩

def rowLengths (current : Nat × Nat) : List Action → List (Nat × Nat)
  | [] => [current]
  | op :: rest => current :: rowLengths (nextLengths current op) rest

theorem StoreCuts.project {s last : Store q} {ops : List Action} {cuts : List (Store q)}
    (trace : StoreCuts profile cap s ops last cuts) :
    cuts.map lengths = rowLengths (lengths s) ops := by
  induction trace with
  | done => rfl
  | step edge _ ih =>
    simp only [List.map_cons, rowLengths, ih, edge.lengths_eq]

theorem StoreCuts.last_mem {s last : Store q} {ops : List Action} {cuts : List (Store q)}
    (trace : StoreCuts profile cap s ops last cuts) : last ∈ cuts := by
  induction trace with
  | done => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem StoreCuts.first_mem {s last : Store q} {ops : List Action} {cuts : List (Store q)}
    (trace : StoreCuts profile cap s ops last cuts) : s ∈ cuts := by
  cases trace <;> simp

theorem StoreCuts.terminal_max {s last : Store q} {ops : List Action} {cuts : List (Store q)}
    (trace : StoreCuts profile cap s ops last cuts) :
    ∀ c ∈ cuts, c.nodes.length ≤ last.nodes.length ∧ c.visited.length ≤ last.visited.length := by
  induction trace with
  | done => simp
  | @step before middle last op ops tail edge path ih =>
    intro c member
    rcases List.mem_cons.mp member with same | later
    · rw [same]
      have progress : before.nodes.length ≤ middle.nodes.length ∧ before.visited.length ≤ middle.visited.length := by
        have eq := edge.lengths_eq
        have n := congrArg Prod.fst eq
        have v := congrArg Prod.snd eq
        cases op <;> simp [lengths, nextLengths] at n v <;> omega
      have finish := ih middle path.first_mem
      exact ⟨progress.1.trans finish.1, progress.2.trans finish.2⟩
    · exact ih c later

theorem StoreCuts.maxima {s last : Store q} {ops : List Action} {cuts : List (Store q)}
    (trace : StoreCuts profile cap s ops last cuts) :
    ((cuts.map (fun c => c.nodes.length)).foldr max 0,
      (cuts.map (fun c => c.visited.length)).foldr max 0) = lengths last := by
  apply Prod.ext
  · apply Nat.le_antisymm
    · exact (fold_max_iff ..).mpr (by
        intro n member
        obtain ⟨c, atCut, rfl⟩ := List.mem_map.mp member
        exact (trace.terminal_max c atCut).1)
    · have below := (fold_max_iff ..).mp
        (show (cuts.map (fun c => c.nodes.length)).foldr max 0 ≤ _ from le_rfl)
      exact below _ (List.mem_map_of_mem trace.last_mem)
  · apply Nat.le_antisymm
    · exact (fold_max_iff ..).mpr (by
        intro n member
        obtain ⟨c, atCut, rfl⟩ := List.mem_map.mp member
        exact (trace.terminal_max c atCut).2)
    · have below := (fold_max_iff ..).mp
        (show (cuts.map (fun c => c.visited.length)).foldr max 0 ≤ _ from le_rfl)
      exact below _ (List.mem_map_of_mem trace.last_mem)

/-- Every admitted joined receipt has a concrete store boundary for each
charged row action. The terminal store attains both initialized row
maxima, with a refused pending key counted only in the table. -/
theorem Covered.concrete_rows (h : Covered (pg := pg) pin early a l p lim pk) :
    ∃ report : Report p.graphs.query, ∃ root ops cuts,
      pk.result.reply = RustNfaBackend.project p.graphs.profile report ∧
      StoreCuts p.graphs.profile (env pin l.route).cfg.cap.toNat (rootStore root) ops report.after.store cuts ∧
      cuts.map lengths = rowLengths (1, 1) ops ∧
      ((cuts.map (fun c => c.nodes.length)).foldr max 0,
        (cuts.map (fun c => c.visited.length)).foldr max 0) = lengths report.after.store := by
  obtain ⟨_, report, root, ops, _, reply, _, recorded, _, _, _, _⟩ := h.rows
  obtain ⟨cuts, trace⟩ := concrete_cuts recorded
  exact ⟨report, root, ops, cuts, reply, trace, trace.project, trace.maxima⟩

end ConcreteRows
end RegexRel.SourceMatch.Resource.ForwardRowRoute
