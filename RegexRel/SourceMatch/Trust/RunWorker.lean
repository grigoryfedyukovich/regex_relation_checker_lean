module

public import RegexRel.SourceMatch.Trust.ForwardMatch
public import RegexRel.SourceMatch.Trust.RunPlan

/-! The suspended timed worker follows the checked dispatch and scalar loop.
Subset calls reserve one arena-sized vector payload before entry. Clones
of visited keys request their exact word payload, and copies of strings
request their UTF-8 payload. The visited table uses the growth policy of
`Seen.reserveOne` and the 32-byte entry envelope of `Public.Domain.capacity`.
The inventory tracks logical storage owners at the worker boundary. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RunWorker

open LiveBuild (Plan Receipt)
open MatchRelA4Matches (Methods)
open MatchRelC3Seen (LiveRunning)
open MatchRelC3Timed (BackendResult Fault Invocation)
open MatchRelG3RawNfa (NativeConfig)
open MatchSource (asNanos nanos millis)
open RustNfaArena (Nfa Resources)
open RustNfaMatch (Key)
open Timed (Output)

inductive Site where
  | initialSubset | nextSubset | initialKey | nextKey | initialTable | growTable
  | witnessCopy | relationCopy | release
  deriving DecidableEq, Repr

/-- The cursor distinguishes successive subset allocations and the table
keys copied from them. The witness and relation move into the backend record. -/
inductive Owner where
  | subset (cursor slots : Nat)
  | key (cursor : Nat) (value : Key)
  | table (capacity : Nat)
  | witness (value : String)
  | relation (value : String)
  deriving DecidableEq, Repr

def Owner.bytes : Owner → Nat
  | .subset _ slots => 8 * slots
  | .key _ value => 8 * value.length
  | .table capacity => 32 * capacity
  | .witness s | .relation s => s.utf8ByteSize

def Owner.workerLocal : Owner → Bool
  | .subset .. | .key .. | .table _ => true
  | .witness _ | .relation _ => false

structure Cut where
  site : Site
  owners : List Owner
  allocated : List Owner
  released : List Owner
  deriving DecidableEq, Repr

def Cut.bytes (c : Cut) : Nat := (c.allocated.map Owner.bytes).sum

def Cut.liveBytes (c : Cut) : Nat := (c.owners.map Owner.bytes).sum + c.bytes

def Cut.applyOwners (owners : List Owner) (c : Cut) : List Owner :=
  c.allocated ++ c.released.foldl List.erase owners

def Cut.denied (limits : Site → Nat) (held room : Nat) (c : Cut) : Bool :=
  c.site != .release && (decide (limits c.site < c.bytes) || decide (room < held + c.liveBytes))

/-- A continuation receives the inventory produced by the committed cut.
The executable forgets the index when turning the schedule into a Plan. -/
inductive Schedule (α : Type) : List Owner → Type where
  | done (out : Option α) : Schedule α owners
  | issue (site : Site) (allocated released : List Owner)
      (resume : Unit → Schedule α (Cut.applyOwners owners ⟨site,owners,allocated,released⟩)) :
      Schedule α owners

def Schedule.plan : {owners : List Owner} → Schedule α owners → Plan Cut α
  | _, .done out => .done out
  | owners, .issue site allocated released resume =>
    .issue ⟨site,owners,allocated,released⟩ fun _ => (resume ()).plan

def Schedule.map (f : α → β) : {own : List Owner} → Schedule α own → Schedule β own
  | _, .done out => .done (out.map f)
  | _, .issue site a d next => .issue site a d fun _ => (next ()).map f

@[simp] theorem Schedule.result_done (own : List Owner) (out : Option α) :
    (Schedule.done (owners := own) out).plan.result = out := rfl

@[simp] theorem Schedule.result_issue (own : List Owner) (site : Site) (a d : List Owner)
    (next : Unit → Schedule α (Cut.applyOwners own ⟨site,own,a,d⟩)) :
    (Schedule.issue site a d next).plan.result = (next ()).plan.result := rfl

@[simp] theorem Schedule.result_map (f : α → β) {own : List Owner} (s : Schedule α own) :
    (s.map f).plan.result = s.plan.result.map f := by
  induction s with
  | done out => rfl
  | issue site a d next ih => simpa [map] using ih ()

theorem Schedule.live_owners {own : List Owner} {s : Schedule α own}
    {denied : Cut → Bool} {paid : List Cut} {cut : Cut}
    (stopped : s.plan.run denied = ⟨paid,.error (.denied cut)⟩) :
    paid.foldl Cut.applyOwners own = cut.owners := by
  induction s generalizing paid with
  | done out => cases out <;> cases stopped
  | @issue own site allocated released resume ih =>
    let request : Cut := ⟨site,own,allocated,released⟩
    change (Plan.issue request fun _ => (resume ()).plan).run denied = _ at stopped
    cases hit : denied request with
    | true =>
      simp only [Plan.run,hit,↓reduceIte,Receipt.mk.injEq,Except.error.injEq,
        LiveBuild.Fault.denied.injEq] at stopped
      obtain ⟨rfl,rfl⟩ := stopped
      rfl
    | false =>
      cases ran : (resume ()).plan.run denied with
      | mk prior out =>
        simp only [Plan.run,hit,Bool.false_eq_true,↓reduceIte,ran,Receipt.prepend,
          List.singleton_append,Receipt.mk.injEq] at stopped
        obtain ⟨rfl,rfl⟩ := stopped
        exact ih () ran

/-- A property of the inventory and value at each successful leaf. -/
def Schedule.EndsWith (post : List Owner → α → Prop) :
    {own : List Owner} → Schedule α own → Prop
  | _, .done none => True
  | own, .done (some out) => post own out
  | _, .issue _ _ _ next => (next ()).EndsWith post

theorem Schedule.ends_map {own : List Owner} {s : Schedule α own}
    {post : List Owner → α → Prop} {post' : List Owner → β → Prop} (f : α → β)
    (ends : s.EndsWith post) (preserved : ∀ owners out, post owners out → post' owners (f out)) :
    (s.map f).EndsWith post' := by
  induction s with
  | done out =>
    cases out with
    | none => trivial
    | some out => exact preserved _ out ends
  | issue site allocated released next ih => exact ih () ends

theorem Schedule.ends_run {own : List Owner} {s : Schedule α own}
    {post : List Owner → α → Prop} {denied : Cut → Bool} {paid : List Cut} {out : α}
    (ends : s.EndsWith post) (ran : s.plan.run denied = ⟨paid,.ok out⟩) :
    post (paid.foldl Cut.applyOwners own) out := by
  induction s generalizing paid with
  | done value =>
    cases value with
    | none => cases ran
    | some value => cases ran; exact ends
  | @issue own site allocated released resume ih =>
    let cut : Cut := ⟨site,own,allocated,released⟩
    change (Plan.issue cut fun _ => (resume ()).plan).run denied = _ at ran
    cases hit : denied cut with
    | true => simp [Plan.run, hit] at ran
    | false =>
      cases next : (resume ()).plan.run denied with
      | mk rest answer =>
        simp only [Plan.run, hit, Bool.false_eq_true, ↓reduceIte, next, Receipt.prepend,
          List.singleton_append, Receipt.mk.injEq] at ran
        obtain ⟨rfl,rfl⟩ := ran
        exact ih () ends next

abbrev Running := LiveRunning Seen.Table

def seen := Seen.calls Public.collisions

def subsetOwner (x : Invocation) (cursor : Nat) : Owner := .subset cursor x.graph.states.length

def close (own : List Owner) (out : Output Seen.Table) : Schedule (Output Seen.Table) own :=
  .issue .release [] (own.filter Owner.workerLocal) fun _ => .done (some out)

def payloadOwners (own : List Owner) : List Owner :=
  own.filter fun owner => !owner.workerLocal

/-- The two copied fields leave search with the backend record. Inventory
order is newest allocation first. -/
def outputOwners (out : Output Seen.Table) : List Owner :=
  out.live.report.relation.toList.map Owner.relation ++
    out.live.report.witness.toList.map Owner.witness

abbrev Schedule.KeepsPayloads {own : List Owner} (s : Schedule (Output Seen.Table) own) : Prop :=
  s.EndsWith fun owners out => owners = outputOwners out

private theorem payloadOwners_apply (own : List Owner) (c : Cut)
    (localDrops : ∀ owner ∈ c.released, owner.workerLocal = true) :
    payloadOwners (c.applyOwners own) = payloadOwners c.allocated ++ payloadOwners own := by
  have unchanged (drops : List Owner) (live : List Owner)
      (allLocal : ∀ o ∈ drops, o.workerLocal = true) :
      payloadOwners (drops.foldl List.erase live) = payloadOwners live := by
    induction drops generalizing live with
    | nil => rfl
    | cons head tail ih =>
      rw [List.foldl_cons, ih _ (fun o h => allLocal o (List.mem_cons_of_mem head h))]
      rw [payloadOwners, ← List.erase_filter]
      apply List.erase_of_not_mem
      simp [allLocal head (by simp)]
  rw [Cut.applyOwners, payloadOwners, List.filter_append]
  exact congrArg (payloadOwners c.allocated ++ ·) (unchanged _ _ localDrops)

private theorem release_local (own : List Owner) :
    (own.filter Owner.workerLocal).foldl List.erase own = payloadOwners own := by
  have keep (head : Owner) (live drops : List Owner)
      (distinct : ∀ o ∈ drops, head ≠ o) :
      drops.foldl List.erase (head :: live) = head :: drops.foldl List.erase live := by
    induction drops generalizing live with
    | nil => rfl
    | cons o tail ih =>
      have different : ¬ (head == o) := by
        intro equal
        exact distinct o (by simp) (beq_iff_eq.mp equal)
      rw [List.foldl_cons, List.erase_cons_tail different]
      exact ih _ (fun other h => distinct other (List.mem_cons_of_mem o h))
  induction own with
  | nil => rfl
  | cons head tail ih =>
    cases isLocal : head.workerLocal with
    | true => simpa [payloadOwners, isLocal] using ih
    | false =>
      simp only [payloadOwners, List.filter_cons, isLocal, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte]
      have distinct : ∀ o ∈ tail.filter Owner.workerLocal, head ≠ o := by
        intro o mem same
        have h := (List.mem_filter.mp mem).2
        simp [← same, isLocal] at h
      rw [keep head tail _ distinct, ih]
      rfl

private theorem close_payloads (own : List Owner) (out : Output Seen.Table)
    (ready : payloadOwners own = outputOwners out) : (close own out).KeepsPayloads := by
  exact (release_local own).trans ready

def eof (m : Methods) (x : Invocation) (offset : Nat) (s : Running)
    (own : List Owner) : Schedule (Output Seen.Table) own :=
  let ns := nanos x.samples s.reads
  let finish := fun owned status witness relation bit =>
    let result : BackendResult :=
      ⟨status,witness,relation,seen.len s.seen,s.generated,millis ns,0⟩
    close owned ⟨⟨result,s,.decided bit,s.reads + 1⟩,offset,[.done ns bit]⟩
  match m.accept x.graph s.subset with
  | none => .done none
  | some false => finish own .exhausted none none false
  | some true =>
    .issue .witnessCopy [.witness x.subject] [] fun _ =>
      .issue .relationCopy [.relation "in_language"] [] fun _ =>
        finish _ .found (some x.subject) (some "in_language") true

theorem eof_exact (m : Methods) (x : Invocation) (offset : Nat) (s : Running)
    (own : List Owner) : (eof m x offset s own).plan.result =
      (Timed.eof seen m x offset s).toOption := by
  unfold eof Timed.eof
  cases m.accept x.graph s.subset with
  | none => rfl
  | some bit => cases bit <;> rfl

abbrev Resume := (own : List Owner) → Running → Schedule (Output Seen.Table) own

/-- A fresh insertion clones its key before reserving table space. At a
growth cut the previous table is live, its slots are reclaimed on commit,
and its key vectors remain owned by the visited set. -/
def reserveTable (site : Site) (table : Seen.Table) (own : List Owner)
    (resume : (owners : List Owner) → Schedule α owners) : Schedule α own :=
  if table.rows.length < table.capacity then resume own
  else
    let capacity := max 4 (2 * table.capacity)
    let retired := if table.capacity = 0 then [] else [.table table.capacity]
    .issue site [.table capacity] retired fun _ => resume _

theorem reserveTable_capacity (table : Seen.Table) (full : ¬ table.rows.length < table.capacity) :
    (Owner.table (Seen.reserveOne Public.collisions table).capacity).bytes =
      32 * max 4 (2 * table.capacity) := by
  simp [Seen.reserveOne, full, Owner.bytes]

@[simp] theorem reserveTable_result (site : Site) (table : Seen.Table) (own : List Owner)
    (resume : (owners : List Owner) → Schedule α owners) (out : Option α)
    (agrees : ∀ owners, (resume owners).plan.result = out) :
    (reserveTable site table own resume).plan.result = out := by
  unfold reserveTable
  split <;> simp only [Schedule.result_issue, agrees]

def commit (x : Invocation) (s : Running) (ch : Scalar) (sample : Nat)
    (key : Key) (installed : Bool) (table : Seen.Table)
    (own : List Owner) (resume : Resume) : Schedule (Output Seen.Table) own :=
  .issue .release [] [subsetOwner x s.cursor] fun _ =>
    (resume _ {s with subset := key, seen := table, cursor := s.cursor + 1}).map
      (Output.prepend (.pass ch key installed sample))

def retain (x : Invocation) (offset : Nat) (s : Running) (ch : Scalar) (sample : Nat)
    (key : Key) (own : List Owner) (resume : Resume) : Schedule (Output Seen.Table) own :=
  if seen.contains s.seen key then
    commit x s ch sample key false s.seen own resume
  else if x.cap ≤ seen.len s.seen then
    close own (Timed.abortLoop seen x offset s ch sample (some key))
  else
    .issue .nextKey [.key (s.cursor + 1) key] [] fun _ =>
      let copy := seen.cloneKey key
      reserveTable .growTable s.seen _ fun owners =>
        let installed := (seen.insert s.seen copy).2
        commit x s ch sample key true installed owners resume

private theorem map_toOption (f : α → β) (out : Except Fault α) :
    (out.map f).toOption = out.toOption.map f := by
  cases out <;> rfl

theorem retain_exact (x : Invocation) (offset : Nat) (s : Running) (ch : Scalar)
    (sample : Nat) (key : Key) (own : List Owner) (resume : Resume)
    (next : Running → Except Fault (Output Seen.Table))
    (agrees : ∀ owners state, (resume owners state).plan.result = (next state).toOption) :
    (retain x offset s ch sample key own resume).plan.result =
      (Timed.retainKey seen x offset s ch sample key next).toOption := by
  unfold retain Timed.retainKey
  cases seen.contains s.seen key
  · by_cases full : x.cap ≤ seen.len s.seen <;> simp only [Bool.false_eq_true,↓reduceIte,full]
    · rfl
    · simp only [Schedule.result_issue, map_toOption]
      apply reserveTable_result
      intro owners
      simp only [commit, Schedule.result_issue, Schedule.result_map, agrees]
  · simp only [↓reduceIte,commit,Schedule.result_issue,Schedule.result_map,agrees,map_toOption]

def attempt (m : Methods) (x : Invocation) (offset : Nat) (s : Running)
    (ch : Scalar) (own : List Owner) (resume : Resume) : Schedule (Output Seen.Table) own :=
  let sample := nanos x.samples s.reads
  let polled := {s with reads := s.reads + 1}
  if asNanos x.deadlineMs ≤ sample then
    close own (Timed.abortLoop seen x offset polled ch sample none)
  else
    let pair := Timed.addOne s.generated
    if pair.2 then .done none
    else
      .issue .nextSubset [subsetOwner x (s.cursor + 1)] [] fun _ =>
        match m.advance x.graph x.slots s.subset ch with
        | none => .done none
        | some key =>
          retain x offset {polled with generated := pair.1} ch sample key _ resume

theorem attempt_exact (m : Methods) (x : Invocation) (offset : Nat) (s : Running)
    (ch : Scalar) (own : List Owner) (resume : Resume)
    (next : Running → Except Fault (Output Seen.Table))
    (agrees : ∀ owners state, (resume owners state).plan.result = (next state).toOption) :
    (attempt m x offset s ch own resume).plan.result =
      (MatchExecution.attempt MatchExecution.canonical seen m x offset s ch next).toOption := by
  rw [MatchExecution.attempt_exact]
  unfold attempt Timed.attempt
  by_cases late : asNanos x.deadlineMs ≤ nanos x.samples s.reads
  · simp only [late,↓reduceIte]
    rfl
  · simp only [late,↓reduceIte]
    cases overflow : (Timed.addOne s.generated).2 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,Schedule.result_issue]
      cases step : m.advance x.graph x.slots s.subset ch with
      | none => rfl
      | some key => exact retain_exact _ _ _ _ _ _ _ _ _ agrees

def drive (m : Methods) (x : Invocation) : Nat → Nat → Resume
  | 0, _, _, _ => .done none
  | fuel + 1, offset, own, state =>
    match ScalarRoute.read x.subject.toUTF8 offset with
    | none => .done none
    | some none => eof m x offset state own
    | some (some (ch,after)) => attempt m x after state ch own (drive m x fuel after)

theorem drive_exact (m : Methods) (x : Invocation) (fuel offset : Nat) (own : List Owner)
    (state : Running) : (drive m x fuel offset own state).plan.result =
      (DecodedMatch.drive MatchExecution.canonical seen m x fuel offset state).toOption := by
  induction fuel generalizing offset own state with
  | zero => rfl
  | succ fuel ih =>
    rw [drive,DecodedMatch.drive]
    simp only [show MatchExecution.nextSite MatchExecution.canonical false = 13 from rfl,
      show MatchExecution.nextSite MatchExecution.canonical true = 12 from rfl,↓reduceIte]
    cases ScalarRoute.read x.subject.toUTF8 offset with
    | none => rfl
    | some item =>
      cases item with
      | none => rw [MatchExecution.finish_exact]; exact eof_exact ..
      | some item =>
        obtain ⟨ch,after⟩ := item
        exact attempt_exact _ _ _ _ _ _ _ _ (ih after)

def start (m : Methods) (x : Invocation) : Schedule (Output Seen.Table) [] :=
  .issue .initialSubset [subsetOwner x 0] [] fun _ =>
    match m.start x.graph x.slots with
    | none => .done none
    | some initial =>
      .issue .initialKey [.key 0 initial] [] fun _ =>
        let owned := seen.cloneKey initial
        reserveTable .initialTable seen.new _ fun owners =>
          let table := (seen.insert seen.new owned).2
          drive m x (x.subject.toUTF8.size + 1) 0 owners ⟨initial,table,0,0,0⟩

theorem start_exact (m : Methods) (x : Invocation) : (start m x).plan.result =
    (DecodedMatch.worker MatchExecution.canonical seen m x).toOption := by
  unfold start DecodedMatch.worker
  simp only [Schedule.result_issue]
  cases m.start x.graph x.slots with
  | none => rfl
  | some initial =>
    apply reserveTable_result
    intro owners
    exact drive_exact ..

variable {files : PublicPin.Files}

def plan (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String) : Plan Cut ForwardMatch.Worker :=
  (start (ForwardMatch.methods c) (Public.invocation rs time.worker cfg graph input)).plan

theorem plan_exact (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String) :
    (plan c rs time cfg graph input).result = (ForwardMatch.worker c rs time cfg graph input).toOption := by
  have decoded := (MatchExecution.decode_exact (ForwardMatch.route c).base.shared.outer.core.exec.decoded).2.2
  simp only [plan,start_exact,ForwardMatch.worker,DefaultMatchCall.run_exact c.dispatch,decoded,seen]

theorem live_owners (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String)
    (denied : Cut → Bool) {paid : List Cut} {cut : Cut}
    (stopped : (plan c rs time cfg graph input).run denied = ⟨paid,.error (.denied cut)⟩) :
    paid.foldl Cut.applyOwners [] = cut.owners :=
  Schedule.live_owners stopped

private theorem eof_payloads (m : Methods) (x : Invocation) (offset : Nat) (state : Running)
    (own : List Owner) (empty : payloadOwners own = []) :
    (eof m x offset state own).KeepsPayloads := by
  unfold eof
  cases m.accept x.graph state.subset with
  | none => trivial
  | some bit =>
    cases bit
    · apply close_payloads
      exact empty
    · apply close_payloads
      change Owner.relation "in_language" :: Owner.witness x.subject :: payloadOwners own =
        [.relation "in_language", .witness x.subject]
      rw [empty]

private theorem reserveTable_payloads (site : Site) (table : Seen.Table) (own : List Owner)
    (resume : (owners : List Owner) → Schedule (Output Seen.Table) owners)
    (continues : ∀ owners, payloadOwners owners = [] → (resume owners).KeepsPayloads)
    (empty : payloadOwners own = []) :
    (reserveTable site table own resume).KeepsPayloads := by
  unfold reserveTable
  split
  · exact continues _ empty
  · apply continues
    rw [payloadOwners_apply]
    · exact empty
    · intro o mem
      by_cases disabled : table.capacity = 0
      · simp [disabled] at mem
      · have same : o = .table table.capacity := by simpa [disabled] using mem
        subst o
        rfl

private theorem commit_payloads (x : Invocation) (state : Running) (ch : Scalar) (sample : Nat)
    (key : Key) (installed : Bool) (table : Seen.Table) (own : List Owner) (resume : Resume)
    (continues : ∀ owners state, payloadOwners owners = [] → (resume owners state).KeepsPayloads)
    (empty : payloadOwners own = []) :
    (commit x state ch sample key installed table own resume).KeepsPayloads := by
  unfold commit
  apply Schedule.ends_map
  · apply continues
    rw [payloadOwners_apply]
    · exact empty
    · intro o mem
      have same : o = subsetOwner x state.cursor := by simpa using mem
      subst o
      rfl
  · intro owners out preserves
    exact preserves

private theorem retain_payloads (x : Invocation) (offset : Nat) (state : Running) (ch : Scalar)
    (sample : Nat) (key : Key) (own : List Owner) (resume : Resume)
    (continues : ∀ owners state, payloadOwners owners = [] → (resume owners state).KeepsPayloads)
    (empty : payloadOwners own = []) :
    (retain x offset state ch sample key own resume).KeepsPayloads := by
  unfold retain
  split
  · exact commit_payloads _ _ _ _ _ _ _ _ _ continues empty
  · split
    · exact close_payloads _ _ empty
    · apply reserveTable_payloads
      · intro owners live
        exact commit_payloads _ _ _ _ _ _ _ _ _ continues live
      · exact empty

private theorem attempt_payloads (m : Methods) (x : Invocation) (offset : Nat)
    (state : Running) (ch : Scalar) (own : List Owner) (resume : Resume)
    (continues : ∀ owners state, payloadOwners owners = [] → (resume owners state).KeepsPayloads)
    (empty : payloadOwners own = []) :
    (attempt m x offset state ch own resume).KeepsPayloads := by
  by_cases late : asNanos x.deadlineMs ≤ nanos x.samples state.reads
  · simp only [attempt, late, ↓reduceIte]
    exact close_payloads _ _ empty
  · simp only [attempt, late, ↓reduceIte]
    cases (Timed.addOne state.generated).2 with
    | true => trivial
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases m.advance x.graph x.slots state.subset ch with
      | none => trivial
      | some key => exact retain_payloads _ _ _ _ _ key _ _ continues empty

private theorem drive_payloads (m : Methods) (x : Invocation) (fuel offset : Nat)
    (own : List Owner) (state : Running) (empty : payloadOwners own = []) :
    (drive m x fuel offset own state).KeepsPayloads := by
  induction fuel generalizing offset own state with
  | zero => trivial
  | succ fuel ih =>
    rw [drive]
    cases ScalarRoute.read x.subject.toUTF8 offset with
    | none => trivial
    | some item =>
      cases item with
      | none => exact eof_payloads _ _ _ _ _ empty
      | some next =>
        rcases next with ⟨ch,after⟩
        exact attempt_payloads _ _ _ _ _ _ _ (ih after) empty

theorem start_payloads (m : Methods) (x : Invocation) : (start m x).KeepsPayloads := by
  unfold start
  cases m.start x.graph x.slots with
  | none => trivial
  | some initial =>
    apply reserveTable_payloads
    · intro owners empty
      exact drive_payloads _ _ _ _ _ _ empty
    · rfl

/-- A successful worker receipt moves exactly its copied witness and relation
into report construction. The same paid fold measures every search denial. -/
theorem handoff (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (input : String) (denied : Cut → Bool)
    {paid : List Cut} {out : ForwardMatch.Worker}
    (ran : (plan c rs time cfg graph input).run denied = ⟨paid,.ok out⟩) :
    paid.foldl Cut.applyOwners [] = outputOwners out :=
  Schedule.ends_run (post := fun owners value => owners = outputOwners value)
    (start_payloads ..) ran

end RegexRel.SourceMatch.Trust.RunWorker
