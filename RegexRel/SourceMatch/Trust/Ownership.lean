module
public import RegexRel.SourceMatch.Trust.StorageFrames
public import RegexRel.SourceRelation.Checked.Workers
public import RegexRel.SourceRelation.Checked.Preflight

/-! Execute the normal unary insertion from a projection of the live registers.
The caller transfers ownership of the step vector to a local key. The clone
frame borrows its first field and returns an independent value. HashSet
receives the clone by move. The original is dropped on either refusal or a
duplicate, or transferred into the node on append. The set effect, vector
clone, node/queue push and normal destructor completion are abstract services.
The names of the two live frames are local to each insertion projection.
No physical pointer, allocator or unwind argument is used here. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Ownership

open StorageFrames
open SourceRelation
open RustNfaArena (Nfa)
open RustSearchMachine (Query Profile)
open RustSearchStorage (Store nodeAt Node visitedLookup)
open RustSearchSuccessor (Attempt)
open RustSearchExpand (ObservationSupply)

abbrev Keys := List (List Nat)

def keyRef : Ref := ⟨0,83,1,.whole,false⟩
def setRef : Ref := ⟨0,14,1,.whole,true⟩
def fieldRef : Ref := { keyRef with projection := .keyField 0 }

/-- Execute one nonterminal block using its dynamic frame and program point.
The terminal blocks are observed by the existing fuelled interpreter. -/
def advance (p : Program) (s : State) : Option State := do
  let top ← s.frames.head?
  let block ← p.lookupBlock top.owner top.block
  let after ← block.statements.foldlM executeStatement s
  executeExit after block.exit

theorem advance_run {p : Program} {s s' : State} (step : advance p s = some s') (n : Nat) :
    run p (n+1) s = run p n s' := by
  unfold advance at step
  obtain ⟨top,h,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨block,b,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨after,a,step⟩ := Option.bind_eq_some_iff.mp step
  rw [run]
  simp only [h,Bind.bind,Option.bind_some,b,a]
  cases e : block.exit <;> rw [e] at step
  all_goals first | exact (by cases step) | exact (by simp only [step, Option.bind_some])

def suspended (items : List Nat) (visited : Keys) : Frame :=
  ⟨0,.worker,52,[(92,⟨2,none⟩),(90,⟨1,some (.reference setRef)⟩),
    (83,⟨1,some (.key items)⟩),(84,⟨2,none⟩),(14,⟨1,some (.visited visited)⟩)],none⟩

def entered (items : List Nat) (visited : Keys) : State :=
  ⟨[⟨1,.cloneKey,0,[(1,⟨1,some (.reference keyRef)⟩)],some ⟨91,53⟩⟩,
      suspended items visited],2,[]⟩

def cloned (items : List Nat) (visited : Keys) : State :=
  ⟨[⟨1,.cloneKey,1,[(2,⟨1,some (.vector items)⟩),(3,⟨1,some (.reference fieldRef)⟩),
      (1,⟨1,some (.reference keyRef)⟩)],some ⟨91,53⟩⟩,suspended items visited],2,[]⟩

def returned (items : List Nat) (visited : Keys) : State :=
  ⟨[{(suspended items visited).write 91 (some (.key items)) with block := 53}],2,[]⟩

def consumed (items : List Nat) (visited : Keys) (fresh : Bool) : State :=
  ⟨[⟨0,.worker,54,[(89,⟨1,some (.boolean fresh)⟩),
    (14,⟨2,some (.visited (if fresh then visited ++ [items] else visited))⟩),
    (91,⟨2,none⟩),(90,⟨2,none⟩),(92,⟨2,none⟩),(83,⟨1,some (.key items)⟩),(84,⟨2,none⟩)],none⟩],2,[]⟩

def branch (items : List Nat) (visited : Keys) (fresh : Bool) : State :=
  ⟨[⟨0,.worker,if fresh then 55 else 56,[(89,⟨2,none⟩),
    (14,⟨2,some (.visited (if fresh then visited ++ [items] else visited))⟩),
    (91,⟨2,none⟩),(90,⟨2,none⟩),(92,⟨2,none⟩),(83,⟨1,some (.key items)⟩),(84,⟨2,none⟩)],none⟩],2,[]⟩

def dropped (visited : Keys) (next : Nat) : State :=
  ⟨[⟨0,.worker,next,[(83,⟨2,none⟩),(89,⟨2,none⟩),(14,⟨2,some (.visited visited)⟩),
    (91,⟨2,none⟩),(90,⟨2,none⟩),(92,⟨2,none⟩),(84,⟨2,none⟩)],none⟩],2,[(0,83)]⟩

theorem push_clone (items : List Nat) (visited : Keys) :
    advance canonicalProgram (seed items visited) = some (entered items visited) := by rfl

theorem vector_projection (items : List Nat) (visited : Keys) :
    advance canonicalProgram (entered items visited) = some (cloned items visited) ∧
    (cloned items visited).readRef fieldRef = some (.vector items) := by
  exact ⟨rfl,rfl⟩

theorem pop_clone (items : List Nat) (visited : Keys) :
    advance canonicalProgram (cloned items visited) = some (returned items visited) ∧
    (returned items visited).readRef ⟨1,2,1,.whole,false⟩ = none ∧
    (returned items visited).readRef keyRef = some (.key items) := by
  exact ⟨rfl,rfl,rfl⟩

theorem insert_move (items : List Nat) (visited : Keys) :
    advance canonicalProgram (returned items visited) =
      some (consumed items visited (!visited.contains items)) := by rfl

theorem switch_insert (items : List Nat) (visited : Keys) (fresh : Bool) :
    advance canonicalProgram (consumed items visited fresh) = some (branch items visited fresh) := by
  cases fresh <;> rfl

theorem drop_duplicate (items : List Nat) (visited : Keys) :
    advance canonicalProgram (branch items visited false) = some (dropped visited 39) := by rfl


/-- Call/return composition includes the register file, not simply the result
of HashSet::insert. Six blocks suffice when a node remains to be allocated.
The duplicate path needs one additional block for its destructor. -/
theorem run_insertion (items : List Nat) (visited : Keys) :
    run canonicalProgram 7 (seed items visited) =
      some (if visited.contains items then dropped visited 39 else branch items visited true) := by
  rw [advance_run (push_clone items visited) 6,
    advance_run (vector_projection items visited).1 5,
    advance_run (pop_clone items visited).1 4,
    advance_run (insert_move items visited) 3,
    advance_run (switch_insert items visited _) 2]
  cases visited.contains items with
  | false => rfl
  | true =>
    change run _ 2 (branch items visited false) = _
    rw [advance_run (drop_duplicate items visited) 1]
    rfl

theorem checked_program {mir : String} {p : Program} (accepted : checkedDecode mir = some p) :
    p = canonicalProgram := by
  unfold checkedDecode at accepted
  split at accepted
  · unfold decode at accepted
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp next
    exact (checked_blocks_sound next).1
  · contradiction

theorem checked_insertion {mir : String} {p : Program} (accepted : checkedDecode mir = some p)
    (items : List Nat) (visited : Keys) :
    run p 7 (seed items visited) =
      some (if items ∈ visited then dropped visited 39 else branch items visited true) := by
  rw [checked_program accepted,run_insertion]
  simp

/-- The mutable borrow, clone and vector have all been consumed. The borrow
to the set taken before insertion cannot be used again, even on a duplicate. -/
def cleared (s : State) : Prop :=
  s.frames.length = 1 ∧ s.nextFrame = 2 ∧ s.readRef setRef = none ∧
  ∀ r ∈ [84,89,90,91,92], s.readOperand (.move r) = none

theorem registers_cleared {mir : String} {p : Program} (accepted : checkedDecode mir = some p)
    (items : List Nat) (visited : Keys) {s : State} (ok : run p 7 (seed items visited) = some s) :
    cleared s ∧ s.readRef fieldRef =
      if items ∈ visited then none else some (.vector items) := by
  rw [checked_insertion accepted] at ok
  cases ok
  by_cases h : items ∈ visited <;> simp only [h,↓reduceIte]
  all_goals
    refine ⟨⟨rfl,rfl,rfl,?_⟩,rfl⟩
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The original key dies on the refusal arm after result construction. -/
theorem refusal_drop (items : List Nat) (visited : Keys) :
    executeExit (branch items visited true) (.drop 83 70) =
      some (dropped (visited ++ [items]) 70) := by rfl

theorem no_double_drop (visited : Keys) (next k : Nat) :
    executeExit (dropped visited next) (.drop 83 k) = none ∧
      (dropped visited next).readRef keyRef = none ∧
      (dropped visited next).readRef fieldRef = none := by
  exact ⟨rfl,rfl,rfl⟩

/-- Transfer through the intermediate register used by bb62. -/
def moveNode (s : State) : Option (List Nat × State) := do
  let (.key payload,after) ← s.readOperand (.move 83) | none
  let staged ← after.writeTop 106 (.key payload)
  let (.key result,finish) ← staged.readOperand (.move 106) | none
  pure (result,finish)

theorem transfer_to_node (items : List Nat) (visited : Keys) :
    ∃ finish, moveNode (branch items visited true) = some (items, finish) ∧
      finish.dropped = [] ∧ finish.readRef keyRef = none ∧ finish.readRef fieldRef = none ∧
      finish.readOperand (.move 83) = none ∧ finish.readOperand (.move 106) = none ∧
      executeExit finish (.drop 83 70) = none := by
  let finish : State := ⟨[⟨0,.worker,55,[(106,⟨2,none⟩),(83,⟨2,none⟩),
      (89,⟨2,none⟩),(14,⟨2,some (.visited (visited ++ [items]))⟩),
      (91,⟨2,none⟩),(90,⟨2,none⟩),(92,⟨2,none⟩),(84,⟨2,none⟩)],none⟩],2,[]⟩
  exact ⟨finish,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


def project (p : Program) (x : Option Scalar) : Option (Option Scalar) := do
  let result ← run p 2 (optionSeed (x.map RustDebugChar.toChar))
  let top ← result.frames.head?
  match top.block with
  | 43 => return none
  | 42 =>
    let .char c ← top.read 72 | none
    return some (RustDebugChar.ofChar c)
  | _ => none

theorem project_exact (x : Option Scalar) : project canonicalProgram x = some x := by
  cases x with
  | none => rfl
  | some c =>
    change some (some (RustDebugChar.ofChar (RustDebugChar.toChar c))) = _
    rw [RustDebugChar.ofChar_toChar]

def increment (p : Program) (n : Nat) : Option Nat := do
  let result ← run p 2 (counterSeed n)
  let top ← result.frames.head?
  let .usize count ← top.read 19 | none
  return count

def maxWord := usizeModulus - 1

private def incResult (n : Nat) : State :=
  ⟨[⟨0,.worker,49,[(82,⟨2,some (.checkedSum (some n) none)⟩),
    (19,⟨1,some (.usize (n-1))⟩)],none⟩],1,[]⟩

private theorem safe_sum (n : Nat) (h : n < maxWord) :
    executeStatement (counterSeed n) (.checkedIncrement 82 (.copy 19)) =
      (counterSeed n).writeTop 82 (.checkedSum (some (n+1)) (some false)) := by
  have base : usizeModulus.ble n = false := by
    have room : n < usizeModulus := by unfold maxWord at h; omega
    exact Bool.eq_false_iff.mpr (by intro hn; rw [Nat.ble_eq] at hn; exact Nat.not_le_of_lt room hn)
  have inc : (n+1 == usizeModulus) = false := by
    have ne : n + 1 ≠ usizeModulus := by unfold maxWord at h; omega
    exact beq_eq_false_iff_ne.mpr ne
  change (if usizeModulus.ble n then none else
    (counterSeed n).writeTop 82
      (.checkedSum (some (if n+1 == usizeModulus then 0 else n+1)) (some (n+1 == usizeModulus)))) = _
  rw [base,inc]
  rfl

theorem increment_exact (n : Nat) (h : n < maxWord) :
    increment canonicalProgram n = some (n+1) := by
  have reached : advance canonicalProgram (counterSeed n) = some (incResult (n+1)) := by
    change ([Statement.checkedIncrement 82 (.copy 19)].foldlM executeStatement (counterSeed n) >>=
      fun s => executeExit s (.assertNoOverflow 82 49)) = _
    simp only [List.foldlM_cons,List.foldlM_nil,safe_sum n h]
    rfl
  unfold increment
  rw [advance_run reached 1]
  rfl

theorem increment_rejects (n : Nat) (tooLarge : maxWord ≤ n) :
    increment canonicalProgram n = none := by
  by_cases eq : n = maxWord
  · subst n; rfl
  have bad : usizeModulus.ble n = true := by
    rw [Nat.ble_eq]
    unfold maxWord at *
    omega
  have fail : executeStatement (counterSeed n) (.checkedIncrement 82 (.copy 19)) = none := by
    change (if usizeModulus.ble n then none else
      (counterSeed n).writeTop 82
        (.checkedSum (some (if n+1 == usizeModulus then 0 else n+1)) (some (n+1 == usizeModulus)))) = _
    rw [bad]
    rfl
  have failedRun : run canonicalProgram 2 (counterSeed n) = none := by
    change ([Statement.checkedIncrement 82 (.copy 19)].foldlM executeStatement (counterSeed n) >>=
      fun s => executeExit s (.assertNoOverflow 82 49) >>= run canonicalProgram 1) = none
    simp only [List.foldlM_cons,List.foldlM_nil,fail]
    rfl
  simp [increment,failedRun]


abbrev Live (graph : Nfa) := RustSearchInit.State (.single graph)

variable {g : Nfa}

/-- Use the owned set returned by the frame interpreter. Test capacity only
for a fresh key. No equality test on the input key is repeated here. -/
def dispatch (edges : Checked.Expansion.Program) (cap parent : Nat) (letter : Scalar)
    (advanced : Live g) (s : State) : Option (Attempt (.single g)) := do
  let top ← s.frames.head?
  let .visited visited ← top.read 14 | none
  let inserted := {advanced.store with visited := visited}
  let id := inserted.nodes.length
  match top.block with
  | 39 => pure (.duplicate {advanced with store := inserted})
  | 55 =>
    match ← edges.insertedBranch (.single g) true id cap with
    | .duplicate => none
    | .refused =>
      let _ ← executeExit s (.drop 83 70)
      pure (.limit {advanced with store := inserted})
    | .append =>
      let (moved,_) ← moveNode s
      let nodes := inserted.nodes ++ [Node.mk moved (some (parent,letter))]
      pure (.queued id {advanced with store := {inserted with nodes,queue := inserted.queue ++ [id]}})
  | _ => none

theorem dispatch_duplicate (cap parent : Nat) (letter : Scalar) (after : Live g) :
    dispatch Checked.Expansion.canonical cap parent letter after (dropped after.store.visited 39) =
      some (.duplicate after) := by rfl

theorem dispatch_fresh (cap parent : Nat) (letter : Scalar) (after : Live g) (items : List Nat) :
    dispatch Checked.Expansion.canonical cap parent letter after (branch items after.store.visited true) =
      let inserted := {after.store with visited := after.store.visited ++ [items]}
      let id := after.store.nodes.length
      if cap ≤ id then some (.limit {after with store := inserted})
      else some (.queued id {after with store := {inserted with
        nodes := inserted.nodes ++ [Node.mk items (some (parent,letter))]
        queue := inserted.queue ++ [id]}}) := by
  unfold dispatch
  simp only [branch,Bind.bind,Option.bind_some,List.head?_cons]
  rw [Checked.Expansion.canonical_fresh]
  by_cases full : cap ≤ after.store.nodes.length <;> simp only [full,↓reduceIte] <;> rfl

def attempt (p : Program) (edges : Checked.Expansion.Program) (profile : Profile (.single g))
    (cap : Nat) (before : Live g) (parent : Nat) (letter : Scalar) :
    Option (Attempt (.single g)) := do
  let generated ← increment p before.generated
  let current ← nodeAt before.store parent
  let key ← RustSearchMachine.step (.single g) profile current.key letter
  let outcome ← run p 7 (seed key before.store.visited)
  dispatch edges cap parent letter {before with generated} outcome

theorem attempt_exact (profile : Profile (.single g)) (cap : Nat) (before : Live g)
    (parent : Nat) (letter : Scalar) (room : before.generated < maxWord) :
    attempt canonicalProgram Checked.Expansion.canonical profile cap before parent letter =
      SourceRelation.Search.attempt profile cap before parent letter := by
  unfold attempt SourceRelation.Search.attempt
  rw [increment_exact _ room]
  cases selected : nodeAt before.store parent with
  | none => rfl
  | some current =>
    simp only [Bind.bind,Option.bind_some]
    cases computed : RustSearchMachine.step (.single g) profile current.key letter with
    | none => rfl
    | some key =>
      simp only [Option.bind_some,run_insertion]
      by_cases present : key ∈ before.store.visited
      · simp only [List.contains_iff_mem,present,RustSearchStorage.visited_lookup_exact,
          ↓reduceIte]
        rfl
      · simp only [List.contains_iff_mem,present,RustSearchStorage.visited_lookup_exact,
          ↓reduceIte]
        exact dispatch_fresh cap parent letter {before with generated := before.generated + 1} key

/-- Like the original worker, read the edge clock before touching generated
or constructing a key, with a projected Option discriminant on every pass. -/
def expand (p : Program) (edges : Checked.Expansion.Program) (profile : Profile (.single g))
    (cap parent deadline : Nat) (clock : ObservationSupply) :
    List Scalar → Live g → Option (RustSearchExpand.Result (.single g))
  | [], before => do
    let .none ← project p none | none
    pure (.complete before)
  | letter :: later, before => do
    let some actual ← project p (some letter) | none
    let polled := RustSearchExpand.poll before
    let late ← Checked.Expansion.deadlineStops (.single g)
      (edges.singleEdges.deadlineTarget (clock before.observations) deadline)
    if late then pure (.timeout polled (actual :: later)) else
      match ← attempt p edges profile cap polled parent actual with
      | .limit after => pure (.limit after later)
      | .duplicate after | .queued _ after => expand p edges profile cap parent deadline clock later after

theorem expand_exact (profile : Profile (.single g)) (cap parent deadline : Nat)
    (clock : ObservationSupply) (letters : List Scalar) (before : Live g)
    (room : before.generated + letters.length ≤ maxWord) :
    expand canonicalProgram Checked.Expansion.canonical profile cap parent deadline clock letters before =
      SourceRelation.Search.expand profile cap parent deadline clock letters before := by
  induction letters generalizing before with
  | nil => rfl
  | cons letter later ih =>
    rw [expand,SourceRelation.Search.expand]
    have time := Checked.Expansion.canonical_deadline (.single g) (clock before.observations) deadline
    change Checked.Expansion.deadlineStops (.single g)
      (Checked.Expansion.canonical.singleEdges.deadlineTarget _ _) = _ at time
    simp only [project_exact, Bind.bind,Option.bind_some,time,decide_eq_true_eq]
    by_cases late : deadline ≤ clock before.observations
    · simp [late]
    · have fits : (RustSearchExpand.poll before).generated < maxWord := by
        change before.generated < maxWord
        simp only [List.length_cons] at room
        omega
      simp only [late,↓reduceIte,attempt_exact profile cap _ parent letter fits]
      cases h : SourceRelation.Search.attempt profile cap (RustSearchExpand.poll before) parent letter with
      | none => rfl
      | some out =>
        have count := Checked.Expansion.source_attempt_generated profile cap parent
          (RustSearchExpand.poll before) letter out h
        cases out with
        | limit => rfl
        | duplicate after | queued _ after =>
          change after.generated = before.generated + 1 at count
          apply ih
          simp only [List.length_cons] at room
          omega


/-- A local invariant is enough to bound every next representative scan.
It speaks only about the concrete keys present in the node arena. -/
def validNodes (s : Live g) : Prop :=
  ∀ node ∈ s.store.nodes, RustSearchMachine.Valid (.single g) node.key

def preserves : Attempt (.single g) → Prop
  | .duplicate s | .queued _ s => validNodes s
  | .limit _ => True

theorem attempt_valid (profile : Profile (.single g)) (cap : Nat) (before : Live g)
    (parent : Nat) (letter : Scalar) (valid : validNodes before)
    (out : Attempt (.single g))
    (ran : SourceRelation.Search.attempt profile cap before parent letter = some out) :
    preserves out := by
  unfold SourceRelation.Search.attempt at ran
  cases selected : nodeAt before.store parent with
  | none => simp [selected] at ran
  | some node =>
    have keyValid := valid node (List.mem_of_getElem? selected)
    obtain ⟨key,moved,validKey,_⟩ :=
      RustSearchMachine.key_step_correct (.single g) profile node.key keyValid letter
    simp only [selected,moved,Bind.bind,Option.bind_some] at ran
    split at ran
    · cases ran
      exact valid
    · split at ran
      · cases ran; trivial
      · cases ran
        intro other h
        rcases List.mem_append.mp h with earlier | added
        · exact valid _ earlier
        · obtain rfl := List.mem_singleton.mp added
          exact validKey

theorem scan_preserves (profile : Profile (.single g)) (cap parent deadline : Nat)
    (clock : ObservationSupply) (letters : List Scalar) (before after : Live g)
    (valid : validNodes before)
    (ran : SourceRelation.Search.expand profile cap parent deadline clock letters before =
      some (.complete after)) :
    validNodes after ∧ after.generated = before.generated + letters.length := by
  induction letters generalizing before with
  | nil =>
    simp only [SourceRelation.Search.expand, Option.some.injEq,
      RustSearchExpand.Result.complete.injEq] at ran
    subst after
    exact ⟨valid,rfl⟩
  | cons letter later ih =>
    rw [SourceRelation.Search.expand] at ran
    split at ran
    · cases ran
    · cases h : SourceRelation.Search.attempt profile cap (RustSearchExpand.poll before)
          parent letter with
      | none => simp [h] at ran
      | some result =>
        have kept := attempt_valid profile cap (RustSearchExpand.poll before) parent letter valid result h
        have generated := Checked.Expansion.source_attempt_generated profile cap parent
          (RustSearchExpand.poll before) letter result h
        cases result with
        | limit => simp [h] at ran
        | duplicate next | queued _ next =>
          simp only [h,Bind.bind,Option.bind_some] at ran
          obtain ⟨validOut,num⟩ := ih next kept ran
          change next.generated = before.generated + 1 at generated
          exact ⟨validOut,by simp only [List.length_cons]; omega⟩

open RustSearchResources (fanout)
open RustSearchExpand (outgoing representatives)

def expandAt (p : Program) (edges : Checked.Expansion.Program) (profile : Profile (.single g))
    (cap deadline : Nat) (clock : ObservationSupply) (id : Nat) (before : Live g) :
    Option (RustSearchExpand.Result (.single g)) := do
  let node ← nodeAt before.store id
  let labels ← outgoing (.single g) node.key
  expand p edges profile cap id deadline clock (representatives labels) before

theorem fanout_bound (s : Live g) (id : Nat) (valid : validNodes s)
    {node : Node (.single g)} {labels : List RustAstAdapter.CheckedSet}
    (selected : nodeAt s.store id = some node) (listed : outgoing (.single g) node.key = some labels) :
    (representatives labels).length ≤ fanout (.single g) :=
  (RustSearchExpand.length_bound labels).trans
    (RustSearchResources.outgoing_bound _ node.key labels
      (valid node (List.mem_of_getElem? selected)) listed)

theorem expandAt_exact (profile : Profile (.single g)) (cap deadline : Nat)
    (clock : ObservationSupply) (id : Nat) (before : Live g)
    (valid : validNodes before) (room : before.generated + fanout (.single g) ≤ maxWord) :
    expandAt canonicalProgram Checked.Expansion.canonical profile cap deadline clock id before =
      SourceRelation.Search.expandAt profile cap id deadline clock before := by
  unfold expandAt SourceRelation.Search.expandAt
  cases selected : nodeAt before.store id with
  | none => rfl
  | some node =>
    simp only [Bind.bind,Option.bind_some]
    cases listed : outgoing (.single g) node.key with
    | none => rfl
    | some labels =>
      exact expand_exact profile cap id deadline clock (representatives labels) before
        ((Nat.add_le_add_left (fanout_bound before id valid selected listed) _).trans room)

theorem expandAt_preserves (profile : Profile (.single g)) (cap deadline : Nat)
    (clock : ObservationSupply) (id : Nat) (before after : Live g)
    (valid : validNodes before)
    (done : SourceRelation.Search.expandAt profile cap id deadline clock before =
      some (.complete after)) :
    validNodes after ∧ after.generated ≤ before.generated + fanout (.single g) := by
  unfold SourceRelation.Search.expandAt at done
  obtain ⟨node,selected,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨labels,listed,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨valid',num⟩ := scan_preserves profile cap id deadline clock _ before after valid done
  rw [num]
  exact ⟨valid',Nat.add_le_add_left (fanout_bound before id valid selected listed) _⟩


open RustSearchStorage (queuePop)
open RustSearchDriver (Report)

theorem loop_exact (profile : Profile (.single g)) (cap deadline : Nat)
    (clock : ObservationSupply) (fuel : Nat) (before : Live g)
    (valid : validNodes before)
    (room : before.generated + fuel * fanout (.single g) ≤ maxWord) :
    Checked.loop (Checked.readHead Checked.supported deadline clock)
      (expandAt canonicalProgram Checked.Expansion.canonical profile cap deadline clock) fuel before =
    SourceRelation.Search.drive profile cap deadline clock fuel before := by
  induction fuel generalizing before with
  | zero =>
    rw [Checked.loop,Checked.head_supported,Checked.headSpec,SourceRelation.Search.drive]
    cases queuePop before.store <;> rfl
  | succ gas ih =>
    rw [Checked.loop,Checked.head_supported,Checked.headSpec,SourceRelation.Search.drive]
    cases pop : queuePop before.store with
    | none => rfl
    | some pair =>
      obtain ⟨id,store⟩ := pair
      let state := RustSearchExpand.poll {before with store := store}
      have nodes : store.nodes = before.store.nodes := by
        unfold queuePop at pop
        split at pop <;> cases pop
        rfl
      have active : validNodes state := by
        intro node mem
        exact valid node (nodes ▸ (show node ∈ store.nodes from mem))
      have count : state.generated = before.generated := rfl
      rw [Nat.succ_mul] at room
      by_cases late : deadline ≤ clock before.observations
      · simp [late]
      · simp only [late, ↓reduceIte, Bind.bind]
        cases nodeAt state.store id with
        | none => rfl
        | some node =>
          simp only [Option.bind_some]
          cases RustSearchMachine.queryBad (.single g) node.key with
          | none => rfl
          | some hit =>
            simp only [Option.bind_some]
            cases hit with
            | true => cases SourceRelation.Search.sourceReconstruct state.store id <;> rfl
            | false =>
              change (expandAt _ _ _ _ _ _ id state >>= _) =
                (SourceRelation.Search.expandAt profile cap id deadline clock state >>= _)
              rw [expandAt_exact profile cap deadline clock id state active (by omega)]
              cases ran : SourceRelation.Search.expandAt profile cap id deadline clock state with
              | none => rfl
              | some result =>
                cases result with
                | complete after =>
                  obtain ⟨kept,used⟩ :=
                    expandAt_preserves profile cap deadline clock id state after active ran
                  exact ih after kept (by omega)
                | timeout | limit => rfl

def execute (p : Program) (image : Checked.Image) (profile : Profile (.single g))
    (cap deadline : Nat) (clock : ObservationSupply) : Option (Report (.single g)) :=
  (Checked.readSeed image profile).bind (Checked.loop (Checked.readHead image deadline clock)
    (expandAt p image.edges profile cap deadline clock) (max 1 cap))

def fromImage (mir : String) (profile : Profile (.single g)) (cap deadline : Nat)
    (clock : ObservationSupply) : Option (Report (.single g)) := do
  let image ← Checked.decode mir
  let program ← checkedDecode mir
  execute program image profile cap deadline clock

theorem execute_exact {mir : String} {p : Program} {image : Checked.Image}
    (admitted : Checked.decode mir = some image) (owned : checkedDecode mir = some p)
    (profile : Profile (.single g)) (cap deadline : Nat) (clock : ObservationSupply)
    (positive : 0 < cap) (room : cap * fanout (.single g) ≤ maxWord) :
    execute p image profile cap deadline clock =
      SourceRelation.Search.run profile cap deadline clock := by
  obtain rfl := (Checked.decode_iff.mp admitted).2.2
  obtain rfl := checked_program owned
  obtain ⟨key,started,valid,_⟩ := RustSearchMachine.start_correct (.single g) profile
  rw [execute, Checked.seed_supported,Checked.seedSpec,SourceRelation.Search.run]
  simp only [started,Bind.bind,Option.bind_some,max_eq_right (Nat.succ_le_of_lt positive)]
  apply loop_exact
  · intro node h
    simp only [RustSearchInit.rootStore,List.mem_singleton] at h
    subst node
    exact valid
  · simpa using room

theorem unary_refines {mir : String} {p : Program} {image : Checked.Image}
    (admitted : Checked.decode mir = some image) (owned : checkedDecode mir = some p)
    (profile : Profile (.single g)) (cap deadline : Nat) (clock : ObservationSupply)
    (safe : Resource.prepareCheck cap ⟨.single g,profile⟩ = true) :
    fromImage mir profile cap deadline clock = RustSearchDriver.run profile cap deadline clock := by
  have width := (Resource.prepare_check_width cap ⟨.single g,profile⟩ safe).2
  simp only [fromImage,admitted,owned,Bind.bind,Option.bind_some]
  exact (execute_exact admitted owned profile cap deadline clock width.positive width.transitions).trans
    (SourceRelation.Search.run_exact profile cap deadline clock width.positive)

end RegexRel.SourceMatch.Trust.Ownership
