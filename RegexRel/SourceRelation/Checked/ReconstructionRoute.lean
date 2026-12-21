module

public import RegexRel.SourceRelation.Checked.KeyRoute
public import RegexRel.SourceRelation.Checked.CallRoute

/-! The Found arms pass the popped index and current node slice to
reconstruct, then put its String into BackendResult.witness. The checked
driver leaves the FIFO suffix in the final store, which determines that
popped index. Rebuilding the word needs no witness payload from the
worker report. Allocation, Vec and String services use their normal-return
contracts. The byte allowance is a checker bound on the UTF-8 result. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ReconstructionRoute

open SourceMatch.Artifact (rows)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)
open RustSearchMachine (Query Profile)
open RustSearchStorage (Store nodeAt)
open RustSearchDriver (Report DriverTrace QueueImage)
open RustSearchExpand (ObservationSupply)
open RustSearchWitness (encode)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Wrap where
  | someAt (target source : Nat)
  | noneAt (target : Nat)
  deriving DecidableEq, Repr

structure FoundArm where
  borrow : Nat
  borrowFrom : Nat
  slice : Nat
  derefFrom : Nat
  text : Nat
  sliceArg : Nat
  headArg : Nat
  wrap : Wrap
  witnessArg : Nat
  deriving DecidableEq, Repr

def readWrap (line : String) : Option Wrap :=
  match CallRoute.scan
    "        _§ = std::option::Option::<std::string::String>::Some(copy _§);".toList line.toList with
  | some [target,source] => some (.someAt target source)
  | _ => do
    let [target] ← CallRoute.scan
      "        _§ = std::option::Option::<std::string::String>::None;".toList line.toList | none
    return .noneAt target

/-- Read the operand IDs in the selected successful extraction arms.
The timing calls through the arms are handled by ClockSites. -/
def readSingle (image : Array String) : Option FoundArm := do
  let [borrow,owner,slice,deref,text,view,head,witness] ← CallRoute.lines image [
    (13901, "fn analysis::search_single(_1: &Nfa, _2: &Config) -> BackendResult {"),
    (14207, "    bb24: {"),
    (14208, "        _§ = &_§;"),
    (14209, "        _§ = <Vec<analysis::SearchNode<SubsetKey>> as Deref>::deref(copy _§) -> [return: bb25, unwind unreachable];"),
    (14212, "    bb25: {"),
    (14213, "        _§ = analysis::reconstruct::<SubsetKey>(copy _§, copy _§) -> [return: bb26, unwind unreachable];"),
    (14227, "        _50 = BackendStatus::Found;"),
    (14241, "        _0 = BackendResult { status: move _50, witness: move _§, relation: move _52, visited_states: move _55, generated_transitions: move _57, analysis_ms: copy _38, witness_extraction_ms: copy _46 };")] | none
  return ⟨borrow,owner,slice,deref,text,view,head,← image[14227]? >>= readWrap,witness⟩

def readPair (image : Array String) : Option FoundArm := do
  let [borrow,owner,slice,deref,text,view,head,witness] ← CallRoute.lines image [
    (13240, "fn analysis::search_product(_1: Query, _2: &Nfa, _3: &Nfa, _4: &Config) -> BackendResult {"),
    (13600, "    bb29: {"),
    (13601, "        _§ = &_§;"),
    (13602, "        _§ = <Vec<analysis::SearchNode<analysis::ProductKey>> as Deref>::deref(copy _§) -> [return: bb30, unwind unreachable];"),
    (13605, "    bb30: {"),
    (13606, "        _§ = analysis::reconstruct::<analysis::ProductKey>(copy _§, copy _§) -> [return: bb31, unwind unreachable];"),
    (13620, "        _61 = BackendStatus::Found;"),
    (13633, "        _0 = BackendResult { status: move _61, witness: move _§, relation: move _63, visited_states: move _65, generated_transitions: move _67, analysis_ms: copy _49, witness_extraction_ms: copy _57 };")] | none
  return ⟨borrow,owner,slice,deref,text,view,head,← image[13620]? >>= readWrap,witness⟩

structure Program where
  reconstruct : Reconstruct.Program
  one : FoundArm
  pair : FoundArm
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨Reconstruct.canonical, ⟨45,8,44,45,43,44,23,.someAt 51 43,51⟩,
    ⟨56,11,55,56,54,55,26,.someAt 62 54,62⟩⟩

def candidate (mir : String) : Option Program := do
  let image := (rows mir).toArray
  return ⟨← Reconstruct.decodeCandidate mir, ← readSingle image, ← readPair image⟩

def decode (mir : String) : Option Program := do
  let p ← candidate mir
  guard (decide (p = canonical))
  return p

theorem decode_iff {mir : String} {p : Program} :
    decode mir = some p ↔ candidate mir = some p ∧ p = canonical := by
  unfold decode
  cases h : candidate mir with
  | none => simp
  | some actual =>
    by_cases eq : actual = canonical
    · simp [guard,eq,eq_comm]
    · simp [guard,eq]
      intro equal same
      exact eq (equal.trans same)

/-- The accumulator is the reverse of the Rust vector at the start of
each iteration. Cons represents a push into that vector. On the normal
root edge the decoded reverse makes the accumulator the iterator order. -/
def gather (p : Reconstruct.Program) {q : Query} (store : Store q) :
    Nat → Nat → List Scalar → Option (List Scalar)
  | 0, _, _ => none
  | fuel + 1, index, front => do
    let node ← nodeAt store index
    match node.incoming with
    | some (parent,letter) =>
      if p.someParent = 3 then gather p store fuel parent (letter :: front) else none
    | none =>
      if p.root = 5 then some (if p.reverse then front else front.reverse) else none

theorem gather_exact (p : Reconstruct.Program) {q : Query} (store : Store q)
    (fuel index : Nat) (front : List Scalar) :
    gather p store fuel index front = Reconstruct.walkWith p false store fuel index front.reverse := by
  induction fuel generalizing index front with
  | zero => rfl
  | succ fuel ih =>
    rw [gather, Reconstruct.walkWith]
    cases nodeAt store index with
    | none => rfl
    | some node =>
      cases incoming : node.incoming with
      | none => simp [incoming]
      | some edge =>
        obtain ⟨parent, letter⟩ := edge
        simp [incoming, ih, List.reverse_cons]

/-- A Found return pops the accepted node and leaves consecutive pending
indices after that node. Subtract the suffix length and the popped slot
from the arena length to recover the index passed to reconstruct. -/
def foundHead {q : Query} (store : Store q) : Nat :=
  store.nodes.length - store.queue.length - 1

theorem suffix_head {q : Query} {profile : Profile q} {cap head : Nat}
    {before active : RustSearchInit.State q}
    (h : RustSearchDriver.HeadVisit profile cap head before active) :
    foundHead active.store = head := by
  obtain ⟨inside,shape⟩ := h.image
  unfold foundHead
  rw [shape, List.length_range']
  omega

theorem found_at {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : RustSearchInit.State q} {report : Report q}
    (trace : DriverTrace profile cap deadline clock before next report)
    {word : List Scalar} (found : report.reason = .found word) :
    let store := report.after.store
    let head := foundHead store
    head < store.nodes.length ∧ head < cap ∧ RustSearchWitness.Chain store head word ∧
      gather Reconstruct.canonical store store.nodes.length head [] = some word := by
  induction trace with
  | @found before active next candidate node visit fetched reconstructed bad =>
    cases RustSearchDriver.Stop.found.inj found
    have inside : next < active.store.nodes.length := (List.getElem?_eq_some_iff.mp fetched).1
    obtain ⟨rebuilt,walk,chain,_⟩ :=
      Reconstruct.reconstruct_admitted active.store visit.ready.parents next inside
    have same := walk
    rw [← Reconstruct.guards_redundant Reconstruct.canonical active.store visit.ready.parents] at same
    change Reconstruct.reconstruct Reconstruct.canonical active.store next = some rebuilt at same
    rw [Reconstruct.reconstruct_exact, Search.source_reconstruct_exact, reconstructed] at same
    cases same
    dsimp only
    rw [suffix_head visit, gather_exact]
    exact ⟨inside, inside.trans_le visit.ready.store.nodesFit, chain, walk⟩
  | advance _ _ _ _ _ _ ih => exact ih found
  | exhausted | headTimeout | expansionTimeout | stateLimit => contradiction

/-- Follow the decoded borrow and slice operands, call reconstruction at
the derived head, collect the iterator as a byte-bounded String, then read
the option stored in the returned BackendResult. -/
def FoundArm.run (arm : FoundArm) (p : Reconstruct.Program) (owner headReg limit : Nat)
    {q : Query} (store : Store q) (head : Nat) : Option (Option String) := do
  guard (arm.borrowFrom == owner && arm.derefFrom == arm.borrow &&
    arm.sliceArg == arm.slice && arm.headArg == headReg)
  let letters ← gather p store store.nodes.length head []
  let text ← WitnessReplay.materialize limit letters
  match arm.wrap with
  | .someAt target source =>
    guard (source == arm.text && target == arm.witnessArg)
    return some text
  | .noneAt target =>
    guard (target == arm.witnessArg)
    return none

def extract (p : Program) {q : Query} (store : Store q) (limit : Nat) : Option (Option String) :=
  match q with
  | .single _ => p.one.run p.reconstruct 8 23 limit store (foundHead store)
  | .product .. => p.pair.run p.reconstruct 11 26 limit store (foundHead store)

theorem extract_exact {mir : String} {p : Program} (ok : decode mir = some p)
    {q : Query} {store : Store q} {word : List Scalar} {limit : Nat}
    (built : gather Reconstruct.canonical store store.nodes.length (foundHead store) [] = some word) :
    extract p store limit = (WitnessReplay.materialize limit word).map some := by
  rw [(decode_iff.mp ok).2]
  cases q <;> simp [extract, FoundArm.run, canonical, guard, built, Option.map_eq_bind]

/-- A Found tag selects the reconstruction branch. The word carried by
the abstract stop record is not an input to its execution. -/
def draft (p : Program) {q : Query} (limit : Nat) (worker : Report q) : Option BackendReport :=
  match worker.reason with
  | .found _ => do
    let word ← extract p worker.after.store limit
    return ⟨.decided,some (RustNfaBackend.foundVerdict q),word,none,
      worker.after.store.nodes.length,worker.after.generated⟩
  | _ => WitnessReplay.draft limit worker

theorem draft_ignores_found_payload (p : Program) {q : Query} (limit : Nat)
    (worker : Report q) (first second : List Scalar) :
    draft p limit {worker with reason := .found first} =
      draft p limit {worker with reason := .found second} := rfl

theorem draft_exact {mir : String} {p : Program} (ok : decode mir = some p)
    {q : Query} {profile : Profile q} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : RustSearchInit.State q} {worker : Report q}
    (trace : DriverTrace profile cap deadline clock before next worker) (limit : Nat) :
    draft p limit worker = WitnessReplay.draft limit worker := by
  unfold draft
  cases h : worker.reason with
  | found word =>
    have path := (found_at trace h).2.2.2
    rw [extract_exact ok path]
    simp only [WitnessReplay.draft, h, Bind.bind]
    cases WitnessReplay.materialize limit word <;> rfl
  | exhausted | timeoutHead | timeoutExpansion | stateLimit => rfl

/-- Read the decoded witness option before sending the draft to the
existing validator on the same ordered graph or graph pair. -/
def finish {mir : String} {σ : Type} [BEq σ] (p : Program) (keys : KeyRoute.Program)
    (route : Pipeline.Program mir) (digest : KeyRoute.Feed → σ) (b : Prepared)
    (cap deadline : Nat) (clock : ObservationSupply) : Option (Except String BackendReport) := do
  let worker ← KeyRoute.workers keys route digest b.query b.profile cap deadline clock
  let report ← draft p (WitnessReplay.allowance cap) worker
  WitnessReplay.validatePrepared route.validator b report

theorem finish_exact {mir : String} {σ : Type} [BEq σ] [LawfulBEq σ]
    {p : Program} {keys : KeyRoute.Program} (ok : decode mir = some p)
    (keyed : KeyRoute.decode mir = some keys) (route : Pipeline.Program mir)
    (digest : KeyRoute.Feed → σ) (b : Prepared) (cap deadline : Nat)
    (clock : ObservationSupply) (positive : 0 < cap)
    (safe : Resource.prepareCheck cap b = true) :
    finish p keys route digest b cap deadline clock = (do
      let worker ← Pipeline.workers route b.query b.profile cap deadline clock
      WitnessReplay.validateRun route.validator b cap worker) := by
  unfold finish
  rw [KeyRoute.workers_agree keyed]
  cases ran : Pipeline.workers route b.query b.profile cap deadline clock with
  | none => rfl
  | some worker =>
    rw [Pipeline.workers_agree route b cap deadline clock safe] at ran
    obtain ⟨output,_,executed,_,_,_,_,trace⟩ :=
      Worker.terminates (worker_refines route.base.worker b.query) b.profile cap deadline
        (cap * RustSearchResources.fanout b.query) clock positive (Nat.le_refl _)
    cases executed.symm.trans ran
    simp only [Bind.bind, Option.bind_some, WitnessReplay.validateRun, draft_exact ok trace]

/-- A qualified direct and CLI execution supplies the same concrete
worker state. Replacing its draft witness with the decoded reconstruction
from that state's FIFO suffix preserves the report on the original graphs. -/
theorem qualified_report {p : Program} {keys : KeyRoute.Program} {ctx : Canonical.Context}
    {pg : CommandTrace.Program ctx.pin} {calls : CallRoute.Program}
    {x : RelationModel.Request} {q : RegexScalarCodec.QueryInput} {b : Prepared}
    {out : BackendReport} {meaning : Prop} {σ : Type} [BEq σ] [LawfulBEq σ]
    (ok : decode ctx.pin.mir = some p) (keyed : KeyRoute.decode ctx.pin.mir = some keys)
    (qualified : CallRoute.Qualified ctx pg calls x q b out meaning)
    (digest : KeyRoute.Feed → σ) :
    finish p keys pg.pipeline digest b ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.clock =
      some (.ok out) := by
  obtain ⟨worker,_,ran,trace,_,_,validated⟩ := qualified.owned
  unfold finish
  rw [KeyRoute.workers_agree keyed, ran]
  simp only [Bind.bind, Option.bind_some, draft_exact ok trace, WitnessReplay.draft_exact trace]
  exact validated

end RegexRel.SourceRelation.Checked.ReconstructionRoute
