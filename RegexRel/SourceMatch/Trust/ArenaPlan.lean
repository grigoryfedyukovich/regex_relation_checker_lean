module

public import RegexRel.SourceMatch.Trust.Preparation

/-! Ordered construction of two live forward arenas.

The preflight uses parsed trees, before the graphs or their write histories
are available. During the second build only the final left arena remains
live. The payload bound includes an old and new arena while relocating and
one temporary owned label. It excludes parser and AST storage, allocator
metadata, stack and search. Growth, availability and exact label cloning
have the same contracts as Build.peakBytes.

An executable replay uses the histories of the builder trace. A separate
owner and a growth generation identify the backing store for each indexed
access. The generation model treats every growth as a move, even when the
allocator could extend in place. Logical state IDs survive such a move. It
does not treat a saved raw pointer as a stable ID. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ArenaPlan

open RustNfaArena (Resources Nfa Arena ArenaWF edgeCount readState labelAdmitted)
open RustNfaBuilderPrimitives (allocate appendTransition)
open RustParserRecursive (Parsed)
open RustAstAdapter (CheckedSet)
open RustNfaCompile (stateCost edgeCost)
open MatchRelC2Compile.Trace (History)
open MatchRelC1ReverseSeed (intervalBytes stateBytes transitionBytes)
open MatchRelC1NfaResource (requestCeiling FitsLayout PlanLayouts)
open MatchRelG3RawNfa (NativeConfig)
open RustSearchMachine (ProductQuery eNfa)
open RustNfaBackend (Compiled)
open Build (Write writes)

def capacity : Nat → Nat
  | 0 => 0
  | n+1 =>
    let old := capacity n
    if n < old then old else max 4 (2 * n)

theorem capacity_bounds (n : Nat) :
    n ≤ capacity n ∧ capacity n ≤ requestCeiling 4 n := by
  induction n with
  | zero => simp [capacity, requestCeiling]
  | succ n ih =>
    rw [capacity]
    dsimp
    unfold requestCeiling at *
    split <;> omega

theorem capacity_mono {a b : Nat} (h : a ≤ b) : capacity a ≤ capacity b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    apply ih.trans
    rw [capacity]
    dsimp
    split <;> omega

theorem grow_invalidates {n : Nat} (full : capacity n = n) :
    capacity n < capacity (n+1) := by
  have more := (capacity_bounds (n+1)).1
  omega

theorem growth_layout {states edges : Nat} (layout : PlanLayouts states edges)
    {n : Nat} (step : n + 1 ≤ states) :
    FitsLayout stateBytes (capacity (n+1)) ∧
    MatchRelC1NfaResource.FitsWord (2 * capacity n) ∧
    (BitVec.ofNat 64 n + 1).toNat = n + 1 := by
  have next := MatchRelC1NfaResource.layout_mono
    ((capacity_bounds (n+1)).2.trans (MatchRelC1NfaResource.request_ceiling_mono step))
    layout.stateGrowth
  have old := MatchRelC1NfaResource.layout_mono (capacity_mono (Nat.le_succ n)) next
  refine ⟨next,(MatchRelC1NfaResource.push_arithmetic (by decide) old (capacity_bounds n).1).1,?_⟩
  exact MatchRelC1NfaResource.word_increment (capacity_bounds (n+1)).1
    (MatchRelC1NfaResource.layout_capacity_word (by decide) next)

/-- The write list is newest first. State allocation returns the old
length. The transition primitive drops an empty label. -/
def stateIDs : List Write → List Nat
  | [] => []
  | .state i :: ws => i :: stateIDs ws
  | _ :: ws => stateIDs ws

def links : List Write → Nat
  | [] => 0
  | .state _ :: ws => links ws
  | .epsilon .. :: ws => links ws + 1
  | .transition _ _ label :: ws =>
    if label.val.isEmpty then links ws else links ws + 1

private theorem transition_size {rs : Resources} {a b : Arena} {i j : Nat} {label : CheckedSet}
    (exec : appendTransition rs a i j label = some b) :
    b.length = a.length ∧ edgeCount b =
      if label.val.isEmpty then edgeCount a else edgeCount a + 1 := by
  unfold appendTransition at exec
  cases atRow : readState a i with
  | none => simp [atRow] at exec
  | some row =>
    simp only [atRow,Bind.bind,Option.bind_some] at exec
    split at exec
    · split at exec
      · rename_i empty
        cases exec
        simp [empty]
      · rename_i nonempty
        split at exec
        · cases exec
          have index : i < a.length := (List.getElem?_eq_some_iff.mp atRow).choose
          have found : a[i] = row := Option.some.inj ((List.getElem?_eq_getElem index).symm.trans atRow)
          rw [ite_eq_right nonempty, List.length_set]
          refine ⟨rfl,?_⟩
          rw [← found]
          exact MatchSource.set_count a i index (.labeled i j label)
        · contradiction
    · contradiction

theorem schedule {rs : Resources} {a : Arena} (h : History rs a) :
    stateIDs (writes h) = (List.range a.length).reverse ∧ links (writes h) = edgeCount a := by
  induction h with
  | start => exact ⟨rfl,rfl⟩
  | state prior id ran ih =>
    unfold allocate at ran
    split at ran
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran)
      simp [writes,stateIDs,links,ih.1,ih.2,List.range_succ,edgeCount,
        RustNfaBuilderPrimitives.blank]
    · contradiction
  | epsilon prior source target ran ih =>
    obtain ⟨_,_,_,_,len,cost⟩ := RustNfaBuilderPrimitives.epsilon_effect ran
    simp only [writes,stateIDs,links,ih.1,ih.2,len,cost,and_self]
  | transition prior source target label ran ih =>
    obtain ⟨len,cost⟩ := transition_size ran
    simp only [writes,stateIDs,links,ih.1,ih.2,len,cost,and_self]

inductive Owner where
  | left | right
  deriving DecidableEq, Repr

structure Access where
  owner : Owner
  generation : Nat
  op : Write

def stamp (owner : Owner) : List Write → List Access
  | [] => []
  | op :: tail => ⟨owner,capacity (stateIDs tail).length,op⟩ :: stamp owner tail

def applyAt (owner : Owner) (rows : Array Build.Row) (a : Access) : Option (Array Build.Row) :=
  if a.owner = owner ∧ a.generation = capacity rows.size then Build.applyWrite rows a.op
  else none

def replay (owner : Owner) : List Access → Option (Array Build.Row)
  | [] => some #[]
  | a :: events => (replay owner events).bind fun rows => applyAt owner rows a

theorem stale_rejected {owner : Owner} {old : Nat} {rows : Array Build.Row}
    (full : capacity old = old) (grown : old < rows.size) (op : Write) :
    applyAt owner rows ⟨owner,capacity old,op⟩ = none := by
  have lt := (grow_invalidates full).trans_le (capacity_mono grown)
  simp [applyAt,lt.ne]

theorem foreign_rejected {owner other : Owner} (different : other ≠ owner)
    (rows : Array Build.Row) (epoch : Nat) (op : Write) :
    applyAt owner rows ⟨other,epoch,op⟩ = none := by
  simp [applyAt,different]

theorem replay_stamped {rs : Resources} {a : Arena} (owner : Owner) (h : History rs a) :
    replay owner (stamp owner (writes h)) = some (Build.pack a) := by
  induction h with
  | start => rfl
  | state prior id ran ih =>
    simp [writes,stamp,replay,ih,applyAt,(schedule prior).1,Build.applyWrite,Build.state_eq ran,
      show ∀ b, (Build.pack b).size = b.length by simp [Build.pack]]
  | epsilon prior source target ran ih =>
    simpa [writes,stamp,replay,ih,applyAt,(schedule prior).1,Build.applyWrite,
      show ∀ b, (Build.pack b).size = b.length by simp [Build.pack]] using Build.epsilon_eq ran
  | transition prior source target label ran ih =>
    simpa [writes,stamp,replay,ih,applyAt,(schedule prior).1,Build.applyWrite,
      show ∀ b, (Build.pack b).size = b.length by simp [Build.pack]] using (Build.transition_eq ran).1

/-- Rebuild the arena from the write history using only indexed storage.
The graph endpoints come from the same successful fragment. -/
def materialize (owner : Owner) {rs : Resources} (f : MatchRelC2Compile.Trace.Fragment rs) : Option Nfa :=
  (replay owner (stamp owner (writes f.storage.history))).map fun rows =>
    ⟨rows.toList.map Build.unpackRow,f.start,f.accept⟩

theorem materialize_exact (owner : Owner) {rs : Resources} (f : MatchRelC2Compile.Trace.Fragment rs) :
    materialize owner f = some f.graph := by
  simp [materialize,replay_stamped,Build.unpack_pack,MatchRelC2Compile.Trace.Fragment.graph]

def collect (rs : Resources) (t : Parsed) : Option (MatchRelC2Compile.Trace.Fragment rs) :=
  Build.invoke Build.witness (RustNfaCompile.plan rs.wordMax t.expr).depth rs (.initial rs) t.expr

theorem compiler_replay {mir : String} {program : Compiler.Program}
    (decoded : Compiler.decode mir = some program) (owner : Owner) (rs : Resources) (t : Parsed) :
    (collect rs t).bind (materialize owner) = Compiler.fromExpr program rs t.expr := by
  rw [Compiler.from_expr_exact decoded,← Build.fromExpr_eq Build.witness]
  unfold collect Build.fromExpr
  cases Build.invoke Build.witness (RustNfaCompile.plan rs.wordMax t.expr).depth rs (.initial rs) t.expr with
  | none => rfl
  | some f => simp [materialize_exact,Build.materialize_eq]

/-- An executable guard on the parsed AST only. The optional tight reserve
lets the two operands use independent state and edge limits. -/
def reserve (t : Parsed) : Resources :=
  ⟨stateCost MatchRelG3CliEndpoint.wordMax t.expr,edgeCost MatchRelG3CliEndpoint.wordMax t.expr,
   MatchRelG3CliEndpoint.wordMax⟩

def space (r : Resources) (t : Parsed) : Bool :=
  let s := stateCost r.wordMax t.expr
  let e := edgeCost r.wordMax t.expr
  decide (r.wordMax = MatchRelG3CliEndpoint.wordMax ∧
    s ≤ r.stateSlots ∧ s ≤ r.wordMax ∧ e ≤ r.edgeSlots ∧
    stateBytes * requestCeiling 4 s < 2 ^ 63 ∧ transitionBytes * requestCeiling 4 e < 2 ^ 63)

theorem space_iff (r : Resources) (t : Parsed) :
    space r t = true ↔ r.wordMax = MatchRelG3CliEndpoint.wordMax ∧ Build.Space r t := by
  simp only [space,decide_eq_true_eq,Build.Space,MatchArena.Room]
  constructor
  · rintro ⟨m,a,b,c,d,e⟩
    exact ⟨m,⟨a,b,c⟩,d,e⟩
  · rintro ⟨m,⟨a,b,c⟩,d,e⟩
    exact ⟨m,a,b,c,d,e⟩

theorem reserve_minimal {r : Resources} {t : Parsed} (ok : space r t = true) :
    space (reserve t) t = true ∧ (reserve t).stateSlots ≤ r.stateSlots ∧
      (reserve t).edgeSlots ≤ r.edgeSlots := by
  obtain ⟨machine,⟨states,width,edges⟩,layout⟩ := (space_iff r t).mp ok
  rw [machine] at states width edges layout
  exact ⟨(space_iff ..).mpr ⟨rfl,⟨Nat.le_refl _,width,Nat.le_refl _⟩,layout⟩,states,edges⟩

/-- This peak is sufficient for the ordered schedule. It is not a lower
bound on what the allocator will request. -/
def required (r s : Resources) (a b : Parsed) : Nat :=
  max (Build.peakBytes r a) (Build.plannedBytes r a + Build.peakBytes s b)

theorem cheaper_than_two_peaks (r s : Resources) (a b : Parsed) :
    required r s a b < Build.peakBytes r a + Build.peakBytes s b := by
  unfold required Build.peakBytes intervalBytes
  omega

/-- Guarded subtraction keeps a machine implementation from adding the
two payload terms before checking the budget. All plan computations on this
side are mathematical naturals. -/
def check (r s : Resources) (a b : Parsed) (budget : Nat) : Bool :=
  space r a && space s b &&
    decide (budget < 2 ^ 64 ∧ Build.peakBytes r a ≤ budget ∧
      Build.peakBytes s b ≤ budget - Build.plannedBytes r a)

private theorem budget_iff (x y z n : Nat) (h : x ≤ y) :
    y ≤ n ∧ z ≤ n - x ↔ max y (x + z) ≤ n := by omega

theorem check_iff (r s : Resources) (a b : Parsed) (budget : Nat) :
    check r s a b budget = true ↔ space r a = true ∧ space s b = true ∧
      budget < 2 ^ 64 ∧ required r s a b ≤ budget := by
  have h : Build.plannedBytes r a ≤ Build.peakBytes r a := by
    unfold Build.peakBytes
    omega
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,required,budget_iff _ _ _ _ h,and_assoc]

theorem retained_addition {r s : Resources} {a b : Parsed} {budget : Nat}
    (ok : check r s a b budget = true) :
    (BitVec.ofNat 64 (Build.plannedBytes r a) + BitVec.ofNat 64 (Build.peakBytes s b)).toNat =
      Build.plannedBytes r a + Build.peakBytes s b := by
  obtain ⟨_,_,width,peak⟩ := (check_iff ..).mp ok
  have fit := ((le_max_right _ _).trans peak).trans_lt width
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

def preflight (mir : String) (cfg : NativeConfig) (left right : String)
    (r s : Resources) (budget : Nat) : Option (Parsed × Parsed) := do
  let .ok (a,b) ← Preparation.parsePair mir cfg left right | none
  if check r s a b budget then some (a,b) else none

theorem preflight_iff {mir : String} {parser : Parser.Program}
    (decoded : Parser.decode mir = some parser) (cfg : NativeConfig) (left right : String)
    (r s : Resources) (budget : Nat) (a b : Parsed)
    (lw : left.utf8ByteSize < 2 ^ 64) (rw : right.utf8ByteSize < 2 ^ 64) :
    preflight mir cfg left right r s budget = some (a,b) ↔
      SourceRelation.parsePair cfg left right = .ok (a,b) ∧ check r s a b budget = true := by
  rw [preflight,Preparation.parse_pair_exact decoded cfg left right lw rw]
  cases SourceRelation.parsePair cfg left right with
  | error failure => simp
  | ok trees =>
    obtain ⟨x,y⟩ := trees
    cases passed : check r s x y budget <;> simp [passed] <;> aesop

structure Plan (owner : Owner) (r : Resources) (t : Parsed) (g : Nfa) (f : MatchRelC2Compile.Trace.Fragment r) : Prop where
  traced : collect r t = some f
  compiled : f.graph = g
  stateOrder : stateIDs (writes f.storage.history) = (List.range (stateCost r.wordMax t.expr)).reverse
  totalEdges : links (writes f.storage.history) = edgeCost r.wordMax t.expr
  replayed : materialize owner f = some g
  retained : Build.payload g.states ≤ Build.plannedBytes r t
  prefixRoom : ∀ a ∈ f.storage.history.snapshots,
    Build.Growth a ∧ Build.payload a ≤ Build.plannedBytes r t
  pushLayouts : ∀ n : Nat, n < g.states.length → FitsLayout stateBytes (capacity (n+1))

theorem plan_of_evidence {r : Resources} {t : Parsed} {pattern : String} {g : Nfa}
    (owner : Owner) (room : Build.Space r t) (ev : Build.Evidence r pattern t g) :
    ∃ f : MatchRelC2Compile.Trace.Fragment r, Plan owner r t g f := by
  obtain ⟨f,traced,eq,within⟩ := ev.capacity
  have member : f.storage.arena ∈ f.storage.history.snapshots := by
    have here {a : Arena} (h : History r a) : a ∈ h.snapshots := by
      cases h <;> simp [History.snapshots]
    exact here _
  obtain ⟨states,edges⟩ := schedule f.storage.history
  have final : f.storage.arena = g.states := congrArg RustNfaArena.Nfa.states eq
  conv_rhs at states => rw [final,ev.states]
  conv_rhs at edges => rw [final,ev.edges]
  refine ⟨f,traced,eq,states,edges,(materialize_exact owner f).trans (congrArg some eq),?_,within,?_⟩
  · rw [← final]; exact (within _ member).2
  · intro n inside
    rw [ev.states] at inside
    exact (growth_layout room.2 inside).1

/-- Exact logical allocation threshold. This statement has no hypothesis
on the size of the final graph and does not assume a physical allocation. -/
theorem tree_success_iff {mir : String} {c : Compiler.Program}
    (decoded : Compiler.decode mir = some c)
    {cfg : NativeConfig} {pattern : String} {t : Parsed} {r : Resources}
    (machine : r.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parsed : Parse.run cfg pattern = .ok t) :
    (∃ g, Preparation.compileTree c r t = some g) ↔ MatchArena.Room r t.expr := by
  have equiv : RustNfaCompile.BuildEnvelope r [] t.expr ↔ MatchArena.Room r t.expr := by
    simp [RustNfaCompile.BuildEnvelope,MatchArena.Room,edgeCount]
  constructor
  · rintro ⟨g,ran⟩
    obtain ⟨graph,done,_⟩ := Option.bind_eq_some_iff.mp ran
    rw [Compiler.from_expr_exact decoded] at done
    exact equiv.mp (RustNfaCompile.build_requirements done).2.2.2
  · intro room
    have accepted : RustNfaCompile.SourceAdmissible r.wordMax t.expr := by
      rw [machine]
      exact (MatchRelG3RawNfa.native_parse_sound cfg pattern t ((Parse.run_ok ..).mp parsed)).1
    obtain ⟨g,built,wf,_⟩ := Compiler.from_expr_contract decoded r t.expr accepted (equiv.mpr room)
    have valid := (RustNfaArena.checkNfa_iff ..).mpr wf
    exact ⟨⟨g,⟨r,r.stateSlots,wf,wf.stateSlots⟩⟩,by simp [Preparation.compileTree,built,valid]⟩

theorem pair_success_iff {mir : String} {c : Compiler.Program} {parser : Parser.Program}
    (outer : Parser.decode mir = some parser) (decoded : Compiler.decode mir = some c)
    (cfg : NativeConfig) (kind : ProductQuery) (left right : String)
    (r s : Resources) (a b : Parsed)
    (lw : left.utf8ByteSize < 2 ^ 64) (rw : right.utf8ByteSize < 2 ^ 64)
    (lm : r.wordMax = MatchRelG3CliEndpoint.wordMax)
    (rm : s.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parsed : SourceRelation.parsePair cfg left right = .ok (a,b)) :
    (∃ g, Preparation.pair mir cfg kind left right r s = some (.ok g)) ↔
      MatchArena.Room r a.expr ∧ MatchArena.Room s b.expr := by
  obtain ⟨l,r'⟩ := (SourceRelation.parse_pair_ok ..).mp parsed
  rw [← tree_success_iff decoded lm l,← tree_success_iff decoded rm r']
  have prepared := (Preparation.parse_pair_exact outer cfg left right lw rw).trans (congrArg some parsed)
  cases x : Preparation.compileTree c r a <;> cases y : Preparation.compileTree c s b <;>
    simp [Preparation.pair,decoded,prepared,Preparation.buildPair,x,y]

/-- While a graph is under construction, include the prior graph, both
buffers at a relocation, and the current (possibly empty) label. -/
def During {r : Resources} (f : MatchRelC2Compile.Trace.Fragment r) (prior budget : Nat) : Prop :=
  ∀ old ∈ f.storage.history.snapshots, ∀ new ∈ f.storage.history.snapshots,
    ∀ label : CheckedSet, labelAdmitted label = true →
      prior + (Build.payload old + Build.payload new + intervalBytes * label.val.length) ≤ budget

theorem Plan.during {owner : Owner} {r : Resources} {t : Parsed} {g : Nfa}
    {f : MatchRelC2Compile.Trace.Fragment r} (p : Plan owner r t g f)
    {prior budget : Nat} (fits : prior + Build.peakBytes r t ≤ budget) : During f prior budget := by
  intro old was new now label valid
  exact (Nat.add_le_add_left (Build.relocation (p.prefixRoom old was).2
    (p.prefixRoom new now).2 valid) prior).trans fits

structure Simultaneous (r s : Resources) (a b : Parsed) (g h : Nfa) (budget : Nat) : Prop where
  left : ∃ f, Plan .left r a g f ∧ During f 0 budget
  right : ∃ f, Plan .right s b h f ∧ During f (Build.payload g.states) budget
  both : Build.payload g.states + Build.payload h.states ≤ budget
  machine : (BitVec.ofNat 64 (Build.payload g.states) +
    BitVec.ofNat 64 (Build.payload h.states)).toNat = Build.payload g.states + Build.payload h.states

theorem simultaneous {r s : Resources} {a b : Parsed} {budget : Nat} {g h : Nfa}
    {left right : String} (fits : check r s a b budget = true)
    (le : Build.Evidence r left a g) (re : Build.Evidence s right b h) :
    Simultaneous r s a b g h budget := by
  obtain ⟨lr,rr,width,peak⟩ := (check_iff ..).mp fits
  obtain ⟨f,first⟩ := plan_of_evidence .left ((space_iff ..).mp lr).2 le
  obtain ⟨q,second⟩ := plan_of_evidence .right ((space_iff ..).mp rr).2 re
  have phases := max_le_iff.mp peak
  have last := (Nat.add_le_add_right first.retained (Build.peakBytes s b)).trans phases.2
  have live : Build.payload g.states + Build.payload h.states ≤ budget :=
    (Nat.add_le_add_left (second.retained.trans
      (show Build.plannedBytes s b ≤ Build.peakBytes s b by unfold Build.peakBytes; omega))
      (Build.payload g.states)).trans last
  refine ⟨⟨f,first,first.during (by simpa only [Nat.zero_add] using phases.1)⟩,
    ⟨q,second,second.during last⟩,live,?_⟩
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (live.trans_lt width)]

/-- One checked preflight of both original texts supplies both layout and
machine facts. The result simultaneously records the two languages,
the exact ordered graphs and their storage and write schedules. -/
theorem pair_checked {mir : String} {c : Compiler.Program} {parser : Parser.Program}
    (outer : Parser.decode mir = some parser) (decoded : Compiler.decode mir = some c)
    (cfg : NativeConfig) (kind : ProductQuery) (left right : String)
    (r s : Resources) (budget : Nat) (a b : Parsed)
    (lw : left.utf8ByteSize < 2 ^ 64) (rw : right.utf8ByteSize < 2 ^ 64)
    (passed : preflight mir cfg left right r s budget = some (a,b)) :
    ∃ x y : Compiled,
      Preparation.pair mir cfg kind left right r s =
        some (.ok ⟨.product kind x.nfa y.nfa,(x.side,y.side)⟩) ∧
      (eNfa x.nfa x.side).accepts = RegexSourceLanguage.PatternLanguage cfg.policy left.toList ∧
      (eNfa y.nfa y.side).accepts = RegexSourceLanguage.PatternLanguage cfg.policy right.toList ∧
      Simultaneous r s a b x.nfa y.nfa budget := by
  obtain ⟨parsed,fit⟩ := (preflight_iff outer cfg left right r s budget a b lw rw).mp passed
  obtain ⟨l,r'⟩ := (SourceRelation.parse_pair_ok ..).mp parsed
  obtain ⟨lc,rc,_⟩ := (check_iff ..).mp fit
  obtain ⟨lm,ls⟩ := (space_iff ..).mp lc
  obtain ⟨rm,rs⟩ := (space_iff ..).mp rc
  obtain ⟨x,bx,lx,ex⟩ := SourceRelation.compile_source_graph cfg left a r lm l ls
  obtain ⟨y,by',ly,ey⟩ := SourceRelation.compile_source_graph cfg right b s rm r' rs
  refine ⟨x,y,?_,lx,ly,simultaneous fit ex ey⟩
  rw [Preparation.pair_exact outer decoded cfg kind left right r s lw rw,parsed]
  simp [SourceRelation.buildPair,bx,by']

end RegexRel.SourceMatch.Trust.ArenaPlan
