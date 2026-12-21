module

public import RegexRel.SourceMatch.Resource.FrontendLifetime
public import RegexRel.SourceRelation.Checked.OutputStorage
public import RegexRel.SourceMatch.Trust.CompileRoute

/-! Reconstruct the live compiler allocation requests directly from the
successful write trace. A relocation adds the old backing block of one
vector. Its initialized elements' allocations are owned once. A label is
charged before the insertion, then with the row that owns it.

The estimator replays logical construction in Lean before accepting a
budget. The state and edge guard applies before this replay. The guard
prices Rust requests and excludes the checker's own resource use.
Allocation availability, actual growth, metadata, alignment and service
costs remain contracts. The separate parser allowance covers parser
allocation overhead, diagnostic and character-set service work. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ConstructionBudget

open SourceMatch.Trust
open FrontendLifetime
open SourceRelation.Checked.OutputStorage (Fees charged round_bounds)
open RustNfaArena (Arena State Resources Transition Nfa readState)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelC2Compile.Trace (History)
open MatchRelC1ReverseSeed (stateBytes intervalBytes usizeBytes transitionBytes)
open Build (Write)

structure Block where
  stride : Nat
  slots : Nat
  deriving Repr, DecidableEq

def Block.payload (b : Block) : Nat := b.stride * b.slots

/-- Empty backing arrays have no allocation to round or charge. -/
def block (stride slots : Nat) : List Block :=
  if slots = 0 then [] else [⟨stride,slots⟩]

def payload (xs : List Block) : Nat := (xs.map Block.payload).sum

def charge (fees : Fees) (xs : List Block) : Nat :=
  (xs.map fun b => charged fees b.payload).sum

@[simp] theorem payload_nil : payload [] = 0 := rfl

@[simp] theorem payload_append (xs ys : List Block) :
    payload (xs ++ ys) = payload xs + payload ys := by simp [payload]

@[simp] theorem payload_block (stride slots : Nat) :
    payload (block stride slots) = stride * slots := by
  by_cases empty : slots = 0 <;> simp [payload,block,empty,Block.payload]

def labels (xs : List Transition) : List Block :=
  xs.flatMap fun e => block intervalBytes e.label.val.length

def row (s : State) : List Block :=
  block usizeBytes (ArenaPlan.capacity s.epsilon.length) ++
  block transitionBytes (ArenaPlan.capacity s.transitions.length) ++ labels s.transitions

def resident (a : Arena) : List Block :=
  block stateBytes (ArenaPlan.capacity a.length) ++ a.flatMap row

theorem payload_labels (xs : List Transition) :
    payload (labels xs) = Build.labelBytes xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change payload (block intervalBytes x.label.val.length ++ labels xs) =
      intervalBytes * x.label.val.length + Build.labelBytes xs
    rw [payload_append,payload_block,ih]

theorem payload_row (s : State) : payload (row s) = FrontendLifetime.Compiler.row s := by
  simp [row,FrontendLifetime.Compiler.row,payload_labels,Nat.add_assoc]

theorem payload_resident (a : Arena) :
    payload (resident a) = FrontendLifetime.Compiler.resident a := by
  have rows : payload (a.flatMap row) = (a.map FrontendLifetime.Compiler.row).sum := by
    induction a with
    | nil => rfl
    | cons s a ih => simp [List.flatMap_cons,payload_row,ih]
  simp [resident,FrontendLifetime.Compiler.resident,rows]

def relocation (stride before : Nat) : List Block :=
  if ArenaPlan.capacity before = ArenaPlan.capacity (before+1) then []
  else block stride (ArenaPlan.capacity before)

theorem payload_relocation (stride before : Nat) :
    payload (relocation stride before) = FrontendLifetime.Compiler.relocating stride before := by
  by_cases grew : ArenaPlan.capacity before = ArenaPlan.capacity (before+1) <;>
    simp [relocation,FrontendLifetime.Compiler.relocating,grew]

def old (a : Arena) : Write → List Block
  | .state _ => relocation stateBytes a.length
  | .epsilon source _ =>
    match readState a source with
    | none => []
    | some r => relocation usizeBytes r.epsilon.length
  | .transition source _ value =>
    if value.val.isEmpty then []
    else match readState a source with
      | none => []
      | some r => relocation transitionBytes r.transitions.length

theorem payload_old (a : Arena) (op : Write) :
    payload (old a op) = FrontendLifetime.Compiler.old a op := by
  cases op with
  | state => exact payload_relocation _ _
  | epsilon source target =>
    cases found : readState a source <;>
      simp [old,FrontendLifetime.Compiler.old,found,payload_relocation]
  | transition source target value =>
    by_cases empty : value.val.isEmpty = true <;> cases found : readState a source <;>
      simp [old,FrontendLifetime.Compiler.old,empty,found,payload_relocation]

def clone : Write → List Block
  | .transition _ _ value => block intervalBytes value.val.length
  | _ => []

theorem payload_clone (op : Write) :
    payload (clone op) = FrontendLifetime.Compiler.cloneBytes op := by
  cases op <;> simp [clone,FrontendLifetime.Compiler.cloneBytes]

def event (before after : Arena) (op : Write) : List (List Block) :=
  [resident before ++ clone op,resident after ++ old before op]

def cuts {rs : Resources} {a : Arena} (h : History rs a) : List (List Block) :=
  match h with
  | .start => [[]]
  | @History.state _ before after prior id _ => event before after (.state id) ++ cuts prior
  | @History.epsilon _ before after prior source target _ =>
    event before after (.epsilon source target) ++ cuts prior
  | @History.transition _ before after prior source target value _ =>
    event before after (.transition source target value) ++ cuts prior

theorem payload_event (before after : Arena) (op : Write) :
    (event before after op).map payload = FrontendLifetime.Compiler.event before after op := by
  simp [event,FrontendLifetime.Compiler.event,payload_resident,payload_old,payload_clone]

theorem payload_cuts {rs : Resources} {a : Arena} (h : History rs a) :
    (cuts h).map payload = FrontendLifetime.Compiler.cuts h := by
  induction h <;>
    simp_all [cuts,FrontendLifetime.Compiler.cuts,payload_event,payload]

private theorem item_le {n : Nat} {xs : List Nat} (seen : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at seen
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp seen with rfl | mem
    · exact Nat.le_add_right _ _
    · exact (ih mem).trans (Nat.le_add_left _ _)

private theorem item_le_peak {xs : List Nat} {n : Nat} (seen : n ∈ xs) :
    n ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at seen
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp seen with rfl | mem
    · exact Nat.le_max_left _ _
    · exact (ih mem).trans (Nat.le_max_right _ _)

theorem payload_le_charge (fees : Fees) (pos : 0 < fees.alignment) (xs : List Block) :
    payload xs ≤ charge fees xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans (round_bounds fees pos x.payload).1) ih

def peak (fees : Fees) {rs : Resources} {a : Arena} (h : History rs a) : Nat :=
  ((cuts h).map (charge fees)).foldr max 0

theorem cut_le {fees : Fees} {rs : Resources} {a : Arena} {h : History rs a}
    {xs : List Block} (seen : xs ∈ cuts h) : charge fees xs ≤ peak fees h :=
  item_le_peak (List.mem_map_of_mem seen)

/-- An admitted cut permits the slot-stride multiplication and both
addition operations used by this tariff on 64-bit words. The rounded
allocation has a signed layout bound. -/
theorem block_words {fees : Fees} {xs : List Block} {b : Block}
    (pos : 0 < fees.alignment) (align : fees.alignment ≤ 2^63)
    (cut : charge fees xs < 2^63) (seen : b ∈ xs) :
    charged fees b.payload < 2^63 ∧
    (BitVec.ofNat 64 b.stride * BitVec.ofNat 64 b.slots).toNat = b.payload ∧
    (BitVec.ofNat 64 b.payload + BitVec.ofNat 64 fees.metadata +
      BitVec.ofNat 64 (fees.alignment-1)).toNat = b.payload + fees.metadata + (fees.alignment-1) := by
  have item : charged fees b.payload ≤ charge fees xs :=
    item_le (List.mem_map_of_mem seen)
  have legal := item.trans_lt cut
  have raw := (round_bounds fees pos b.payload).1
  have padded : b.payload + fees.metadata + (fees.alignment-1) < 2^64 := by omega
  have width : b.stride * b.slots < 2^64 := by
    unfold Block.payload at *
    omega
  refine ⟨legal,MatchRelC1NfaResource.word_product width,?_⟩
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt padded]

structure Plan where
  parser : Nat
  retained : Nat
  building : Nat
  extra : Nat
  deriving Repr

def Plan.total (p : Plan) : Nat :=
  p.extra + max p.parser (p.retained + p.building)

def Plan.check (fees : Fees) (room : Nat) (p : Plan) : Bool :=
  decide (0 < fees.alignment ∧ fees.alignment ≤ 2^63 ∧ 8 ∣ fees.alignment ∧
    p.total ≤ room ∧ p.total < 2^63)

theorem check_iff (fees : Fees) (room : Nat) (p : Plan) :
    p.check fees room = true ↔ 0 < fees.alignment ∧ fees.alignment ≤ 2^63 ∧
      8 ∣ fees.alignment ∧ p.total ≤ room ∧ p.total < 2^63 := by
  simp [Plan.check]

/-- Parse failure takes the parser-only path. Successful parsing first
checks the admissible state and edge reserve, and then runs the trace. -/
def estimate (fees : Fees) (cfg : NativeConfig) (rs : Resources) (s : String)
    (extra : Nat) : Option Plan :=
  let parser := Grammar.measure cfg.policy s
  match parser.output with
  | .error _ => some ⟨parser.peak,0,0,extra⟩
  | .ok (t,kept) =>
    if ArenaPlan.space rs t then
      (ArenaPlan.collect rs t).map fun f => ⟨parser.peak,kept,peak fees f.storage.history,extra⟩
    else none

private theorem run_trace {rs : Resources} {t : Parsed} {f : MatchRelC2Compile.Trace.Fragment rs}
    (traced : ArenaPlan.collect rs t = some f) : Build.run rs t = some f.graph := by
  unfold Build.run Build.fromExpr
  unfold ArenaPlan.collect at traced
  rw [traced]
  exact Build.materialize_eq f

theorem accepted {fees : Fees} {cfg : NativeConfig} {rs : Resources} {s : String}
    {extra room : Nat} {p : Plan} {t : Parsed}
    (parsed : Parse.run cfg s = .ok t)
    (plan : estimate fees cfg rs s extra = some p) (guard : p.check fees room = true) :
    ArenaPlan.space rs t = true ∧ s.utf8ByteSize < 2^64 ∧
    (∀ n ∈ (Grammar.measure cfg.policy s).cuts, extra + n ≤ room) ∧
    ∃ f : MatchRelC2Compile.Trace.Fragment rs, ArenaPlan.collect rs t = some f ∧
      Build.run rs t = some f.graph ∧
      ∀ xs ∈ cuts f.storage.history,
        extra + (Grammar.measure cfg.policy s).retained + charge fees xs ≤ room ∧
        charge fees xs < 2^63 := by
  have output := Grammar.run_retained parsed
  simp only [estimate,output] at plan
  split at plan
  next fits =>
    obtain ⟨f,traced,rfl⟩ := Option.map_eq_some_iff.mp plan
    obtain ⟨_,_,_,roomOk,width⟩ := (check_iff ..).mp guard
    have parseRoom : Grammar.heap cfg.policy s extra ≤
        (Plan.mk (Grammar.measure cfg.policy s).peak (Grammar.measure cfg.policy s).retained
          (peak fees f.storage.history) extra).total := by
      unfold Grammar.heap Plan.total
      rw [Nat.add_comm _ extra]
      exact Nat.add_le_add_left (Nat.le_max_left _ _) _
    have parseGuard : Grammar.check cfg.policy s extra room = true := by
      unfold Grammar.check
      exact decide_eq_true ⟨parseRoom.trans roomOk,parseRoom.trans_lt width⟩
    refine ⟨fits,Grammar.parser_width parseGuard,?_,f,traced,run_trace traced,?_⟩
    · intro n seen
      exact Nat.add_comm n extra ▸ (Grammar.parser_cut parseGuard seen).1
    · intro xs seen
      have h := cut_le (fees := fees) seen
      have incl : extra + (Grammar.measure cfg.policy s).retained + charge fees xs ≤
          (Plan.mk (Grammar.measure cfg.policy s).peak (Grammar.measure cfg.policy s).retained
            (peak fees f.storage.history) extra).total := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left ((Nat.add_le_add_left h _).trans (Nat.le_max_right _ _)) _
      exact ⟨incl.trans roomOk,(h.trans (Nat.le_add_left _ _)).trans_lt
        ((Nat.le_max_right _ _).trans_lt ((Nat.le_add_left _ _).trans_lt width))⟩
  · contradiction

theorem accepted_words {fees : Fees} {cfg : NativeConfig} {rs : Resources} {s : String}
    {extra room : Nat} {p : Plan} {t : Parsed}
    (parsed : Parse.run cfg s = .ok t)
    (plan : estimate fees cfg rs s extra = some p) (guard : p.check fees room = true) :
    ∃ f : MatchRelC2Compile.Trace.Fragment rs, Build.run rs t = some f.graph ∧
      ∀ xs ∈ cuts f.storage.history, ∀ b ∈ xs,
        charged fees b.payload < 2^63 ∧
        (BitVec.ofNat 64 b.stride * BitVec.ofNat 64 b.slots).toNat = b.payload ∧
        (BitVec.ofNat 64 b.payload + BitVec.ofNat 64 fees.metadata +
          BitVec.ofNat 64 (fees.alignment-1)).toNat =
          b.payload + fees.metadata + (fees.alignment-1) := by
  obtain ⟨_,_,_,f,_,built,covers⟩ := accepted parsed plan guard
  obtain ⟨pos,align,_,_,_⟩ := (check_iff ..).mp guard
  exact ⟨f,built,fun xs seen b hb => block_words pos align (covers xs seen).2 hb⟩

theorem decoded {fees : Fees} {cfg : NativeConfig} {rs : Resources} {s mir : String}
    {extra room : Nat} {p : Plan} {t : Parsed} {program : SourceMatch.Trust.Compiler.Program}
    (pin : SourceMatch.Trust.Compiler.decode mir = some program)
    (parsed : Parse.run cfg s = .ok t)
    (plan : estimate fees cfg rs s extra = some p) (guard : p.check fees room = true) :
    ∃ f : MatchRelC2Compile.Trace.Fragment rs,
      SourceMatch.Trust.Compiler.fromExpr program rs t.expr = some f.graph ∧
      ∀ xs ∈ cuts f.storage.history,
        extra + (Grammar.measure cfg.policy s).retained + charge fees xs ≤ room := by
  obtain ⟨_,_,_,f,traced,_,covers⟩ := accepted parsed plan guard
  refine ⟨f,?_,fun xs seen => (covers xs seen).1⟩
  rw [← ArenaPlan.compiler_replay pin .left rs t,traced]
  exact ArenaPlan.materialize_exact .left f

theorem executed {fees : Fees} {cfg : NativeConfig} {rs : Resources} {s mir : String}
    {extra room : Nat} {p : Plan} {t : Parsed}
    {program : SourceMatch.Trust.Compiler.Program} {transfer : CompileRoute.Program}
    (pin : SourceMatch.Trust.Compiler.decode mir = some program)
    (labelPin : CompileRoute.decode mir = some transfer)
    (parsed : Parse.run cfg s = .ok t)
    (plan : estimate fees cfg rs s extra = some p) (guard : p.check fees room = true) :
    ∃ f : MatchRelC2Compile.Trace.Fragment rs,
      CompileRoute.fromExpr transfer program rs t.expr = some f.graph ∧
      ∀ xs ∈ cuts f.storage.history,
        extra + (Grammar.measure cfg.policy s).retained + charge fees xs ≤ room := by
  rw [CompileRoute.from_expr_exact labelPin pin]
  exact decoded pin parsed plan guard

/-- Keep the final left allocator charge throughout the right replay.
Both arenas are separately allocated, even for equal operands. -/
def estimatePair (fees : Fees) (cfg : NativeConfig) (rl rr : Resources)
    (left right : String) (extra : Nat) : Option Plan :=
  let parser := Grammar.pair cfg.policy left right
  match parser.output with
  | .error _ => some ⟨parser.peak,0,0,extra⟩
  | .ok ((a,b),kept) =>
    if ArenaPlan.space rl a && ArenaPlan.space rr b then do
      let l ← ArenaPlan.collect rl a
      let r ← ArenaPlan.collect rr b
      let constructing := max (peak fees l.storage.history)
        (charge fees (resident l.graph.states) + peak fees r.storage.history)
      return ⟨parser.peak,kept,constructing,extra⟩
    else none

theorem accepted_pair {fees : Fees} {cfg : NativeConfig} {rl rr : Resources}
    {left right : String} {a b : Parsed} {extra room : Nat} {p : Plan}
    (parsed : SourceRelation.parsePair cfg left right = .ok (a,b))
    (plan : estimatePair fees cfg rl rr left right extra = some p)
    (guard : p.check fees room = true) :
    ArenaPlan.space rl a = true ∧ ArenaPlan.space rr b = true ∧
    (∀ n ∈ (Grammar.pair cfg.policy left right).cuts, extra + n ≤ room) ∧
    ∃ l : MatchRelC2Compile.Trace.Fragment rl, ∃ r : MatchRelC2Compile.Trace.Fragment rr,
      Build.run rl a = some l.graph ∧ Build.run rr b = some r.graph ∧
      (∀ xs ∈ cuts l.storage.history,
        extra + (Grammar.pair cfg.policy left right).retained + charge fees xs ≤ room) ∧
      ∀ xs ∈ cuts r.storage.history,
        extra + (Grammar.pair cfg.policy left right).retained +
          (charge fees (resident l.graph.states) + charge fees xs) ≤ room := by
  have output := Grammar.pair_retained parsed
  have kept : (Grammar.pair cfg.policy left right).retained =
      (Grammar.measure cfg.policy left).retained + (Grammar.measure cfg.policy right).retained := by
    simp [Grammar.Meter.retained,output]
  simp only [estimatePair,output] at plan
  split at plan
  next fits =>
    obtain ⟨l,leftTrace,next⟩ := Option.bind_eq_some_iff.mp plan
    obtain ⟨r,rightTrace,eq⟩ := Option.bind_eq_some_iff.mp next
    have planEq := Option.some.inj eq
    subst p
    simp only [Bool.and_eq_true] at fits
    obtain ⟨leftFit,rightFit⟩ := fits
    have roomOk := ((check_iff ..).mp guard).2.2.2.1
    let parser := Grammar.pair cfg.policy left right
    let leftPeak := peak fees l.storage.history
    let rightPeak := charge fees (resident l.graph.states) + peak fees r.storage.history
    change extra + max parser.peak
      (((Grammar.measure cfg.policy left).retained + (Grammar.measure cfg.policy right).retained) +
        max leftPeak rightPeak) ≤ room at roomOk
    rw [← kept] at roomOk
    refine ⟨leftFit,rightFit,?_,l,r,run_trace leftTrace,run_trace rightTrace,?_,?_⟩
    · intro n seen
      exact (Nat.add_le_add_left ((Grammar.Meter.cut_le _ seen).trans (Nat.le_max_left _ _)) _).trans roomOk
    · intro xs seen
      have cut : charge fees xs ≤ max leftPeak rightPeak :=
        (cut_le seen).trans (Nat.le_max_left _ _)
      rw [Nat.add_assoc]
      exact (Nat.add_le_add_left ((Nat.add_le_add_left cut _).trans (Nat.le_max_right _ _)) _).trans roomOk
    · intro xs seen
      have cut : charge fees (resident l.graph.states) + charge fees xs ≤ max leftPeak rightPeak :=
        (Nat.add_le_add_left (cut_le seen) _).trans (Nat.le_max_right _ _)
      rw [Nat.add_assoc]
      exact (Nat.add_le_add_left ((Nat.add_le_add_left cut _).trans (Nat.le_max_right _ _)) _).trans roomOk
  · contradiction

theorem trace_of_run {rs : Resources} {t : Parsed} {g : Nfa}
    (built : Build.run rs t = some g) :
    ∃ f : MatchRelC2Compile.Trace.Fragment rs, ArenaPlan.collect rs t = some f ∧ f.graph = g := by
  change (ArenaPlan.collect rs t).bind Build.materialize = some g at built
  obtain ⟨f,traced,output⟩ := Option.bind_eq_some_iff.mp built
  rw [Build.materialize_eq] at output
  exact ⟨f,traced,Option.some.inj output⟩

theorem estimate_pair_success {cfg : NativeConfig} {rl rr : Resources}
    {left right : String} {a b : Parsed} {g h : Nfa} (fees : Fees) (extra : Nat)
    (parsed : SourceRelation.parsePair cfg left right = .ok (a,b))
    (leftRoom : ArenaPlan.space rl a = true) (rightRoom : ArenaPlan.space rr b = true)
    (leftBuilt : Build.run rl a = some g) (rightBuilt : Build.run rr b = some h) :
    ∃ l : MatchRelC2Compile.Trace.Fragment rl, ∃ r : MatchRelC2Compile.Trace.Fragment rr,
      l.graph = g ∧ r.graph = h ∧
      estimatePair fees cfg rl rr left right extra = some
        ⟨(Grammar.pair cfg.policy left right).peak,(Grammar.pair cfg.policy left right).retained,
          max (peak fees l.storage.history)
            (charge fees (resident l.graph.states) + peak fees r.storage.history),extra⟩ := by
  obtain ⟨l,lTrace,lEq⟩ := trace_of_run leftBuilt
  obtain ⟨r,rTrace,rEq⟩ := trace_of_run rightBuilt
  refine ⟨l,r,lEq,rEq,?_⟩
  have grammar := Grammar.pair_retained parsed
  simp [estimatePair,grammar,Grammar.Meter.retained,leftRoom,rightRoom,lTrace,rTrace]

theorem estimate_pair_failure {cfg : NativeConfig} {left right : String} {fault : ParserSites.Fault}
    (fees : Fees) (rl rr : Resources) (extra : Nat)
    (failed : (Grammar.pair cfg.policy left right).result = .error fault) :
    estimatePair fees cfg rl rr left right extra =
      some ⟨(Grammar.pair cfg.policy left right).peak,0,0,extra⟩ := by
  unfold Grammar.Meter.result at failed
  cases outcome : (Grammar.pair cfg.policy left right).output with
  | ok answer => simp [outcome,Except.map] at failed
  | error _ => simp [estimatePair,outcome]

end RegexRel.SourceMatch.Resource.ConstructionBudget
