module

public import RegexRel.SourceMatch.Trust.ArenaPlan
public import RegexRel.SourceMatch.Resource.ForwardAst
public import RegexRel.SourceMatch.Resource.ForwardConstruction
public import RegexRel.SourceRelation.Checked.Observed

/-! Bytes for the successful relation frontend, through handoff to search.

A grammar frame owns pending vectors. The second parser retains the first
tree. Both trees stay live through the two builds, the worker, the report
and the validator. The right build retains the left graph. The doubling
policy allows both buffers during relocation. Payload units are bytes,
with strides and capacity policy inherited from the forward Match model.
Growth, fresh allocations, ordinary drops and runtime layout remain service
contracts. Caller-owned strings, native call frames, allocator metadata
and the worker's own workspace are accounted separately. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.FrontendStorage


open SourceMatch.Resource (scalarSlots parserGuard parserGuard_iff retainedAstBytes
  retainedPatternBytes parserBytes ParserPayload MovingBuffer)
open SourceMatch.Trust.ArenaPlan (Owner)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelC1NfaResource (requestCeiling FitsLayout request_ceiling_mono)
open MatchRelB2MirSyntaxBudget (treeSize)
open RustParserRecursive (Parsed)
open RustNfaArena (Resources Nfa)
open RustNfaCompile (stateCost edgeCost)
open RustNfaBackend (Compiled)
open RustAstAdapter (Expr)
open RegexScalarCodec (QueryInput Operand)
open RegexAbsenceCertificate (Prepared prepare compileOperand)
open RelationModel (Request)
open SourceMatch
open SourceMatch.Trust

/-! Relocation snapshots. Model a buffer by its old and new logical
high-water marks. A missing old allocation is represented by zero.
The owner slot of a pending frame is one of four slots per active
grammar level. Each AST or label buffer is owned by a distinct node
of its kind. This discipline only applies to successful parses. -/

structure Buffer where
  old : Nat
  current : Nat
  deriving Repr

def Buffer.storage (b : Buffer) : MovingBuffer :=
  ⟨ArenaPlan.capacity b.old,ArenaPlan.capacity b.current⟩

def Buffer.within (b : Buffer) (cap : Nat) : Prop :=
  b.old ≤ b.current ∧ b.current ≤ cap

theorem Buffer.fits {b : Buffer} {n : Nat} (h : b.within n) : b.storage.Fits n := by
  have grow := (ArenaPlan.capacity_mono h.2).trans (ArenaPlan.capacity_bounds n).2
  exact ⟨(ArenaPlan.capacity_mono h.1).trans grow,grow⟩

/-- A pending vector high-water mark can be justified by the services
that pushed each entry. Each push can retain the old buffer. A completed
relocation can independently give up that buffer. -/
inductive Pushes (s : String) : Nat → Nat → Nat → Buffer → Prop where
  | start {i : Nat} (inside : i ≤ scalarSlots s) :
      Pushes s i i 0 ⟨0,0⟩
  | first {p : RegexSourceLanguage.Policy} {fuel i : Nat} {x : RustParserRecursive.Sequence}
      (inside : i ≤ scalarSlots s) (cat : (ParserSites.layer p s fuel).cat i = .ok x) :
      Pushes s i x.next 1 ⟨0,1⟩
  | concat {p : RegexSourceLanguage.Policy} {fuel i j k old n : Nat}
      {x : Parsed} {body : Expr} (before : Pushes s i j 0 ⟨old,n⟩)
      (atom : (ParserSites.layer p s fuel).leaf j = .ok x)
      (piece : ParserSites.repeatAt p s x.expr x.next = .ok (body,k)) :
      Pushes s i k 0 ⟨n,n+1⟩
  | branch {p : RegexSourceLanguage.Policy} {fuel i j old n : Nat} {x : RustParserRecursive.Sequence}
      (before : Pushes s i j 1 ⟨old,n⟩) (bar : RustParserRecursive.nextChar s j = some '|')
      (cat : (ParserSites.layer p s fuel).cat (j+1) = .ok x) :
      Pushes s i x.next 1 ⟨n,n+1⟩
  | release {i j extra old n : Nat} (before : Pushes s i j extra ⟨old,n⟩) :
      Pushes s i j extra ⟨0,n⟩

theorem Pushes.progress {s : String} {i j extra : Nat} {b : Buffer}
    (steps : Pushes s i j extra b) : b.old ≤ b.current ∧ Parse.Progress s i j extra b.current := by
  induction steps with
  | start pos => exact ⟨le_rfl,Parse.begin_concat pos⟩
  | first pos cat => exact ⟨Nat.zero_le _,Parse.first_branch pos cat⟩
  | concat _ atom piece ih => exact ⟨Nat.le_succ _,Parse.concat_push ih.2 atom piece⟩
  | branch _ bar cat ih => exact ⟨Nat.le_succ _,Parse.branch_push ih.2 bar cat⟩
  | release _ ih => exact ⟨Nat.zero_le _,ih.2⟩

structure Pending where
  slot : Nat
  start : Nat
  cursor : Nat
  extra : Nat
  buf : Buffer

structure ParserFrame where
  index : Buffer
  openings : List Nat
  waiting : List Pending
  children : List (Nat × Buffer)
  sets : List (Nat × Buffer)
  boxes : List Nat

def ParserFrame.payload (f : ParserFrame) : ParserPayload :=
  ⟨f.index.storage, f.waiting.map (fun p => p.buf.storage),
    f.children.map (fun p => p.2.storage), f.sets.map (fun p => p.2.storage), f.boxes.length⟩

def Owned (ids : List Nat) (size : Nat) : Prop :=
  ids.Nodup ∧ ∀ i ∈ ids, i < size

theorem Owned.count {ids : List Nat} {size : Nat} (h : Owned ids size) : ids.length ≤ size := by
  have subset : ids ⊆ List.range size := fun i hi => List.mem_range.mpr (h.2 i hi)
  simpa using h.1.length_le_of_subset subset

/-- Register ownership, cursor progress and high-water marks only. No
assumed bounds on byte totals, frame count or AST size. Temporary class
operations with additional backing stores need a separate service bound. -/
structure Disciplined (s : String) (e : Expr) (f : ParserFrame) : Prop where
  index : f.index.within (scalarSlots s)
  nested : f.openings.Pairwise (· < ·)
  opening : ∀ i ∈ f.openings, RustParserRecursive.nextChar s i = some '('
  waiting : Owned (f.waiting.map Pending.slot) (4 * (f.openings.length + 1))
  steps : ∀ p ∈ f.waiting, Pushes s p.start p.cursor p.extra p.buf
  vectors : Owned (f.children.map Prod.fst) (treeSize e).nodes
  children : ∀ p ∈ f.children, p.2.within (treeSize e).nodes
  labels : Owned (f.sets.map Prod.fst) (treeSize e).nodes
  intervals : ∀ p ∈ f.sets, p.2.within 0x110000
  boxed : Owned f.boxes (treeSize e).nodes

variable {cfg : NativeConfig} {s : String} {t : Parsed} {f : ParserFrame}

theorem opened_positions {e : Expr} (ok : Disciplined s e f) :
    f.openings.length ≤ scalarSlots s := by
  apply Owned.count
  refine ⟨ok.nested.imp Nat.ne_of_lt, fun i hi => ?_⟩
  exact Parse.after_read (ok.opening i hi)

theorem parser_fits (parsed : Parse.run cfg s = .ok t) (ok : Disciplined s t.expr f) :
    f.payload.Fits (scalarSlots s) := by
  have nodes : (treeSize t.expr).nodes ≤ scalarSlots s + 2 :=
    (Parse.on_success cfg s t parsed).nodes
  have groups := opened_positions ok
  have wait := ok.waiting.count
  have vec := ok.vectors.count.trans nodes
  have lab := ok.labels.count.trans nodes
  simp only [List.length_map] at wait vec lab
  refine ⟨Buffer.fits ok.index, ?_, ?_, ?_, ok.boxed.count.trans nodes, ?_, ?_, ?_⟩
  · change (f.waiting.map _).length ≤ _
    rw [List.length_map]; omega
  · simpa [ParserFrame.payload] using vec
  · simpa [ParserFrame.payload] using lab
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨grew,progress⟩ := (ok.steps p hp).progress
    exact Buffer.fits ⟨grew,progress.room.trans (Nat.le_succ _)⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨a,b⟩ := ok.children p hp
    exact Buffer.fits ⟨a,b.trans nodes⟩
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact Buffer.fits (ok.intervals p hp)

theorem parser_peak (parsed : Parse.run cfg s = .ok t) (ok : Disciplined s t.expr f) :
    f.payload.bytes ≤ parserBytes s :=
  SourceMatch.Resource.parser_payload (parser_fits parsed ok)

/-- A frame with a pending root vector and an installed scalar index
is disciplined for every such sequence, regardless of the parsed tree.
Other live vectors and labels require their own unique ownership. -/
def rootFrame (s : String) (i j extra : Nat) (b : Buffer) : ParserFrame :=
  ⟨⟨0,scalarSlots s⟩,[],[⟨0,i,j,extra,b⟩],[],[],[]⟩

theorem disciplined_root (s : String) (e : Expr) {i j extra : Nat} {b : Buffer}
    (steps : Pushes s i j extra b) : Disciplined s e (rootFrame s i j extra b) := by
  constructor <;> simp [rootFrame,Buffer.within,Owned,steps]

theorem pending_buffer {i j extra : Nat} {b : Buffer} (parsed : Parse.run cfg s = .ok t)
    (steps : Pushes s i j extra b) :
    (rootFrame s i j extra b).payload.bytes ≤ parserBytes s :=
  parser_peak parsed (disciplined_root _ _ steps)

theorem retained_ast (parsed : Parse.run cfg s = .ok t) :
    retainedAstBytes t.expr ≤ retainedPatternBytes s := by
  have nodes := (Parse.on_success cfg s t parsed).nodes
  exact ((Nat.le_add_right _ 96).trans (SourceMatch.Resource.retained_ast_bytes_le t.expr)).trans
    (Nat.mul_le_mul_left _ nodes)

/-- Use the original parse and planned, per-operand logical slot counts.
The artificial cursor in this cost projection is never read by the builder. -/
def tree (a : Operand) : Parsed := ⟨a.ast,0⟩

def ast : QueryInput → Nat
  | .single a => retainedAstBytes a.ast
  | .paired _ a b => retainedAstBytes a.ast + retainedAstBytes b.ast

def graphs (rs : Resources) : QueryInput → Nat
  | .single a => Build.plannedBytes rs (tree a)
  | .paired _ a b => Build.plannedBytes rs (tree a) + Build.plannedBytes rs (tree b)

def retained (rs : Resources) (q : QueryInput) : Nat := ast q + graphs rs q

def allocated : RustSearchMachine.Query → Nat
  | .single a => Build.payload a.states
  | .product _ a b => Build.payload a.states + Build.payload b.states

def resident (q : QueryInput) (b : Prepared) : Nat := ast q + allocated b.query

def parsePeak : Request → QueryInput → Nat
  | .empty text, _ => parserBytes text
  | .pair _ l r, .paired _ a _ => max (parserBytes l) (retainedAstBytes a.ast + parserBytes r)
  | _,_ => 0

def buildPeak (rs : Resources) : QueryInput → Nat
  | .single a => Build.peakBytes rs (tree a)
  | .paired _ a b => ArenaPlan.required rs rs (tree a) (tree b)

def peak (rs : Resources) (x : Request) (q : QueryInput) : Nat :=
  max (parsePeak x q) (ast q + buildPeak rs q)

def widths : Request → Bool
  | .empty text => parserGuard text
  | .pair _ l r => parserGuard l && parserGuard r

def layouts (rs : Resources) : QueryInput → Bool
  | .single a => ArenaPlan.space rs (tree a)
  | .paired _ a b => ArenaPlan.space rs (tree a) && ArenaPlan.space rs (tree b)

def static (rs : Resources) (x : Request) (q : QueryInput) : Bool :=
  widths x && layouts rs q

def guard (rs : Resources) (x : Request) (q : QueryInput) (budget : Nat) : Bool :=
  static rs x q && decide (budget < 2 ^ 64 ∧ peak rs x q ≤ budget)

theorem guard_iff (rs : Resources) (x : Request) (q : QueryInput) (budget : Nat) :
    guard rs x q budget = true ↔ static rs x q = true ∧ budget < 2^64 ∧ peak rs x q ≤ budget := by
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq]

variable {rs : Resources} {x : Request} {q : QueryInput} {budget : Nat}

theorem inRange (h : static rs x q = true) : Observed.InRange x := by
  have small {p : String} (ok : parserGuard p = true) : p.utf8ByteSize < 2 ^ 64 :=
    (parserGuard_iff.mp ok).bytes.trans_lt (by decide)
  have good := (Bool.and_eq_true _ _).mp h |>.1
  cases x with
  | empty text => exact small good
  | pair k l r =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp good
    exact ⟨small a,small b⟩

theorem planned_le (rs : Resources) (t : Parsed) :
    Build.plannedBytes rs t ≤ Build.peakBytes rs t := by
  have add (m n : Nat) : m ≤ 2 * m + n := by omega
  exact add (Build.plannedBytes rs t) (MatchRelC1ReverseSeed.intervalBytes * 0x110000)

theorem graphs_le (rs : Resources) (q : QueryInput) :
    graphs rs q ≤ buildPeak rs q := by
  cases q with
  | single a => exact planned_le rs (tree a)
  | paired k a b =>
    exact (Nat.add_le_add_left (planned_le rs (tree b)) (Build.plannedBytes rs (tree a))).trans
      (Nat.le_max_right (Build.peakBytes rs (tree a)) _)

theorem retained_le_peak (rs : Resources) (x : Request) (q : QueryInput) :
    retained rs q ≤ peak rs x q :=
  (Nat.add_le_add_left (graphs_le rs q) (ast q)).trans (Nat.le_max_right (parsePeak x q) _)

theorem exact_budget (ok : guard rs x q budget = true) :
    guard rs x q (peak rs x q) = true ∧
    ∀ n < peak rs x q, guard rs x q n = false := by
  obtain ⟨fit,w,le⟩ := (guard_iff ..).mp ok
  refine ⟨(guard_iff ..).mpr ⟨fit,le.trans_lt w,le_rfl⟩,fun n lt => ?_⟩
  exact Bool.eq_false_iff.mpr fun h => lt.not_ge ((guard_iff ..).mp h).2.2

/-! The grammar at a live level uses one character index, pending
expression vectors and the currently owned AST resources. The payload
of the first successful tree is charged throughout the second parse. -/

structure Parsing (s : String) (t : Parsed) (prior budget : Nat) : Prop where
  cursor : t.next = scalarSlots s
  size : (treeSize t.expr).nodes ≤ scalarSlots s + 2
  repeats : 3 * (treeSize t.expr).repeatDepth ≤ scalarSlots s + 1
  kept : retainedAstBytes t.expr ≤ retainedPatternBytes s
  index : Build.CanGrow 16 (scalarSlots s)
  vectors : Build.CanGrow 48 (scalarSlots s + 2)
  labels : Build.CanGrow 8 0x110000
  frames : ∀ f, Disciplined s t.expr f → prior + f.payload.bytes ≤ budget
  machine : ∀ f, Disciplined s t.expr f →
    (BitVec.ofNat 64 prior + BitVec.ofNat 64 f.payload.bytes).toNat = prior + f.payload.bytes

theorem addition {x y budget : Nat} (width : budget < 2 ^ 64) (fit : x + y ≤ budget) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 y).toNat = x + y := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (fit.trans_lt width)]

theorem parse_frame {prior : Nat} (parsed : Parse.run cfg s = .ok t)
    (ready : parserGuard s = true) (width : budget < 2 ^ 64)
    (allow : prior + parserBytes s ≤ budget) : Parsing s t prior budget := by
  have a := Parse.on_success cfg s t parsed
  have limits := SourceMatch.Resource.parser_payload_layout (parserGuard_iff.mp ready)
  have fits (frame : ParserFrame) (ok : Disciplined s t.expr frame) :
      prior + frame.payload.bytes ≤ budget :=
    (Nat.add_le_add_left (parser_peak parsed ok) prior).trans allow
  exact ⟨a.consumed,a.nodes,a.depth,retained_ast parsed,
    Build.grow_arithmetic (by decide) limits.1,Build.grow_arithmetic (by decide) limits.2,
    Build.grow_arithmetic (by decide) (by unfold FitsLayout; decide),fits,fun _ h => addition width (fits _ h)⟩

/-- The snapshots charge all old and new arena payloads plus an owned label.
The prior allocation stays live, even if this particular build never grows. -/
structure Construct (owner : Owner) (rs : Resources) (s : String) (t : Parsed) (g : Nfa)
    (prior budget : Nat) : Prop where
  evidence : Build.Evidence rs s t g
  work : SourceMatch.Resource.buildCalls t.expr ≤ (scalarSlots s + 2) * g.states.length
  kept : Build.payload g.states ≤ Build.plannedBytes rs t
  held : prior + Build.payload g.states ≤ budget
  machine : (BitVec.ofNat 64 prior + BitVec.ofNat 64 (Build.payload g.states)).toNat =
    prior + Build.payload g.states
  relocation : ∃ fragment : MatchRelC2Compile.Trace.Fragment rs,
    ArenaPlan.Plan owner rs t g fragment ∧ ArenaPlan.During fragment prior budget

theorem construct (owner : Owner) {prior : Nat} (parsed : Parse.run cfg s = .ok t)
    (layout : ArenaPlan.space rs t = true) (width : budget < 2 ^ 64)
    (allow : prior + Build.peakBytes rs t ≤ budget) :
    ∃ result : Compiled, compileOperand rs t.expr = some result ∧
      Construct owner rs s t result.nfa prior budget := by
  obtain ⟨machine,space⟩ := (ArenaPlan.space_iff ..).mp layout
  obtain ⟨result,built,_,ev⟩ := compile_source_graph cfg s t rs machine parsed space
  have grammar := (Parse.run_ok ..).mp parsed
  obtain ⟨accepted,room⟩ := (MatchArena.preflight ..).mp
    (MatchRelG3RawNfa.native_room rs cfg s machine grammar space.1)
  have compiled : compileOperand rs t.expr = some result := by
    have valid := (RustPublicInput.check_direct_ast_exact ..).mpr accepted
    rw [compileOperand, ite_eq_left ⟨valid,room⟩]
    unfold compileSource at built
    rw [Build.run, Build.fromExpr_eq] at built
    exact built
  obtain ⟨fragment,plan⟩ := ArenaPlan.plan_of_evidence owner space ev
  have fit := (Nat.add_le_add_left (plan.retained.trans (planned_le rs t)) prior).trans allow
  refine ⟨result,compiled,ev,?_,plan.retained,fit,addition width fit,fragment,plan,plan.during allow⟩
  rw [ev.states,machine]
  exact (SourceMatch.Resource.build_calls_le MatchRelG3CliEndpoint.wordMax t.expr).trans
    (Nat.mul_le_mul_right _ (SourceMatch.Resource.plan_depth (cfg := cfg) grammar))

/-- Successful branches of analyze_empty_with_backend and
analyze_binary_with_backend. The earlier operand remains distinct even
if the two texts and resulting graphs are equal. -/
inductive Lifetimes (rs : Resources) (budget : Nat) :
    Request → QueryInput → RustSearchMachine.Query → Prop where
  | single {text : String} {a : Parsed} {g : Nfa}
      (read : Parsing text a 0 budget)
      (compile : Construct .left rs text a g (retainedAstBytes a.expr) budget) :
      Lifetimes rs budget (.empty text) (.single (.source text a.expr)) (.single g)
  | pair {kind : RustSearchMachine.ProductQuery} {l r : String} {a b : Parsed} {g h : Nfa}
      (first : Parsing l a 0 budget)
      (second : Parsing r b (retainedAstBytes a.expr) budget)
      (left : Construct .left rs l a g
        (retainedAstBytes a.expr + retainedAstBytes b.expr) budget)
      (right : Construct .right rs r b h
        (retainedAstBytes a.expr + retainedAstBytes b.expr + Build.payload g.states) budget) :
      Lifetimes rs budget (.pair kind l r) (.paired kind (.source l a.expr) (.source r b.expr))
        (.product kind g h)

theorem Lifetimes.allocated_le {query : RustSearchMachine.Query}
    (h : Lifetimes rs budget x q query) : allocated query ≤ graphs rs q := by
  cases h with
  | single _ compile => exact compile.kept
  | pair _ _ left right => exact Nat.add_le_add left.kept right.kept

structure Covered (rs : Resources) (x : Request) (q : QueryInput) (b : Prepared)
    (budget : Nat) : Prop where
  width : budget < 2 ^ 64
  source : Observed.InRange x
  phases : Lifetimes rs budget x q b.query
  peak_fit : peak rs x q ≤ budget
  retained_fit : retained rs q ≤ budget
  live : resident q b ≤ retained rs q
  machine : (BitVec.ofNat 64 (ast q) + BitVec.ofNat 64 (allocated b.query)).toNat = resident q b

theorem cover {b : Prepared} (passed : guard rs x q budget = true)
    (phases : Lifetimes rs budget x q b.query) : Covered rs x q b budget := by
  obtain ⟨checked,width,limit⟩ := (guard_iff ..).mp passed
  have retained_fit := (retained_le_peak rs x q).trans limit
  have bound := Nat.add_le_add_left phases.allocated_le (ast q)
  exact ⟨width,inRange checked,phases,limit,retained_fit,bound,
    addition width (bound.trans retained_fit)⟩

theorem one_operand (parsed : Parse.run cfg s = .ok t)
    (passed : guard rs (.empty s) (.single (.source s t.expr)) budget = true) :
    ∃ b, prepare rs (.single (.source s t.expr)) = some b ∧
      Covered rs (.empty s) (.single (.source s t.expr)) b budget := by
  obtain ⟨valid,width,bound⟩ := (guard_iff ..).mp passed
  obtain ⟨ready,layout⟩ := (Bool.and_eq_true _ _).mp valid
  have peakBounds := max_le_iff.mp bound
  have parseAllow : 0 + parserBytes s ≤ budget := by rw [Nat.zero_add]; exact peakBounds.1
  have buildAllow : retainedAstBytes t.expr + Build.peakBytes rs t ≤ budget := peakBounds.2
  obtain ⟨result,built,h⟩ := construct .left parsed layout width buildAllow
  refine ⟨⟨.single result.nfa,result.side⟩,?_,cover passed ?_⟩
  · simp [prepare,RegexScalarCodec.Operand.ast,built]
  · exact .single (parse_frame parsed ready width parseAllow) h

theorem two_operands {l r : String} {a b : Parsed} (kind : RustSearchMachine.ProductQuery)
    (left : Parse.run cfg l = .ok a) (right : Parse.run cfg r = .ok b)
    (passed : guard rs (.pair kind l r) (.paired kind (.source l a.expr) (.source r b.expr))
      budget = true) :
    ∃ result, prepare rs (.paired kind (.source l a.expr) (.source r b.expr)) = some result ∧
      Covered rs (.pair kind l r) (.paired kind (.source l a.expr) (.source r b.expr))
        result budget := by
  obtain ⟨valid,width,bound⟩ := (guard_iff ..).mp passed
  obtain ⟨ready,layout⟩ := (Bool.and_eq_true _ _).mp valid
  obtain ⟨lr,rr⟩ := (Bool.and_eq_true _ _).mp ready
  obtain ⟨ls,rs'⟩ := (Bool.and_eq_true _ _).mp layout
  have peakBounds := max_le_iff.mp bound
  have parseAllow : max (parserBytes l) (retainedAstBytes a.expr + parserBytes r) ≤ budget :=
    peakBounds.1
  let trees := retainedAstBytes a.expr + retainedAstBytes b.expr
  have buildAllow : trees + ArenaPlan.required rs rs a b ≤ budget := peakBounds.2
  have first := parse_frame left lr width
    (show 0 + parserBytes l ≤ budget by rw [Nat.zero_add]; exact (max_le_iff.mp parseAllow).1)
  have second := parse_frame right rr width (max_le_iff.mp parseAllow).2
  have leftAllow : trees + Build.peakBytes rs a ≤ budget :=
    (Nat.add_le_add_left (Nat.le_max_left ..) trees).trans buildAllow
  obtain ⟨g,cg,lg⟩ := construct .left left ls width leftAllow
  have rightAllow : trees + Build.payload g.nfa.states + Build.peakBytes rs b ≤ budget := by
    rw [Nat.add_assoc]
    have rightSide := (Nat.add_le_add_right lg.kept (Build.peakBytes rs b)).trans
      (Nat.le_max_right (Build.peakBytes rs a) _)
    exact (Nat.add_le_add_left rightSide trees).trans buildAllow
  obtain ⟨h,ch,rh⟩ := construct .right right rs' width rightAllow
  refine ⟨⟨.product kind g.nfa h.nfa,(g.side,h.side)⟩,?_,cover passed ?_⟩
  · simp [prepare,RegexScalarCodec.Operand.ast,cg,ch]
  · exact .pair first second lg rh

/-- The static checks provide the exact logical slot requirements and
the growth layouts. Neither a successful build nor a search is assumed. -/
theorem sound (parsed : RelationModel.parse cfg.policy x = .ok q)
    (passed : guard rs x q budget = true) :
    ∃ b, prepare rs q = some b ∧ Covered rs x q b budget := by
  cases x with
  | empty text =>
    cases h : RustParserAnchors.checkedWhole cfg.policy text with
    | error => simp [RelationModel.parse,h] at parsed
    | ok a =>
      simp [RelationModel.parse,h] at parsed
      subst q
      exact one_operand ((model_parse_operand ..).mpr h) passed
  | pair kind l r =>
    cases hl : RustParserAnchors.checkedWhole cfg.policy l with
    | error => simp [RelationModel.parse,hl] at parsed
    | ok a =>
      cases hr : RustParserAnchors.checkedWhole cfg.policy r with
      | error => simp [RelationModel.parse,hl,hr] at parsed
      | ok b =>
        simp [RelationModel.parse,hl,hr] at parsed
        subst q
        exact two_operands kind ((model_parse_operand ..).mpr hl) ((model_parse_operand ..).mpr hr)
          passed

/-! The relation API uses a single logical state and edge limit, applied
independently to both builders. Minimize those two limits by component.
They are not the simultaneous byte allowance in 'guard'. -/

def merge (a b : Resources) : Resources :=
  ⟨max a.stateSlots b.stateSlots,max a.edgeSlots b.edgeSlots,MatchRelG3CliEndpoint.wordMax⟩

def reserve : QueryInput → Resources
  | .single a => ArenaPlan.reserve (tree a)
  | .paired _ a b => merge (ArenaPlan.reserve (tree a)) (ArenaPlan.reserve (tree b))

theorem larger_space {r s : Resources} {a : Parsed}
    (ok : ArenaPlan.space r a = true) (width : s.wordMax = MatchRelG3CliEndpoint.wordMax)
    (states : r.stateSlots ≤ s.stateSlots) (edges : r.edgeSlots ≤ s.edgeSlots) :
    ArenaPlan.space s a = true := by
  obtain ⟨machine,⟨used,fit,links⟩,layout⟩ := (ArenaPlan.space_iff r a).mp ok
  have same := machine.trans width.symm
  rw [same] at used fit links layout
  exact (ArenaPlan.space_iff ..).mpr ⟨width,⟨used.trans states,fit,links.trans edges⟩,layout⟩

theorem reserve_minimal (fits : layouts rs q = true) :
    layouts (reserve q) q = true ∧ (reserve q).stateSlots ≤ rs.stateSlots ∧
      (reserve q).edgeSlots ≤ rs.edgeSlots := by
  cases q with
  | single a => exact ArenaPlan.reserve_minimal fits
  | paired k a b =>
    obtain ⟨left,right⟩ := (Bool.and_eq_true _ _).mp fits
    obtain ⟨l,ls,le⟩ := ArenaPlan.reserve_minimal left
    obtain ⟨r,rs',re⟩ := ArenaPlan.reserve_minimal right
    refine ⟨(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩,max_le ls rs',max_le le re⟩
    · exact larger_space l rfl (Nat.le_max_left ..) (Nat.le_max_left ..)
    · exact larger_space r rfl (Nat.le_max_right ..) (Nat.le_max_right ..)

theorem peak_same_word {rs' : Resources} (same : rs.wordMax = rs'.wordMax) :
    peak rs x q = peak rs' x q := by
  rcases rs with ⟨a,b,m⟩
  rcases rs' with ⟨c,d,n⟩
  change m = n at same
  subst n
  cases q <;> rfl

theorem minimize (ok : guard rs x q budget = true) :
    guard (reserve q) x q (peak (reserve q) x q) = true ∧
      (reserve q).stateSlots ≤ rs.stateSlots ∧ (reserve q).edgeSlots ≤ rs.edgeSlots ∧
      peak (reserve q) x q ≤ budget := by
  obtain ⟨checks,width,fit⟩ := (guard_iff ..).mp ok
  obtain ⟨sizes,layout⟩ := (Bool.and_eq_true _ _).mp checks
  obtain ⟨small,states,edges⟩ := reserve_minimal layout
  have same : rs.wordMax = (reserve q).wordMax := by
    cases q with
    | single a => exact ((ArenaPlan.space_iff ..).mp layout).1
    | paired k a b => exact ((ArenaPlan.space_iff ..).mp ((Bool.and_eq_true _ _).mp layout).1).1
  rw [peak_same_word same] at fit
  exact ⟨(guard_iff ..).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨sizes,small⟩,fit.trans_lt width,le_rfl⟩,
    states,edges,fit⟩

/-! Decode the final drops from the captured successful and failed
witness-validation paths. This is local verification of the epilogues,
including the transfer of the report before the first successful drop.
A failure drops the report first. Its bytes belong to the publication
budget and do not reduce the AST/graph budget. -/

open SourceMatch.Artifact (rows)

def block (ls : List String) (pc : Nat) : Option String :=
  (⟨pc,""⟩ : Pin.Block).select ls

def dropText (id next : Nat) : String :=
  "        drop(_" ++ toString id ++ ") -> [return: bb" ++ toString next ++ ", unwind unreachable];\n"

def dropInfo (body : String) : Option (Nat × Nat) := do
  let [_,tail] := body.splitOn "        drop(_" | none
  let [id,target] := tail.splitOn ") -> [return: bb" | none
  let [next,_] := target.splitOn ", unwind unreachable];" | none
  return (← id.toNat?, ← next.toNat?)

def walk (ls : List String) (pre : String) (pc : Nat) : Nat → Option (List Nat)
  | 0 => if block ls pc = some "        return;\n" then some [] else none
  | n + 1 => do
    let body ← block ls pc
    let (id,next) ← dropInfo body
    if body = pre ++ dropText id next then
      return id :: (← walk ls "" next n)
    else none

inductive Drops (ls : List String) : String → Nat → List Nat → Prop where
  | done {pc pre} (ret : block ls pc = some "        return;\n") : Drops ls pre pc []
  | more {pc pre id next rest}
      (instruction : block ls pc = some (pre ++ dropText id next))
      (tail : Drops ls "" next rest) : Drops ls pre pc (id :: rest)

theorem walk_sound {ls : List String} {pre : String} {pc n : Nat} {order : List Nat}
    (exec : walk ls pre pc n = some order) : Drops ls pre pc order := by
  induction n generalizing pc pre order with
  | zero =>
    rw [walk] at exec
    split at exec
    · cases exec; exact .done ‹_›
    · contradiction
  | succ n ih =>
    rw [walk] at exec
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at exec
    obtain ⟨body,read,⟨id,next⟩,_,exec⟩ := exec
    dsimp only at exec
    split at exec
    · rename_i exactBody
      cases rest : walk ls "" next n with
      | none => simp [rest] at exec
      | some tail =>
        simp [rest] at exec
        subst order
        exact .more (read.trans (congrArg some exactBody)) (ih rest)
    · contradiction

def successStart : Bool → String
  | true => r###"        _105 = move _95;
        _0 = Result::<report::Report, AnalyzeError>::Ok(move _105);
"###
  | false => r###"        _62 = move _54;
        _0 = Result::<report::Report, AnalyzeError>::Ok(move _62);
"###

def residual : Bool → String
  | true => r###"        _104 = move ((_98 as Break).0: std::result::Result<!, analysis::AnalyzeError>);
        _0 = <Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual(copy _104) -> [return: bb53, unwind unreachable];
"###
  | false => r###"        _61 = move ((_56 as Break).0: std::result::Result<!, analysis::AnalyzeError>);
        _0 = <Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual(copy _61) -> [return: bb30, unwind unreachable];
"###

def locals (pair : Bool) : List Nat := if pair then [76,74,34,19] else [36,5]
def report (pair : Bool) : Nat := if pair then 95 else 54
def start (pair : Bool) : Nat := if pair then 51 else 28
def target (mir : String) (pair : Bool) : Option String := do
  let fn ← Pin.analysisBodies[if pair then 1 else 3]?
  fn.select (rows mir)

def checkReleases (pair : Bool) (body : String) : Bool :=
  let ls := rows body
  walk ls (successStart pair) (start pair) (locals pair).length == some (locals pair) &&
  block ls (start pair + 1) == some (residual pair) &&
  walk ls "" (start pair + 2) ((locals pair).length + 1) == some (report pair :: locals pair)

def releaseGuard (mir : String) (pair : Bool) : Bool :=
  match target mir pair with
  | none => false
  | some body => checkReleases pair body

structure Epilogues (mir : String) (pair : Bool) (order : List Nat) : Prop where
  captured : ∃ body, target mir pair = some body ∧
    Drops (rows body) (successStart pair) (start pair) order ∧
    block (rows body) (start pair + 1) = some (residual pair) ∧
    Drops (rows body) "" (start pair + 2) (report pair :: order)

theorem release_sound {mir : String} {pair : Bool} (ok : releaseGuard mir pair = true) :
    Epilogues mir pair (locals pair) := by
  unfold releaseGuard at ok
  cases h : target mir pair with
  | none => simp [h] at ok
  | some body =>
    simp only [h,checkReleases,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨body,h,walk_sound ok.1.1,ok.1.2,walk_sound ok.2⟩

def binary : Request → Bool
  | .pair .. => true
  | .empty _ => false

/-- Reverse allocation order. The graph debit is computed from the built
arena, including all rows, edges and labels. The report belongs to a
different account. -/
def charges : QueryInput → RustSearchMachine.Query → List (Nat × Nat)
  | .single a,.single g => [(36,Build.payload g.states),(5,retainedAstBytes a.ast)]
  | .paired _ a b,.product _ g h =>
    [(76,Build.payload h.states),(74,Build.payload g.states),
     (34,retainedAstBytes b.ast),(19,retainedAstBytes a.ast)]
  | _,_ => []

def total (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum

theorem account {b : Prepared} (fit : Covered rs x q b budget) :
    (charges q b.query).map Prod.fst = locals (binary x) ∧
    total (charges q b.query) = resident q b := by
  unfold resident
  generalize h : b.query = query
  have p := fit.phases
  rw [h] at p
  cases p <;> constructor
  · rfl
  · simp only [total,charges,ast,allocated,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Operand.ast]
    omega
  · rfl
  · simp only [total,charges,ast,allocated,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Operand.ast]
    omega

/-- A machine-word debit cannot underflow. The successor has exactly the
remaining owners' charge and the chain ends at zero. -/
inductive Settles : List (Nat × Nat) → Nat → Prop where
  | done : Settles [] 0
  | step {id bytes balance : Nat} {rest : List (Nat × Nat)}
      (amount : bytes ≤ balance)
      (sub : (BitVec.ofNat 64 balance - BitVec.ofNat 64 bytes).toNat = total rest)
      (tail : Settles rest (balance - bytes)) :
      Settles ((id,bytes) :: rest) balance

theorem settle {xs : List (Nat × Nat)} (width : total xs < 2^64) :
    Settles xs (total xs) := by
  induction xs with
  | nil => exact .done
  | cons item rest ih =>
    obtain ⟨id,bytes⟩ := item
    have sum : total ((id,bytes) :: rest) = bytes + total rest := by simp [total]
    rw [sum] at width ⊢
    have tail : total rest < 2 ^ 64 := (Nat.le_add_left _ _).trans_lt width
    refine .step (Nat.le_add_right ..) ?_ ?_
    · rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt tail]
    · rw [Nat.add_sub_cancel_left]
      exact ih tail

theorem after_validation {mir : String} {b : Prepared} (fit : Covered rs x q b budget)
    (ok : releaseGuard mir (binary x) = true) :
    Epilogues mir (binary x) ((charges q b.query).map Prod.fst) ∧
    ((charges q b.query).map Prod.fst).Nodup ∧ Settles (charges q b.query) (resident q b) := by
  obtain ⟨ids,sum⟩ := account fit
  rw [ids,← sum]
  refine ⟨release_sound ok,?_,settle ?_⟩
  · cases binary x <;> decide
  · rw [sum]
    exact (fit.live.trans fit.retained_fit).trans_lt fit.width

end RegexRel.SourceRelation.Checked.FrontendStorage
