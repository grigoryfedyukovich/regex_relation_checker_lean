module

public import RegexRel.SourceRelation.Checked.MeteredRoute

/-! Refine the parser's payload cuts into backing blocks. Grammar vectors
move their initialized children during growth. Only the vector's old
buffer overlaps its replacement. The first alternation slot is reserved
before parsing its first branch and can be released even on a failure.

Index and interval-vector capacities are the conservative capacities of
the payload model. The block list counts the allocations at those
capacities. Opaque character-set routines, diagnostics and native allocator
availability remain contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.FrontendBlocks


open RustParserRecursive (Parsed Sequence nextChar stopsConcat concatNode altNode)
open ParserSites (Result)
open SourceRelation SourceRelation.Checked
open OutputStorage (Fees tax round_bounds)
open ConstructionBudget (Block block payload charge payload_append)
open FrontendLifetime

set_option maxRecDepth 12288
set_option maxHeartbeats 2400000

structure Meter (α : Type) where
  output : Result (α × List Block)
  cuts : List (List Block)

def Meter.retained (m : Meter α) : List Block :=
  match m.output with
  | .error _ => []
  | .ok (_, xs) => xs

def Meter.project (m : Meter α) : Grammar.Meter α :=
  ⟨m.output.map (fun (x, xs) => (x, payload xs)), m.cuts.map payload⟩

def Meter.after (m : Meter α) (k : α → List Block → Meter β) : Meter β :=
  match m.output with
  | .error f => ⟨.error f, m.cuts⟩
  | .ok (x, xs) =>
    let next := k x xs
    ⟨next.output, m.cuts ++ next.cuts⟩

def Meter.hold (m : Meter α) (xs : List Block) : Meter α :=
  ⟨m.output, m.cuts.map (xs ++ ·)⟩

def Meter.observe (m : Meter α) (xs : List Block) : Meter α :=
  ⟨m.output, xs :: m.cuts⟩

def Meter.done (x : α) (xs : List Block) : Meter α :=
  ⟨.ok (x, xs), [xs]⟩

def Meter.record (r : Result α) (xs : List Block) : Meter α :=
  ⟨r.map (fun x => (x, xs)), [xs]⟩

theorem Meter.project_after (m : Meter α) (k : α → List Block → Meter β)
    (f : α → Nat → Grammar.Meter β)
    (same : ∀ x xs, (k x xs).project = f x (payload xs)) :
    (m.after k).project = m.project.after f := by
  cases h : m.output with
  | error fault =>
    simp [Meter.after, Meter.project, Grammar.Meter.after, h, Except.map, Bind.bind, Except.bind]
  | ok answer =>
    obtain ⟨x, xs⟩ := answer
    have eq := same x xs
    simp [Meter.after, Meter.project, Grammar.Meter.after, h, Except.map, Bind.bind, Except.bind]
    exact ⟨congrArg Grammar.Meter.output eq, congrArg Grammar.Meter.cuts eq⟩

theorem Meter.project_after_eq {m : Meter α} {n : Grammar.Meter α}
    {k : α → List Block → Meter β} {f : α → Nat → Grammar.Meter β}
    (first : m.project = n)
    (same : ∀ x xs, (k x xs).project = f x (payload xs)) :
    (m.after k).project = n.after f := by
  rw [Meter.project_after m k f same, first]

@[simp] theorem Meter.project_record_after_ok (x : α) (xs held : List Block)
    (k : α → List Block → Meter β) :
    (((Meter.record (.ok x) xs).hold held).after k).project =
      ⟨(k x xs).project.output, (payload held + payload xs) :: (k x xs).project.cuts⟩ := by
  simp [Meter.record, Meter.hold, Meter.after, Meter.project, Except.map]

@[simp] theorem Meter.project_hold (m : Meter α) (xs : List Block) :
    (m.hold xs).project = m.project.hold (payload xs) := by
  simp [Meter.hold, Meter.project, Grammar.Meter.hold, List.map_map, Function.comp_def]

@[simp] theorem Meter.project_observe (m : Meter α) (xs : List Block) :
    (m.observe xs).project = m.project.observe (payload xs) := rfl

@[simp] theorem Meter.project_done (x : α) (xs : List Block) :
    (Meter.done x xs).project = Grammar.Meter.done x (payload xs) := rfl

@[simp] theorem Meter.project_record (r : Result α) (xs : List Block) :
    (Meter.record r xs).project = Grammar.Meter.charge r (payload xs) := by
  cases r <;> rfl

theorem Meter.retained_payload (m : Meter α) : payload m.retained = m.project.retained := by
  cases h : m.output with
  | error f => simp [Meter.retained, Meter.project, Grammar.Meter.retained, h, Except.map]
  | ok a =>
    cases a
    simp [Meter.retained, Meter.project, Grammar.Meter.retained, h, Except.map]

structure Pending where
  count : Nat
  slots : Nat
  children : List Block

def Pending.bytes (v : Pending) : Grammar.Pending := ⟨v.count, v.slots, payload v.children⟩
def Pending.empty : Pending := ⟨0, 0, []⟩
def Pending.first (xs : List Block) : Pending := ⟨1, 1, xs⟩
def Pending.push (v : Pending) (xs : List Block) : Pending :=
  ⟨v.count + 1, NativeTarget.grow v.slots (v.count + 1) 4, v.children ++ xs⟩

def Pending.live (v : Pending) : List Block := block 48 v.slots ++ v.children

def Pending.retained (v : Pending) : List Block :=
  if v.count ≤ 1 then v.children else v.live

def Pending.release (v : Pending) : List Block :=
  if v.count ≤ 1 then block 48 v.slots else []

def Pending.pushPeak (v : Pending) (xs : List Block) : List Block :=
  let next := v.push xs
  next.live ++ if next.slots = v.slots then [] else block 48 v.slots

@[simp] theorem Pending.bytes_empty : Pending.empty.bytes = Grammar.Pending.empty := rfl

@[simp] theorem Pending.bytes_first (xs : List Block) :
    (Pending.first xs).bytes = Grammar.Pending.first (payload xs) := rfl

@[simp] theorem Pending.bytes_push (v : Pending) (xs : List Block) :
    (v.push xs).bytes = v.bytes.push (payload xs) := by
  simp [Pending.push, Pending.bytes, Grammar.Pending.push]

@[simp] theorem Pending.payload_live (v : Pending) :
    payload v.live = v.bytes.live := by
  simp [Pending.live, Pending.bytes, Grammar.Pending.live]

@[simp] theorem Pending.payload_retained (v : Pending) :
    payload v.retained = v.bytes.retained := by
  by_cases h : v.count ≤ 1
  · simp [Pending.retained, Grammar.Pending.retained, Pending.bytes, h]
  · have h' : ¬v.bytes.count ≤ 1 := h
    simp only [Pending.retained, Grammar.Pending.retained, ite_eq_right h, ite_eq_right h',
      Pending.payload_live]

@[simp] theorem Pending.payload_release (v : Pending) :
    payload v.release = v.bytes.live - v.bytes.retained := by
  by_cases h : v.count ≤ 1
  · simp [Pending.release, Pending.bytes, Grammar.Pending.live, Grammar.Pending.retained, h]
  · simp [Pending.release, Pending.bytes, Grammar.Pending.retained, h]

@[simp] theorem Pending.payload_pushPeak (v : Pending) (xs : List Block) :
    payload (v.pushPeak xs) = v.bytes.pushPeak (payload xs) := by
  unfold Pending.pushPeak Grammar.Pending.pushPeak
  simp only [payload_append, Pending.payload_live, Pending.bytes_push]
  change _ + payload (if (v.push xs).slots = v.slots then [] else block 48 v.slots) =
    _ + (if (v.push xs).slots = v.slots then 0 else 48 * v.slots)
  split <;> simp

def leaf (r : Result Parsed) : List Block :=
  match r with
  | .ok ⟨.charSet _ _, _⟩ => block 8 (NativeTarget.capacity 0x110000)
  | _ => []

@[simp] theorem payload_leaf (r : Result Parsed) : payload (leaf r) = Grammar.leafBytes r := by
  cases r with
  | error f => rfl
  | ok t =>
    cases t with
    | mk expr i => cases expr <;> simp [leaf, Grammar.leafBytes, Grammar.label]

def repeatBlock (before after : Nat) : List Block := if after = before then [] else block 48 1

@[simp] theorem payload_repeatBlock (i j : Nat) :
    payload (repeatBlock i j) = Grammar.repeatBox i j := by
  by_cases h : j = i <;> simp [repeatBlock, Grammar.repeatBox, h]

structure Layer where
  atom : Nat → Meter Parsed
  concat : Pending → Nat → Meter Sequence
  branches : Pending → Nat → Meter Sequence
  alt : Nat → Meter Parsed

def atom (p : RegexSourceLanguage.Policy) (s : String) (inner : Nat → Meter Parsed) (i : Nat) : Meter Parsed :=
  if nextChar s i = some '(' ∧ nextChar s (i + 1) ≠ some '?' then
    (inner (i + 1)).after fun t xs => Meter.record (ParserSites.groupEnd s i t) xs
  else
    let r := ParserSites.atomStep p s (fun j => .error (ParserSites.abortAt s j)) i
    Meter.record r (leaf r)

def concat (p : RegexSourceLanguage.Policy) (s : String) (g : Layer) (v : Pending) (i : Nat) : Meter Sequence :=
  if stopsConcat s i then
    (Meter.done ⟨[], i⟩ v.retained).hold v.release
  else
    ((g.atom i).hold v.live).after fun x xs =>
      let r := ParserSites.repeatAt p s x.expr x.next
      let result := r.map fun (body, j) => (body, j, xs ++ repeatBlock x.next j)
      ((Meter.record result xs).hold v.live).after fun (body, j, kept) _ =>
        ((g.concat (v.push kept) j).observe (v.pushPeak kept)).after
          fun tail total => Meter.done ⟨body :: tail.expressions, tail.next⟩ total

def branches (s : String) (g : Layer) (v : Pending) (i : Nat) : Meter Sequence :=
  if nextChar s i = some '|' then
    ((g.concat .empty (i + 1)).hold v.live).after fun x xs =>
      ((g.branches (v.push xs) x.next).observe (v.pushPeak xs)).after
        fun rest total => Meter.done
          ⟨concatNode s (i + 1) x.next x.expressions :: rest.expressions, rest.next⟩ total
  else
    (Meter.done ⟨[], i⟩ v.retained).hold v.release

def alt (s : String) (g : Layer) (i : Nat) : Meter Parsed :=
  ((g.concat .empty i).hold (Pending.first []).live).after fun x xs =>
    let v := Pending.first xs
    ((g.branches v x.next).observe v.live).after fun rest total =>
      Meter.done
        ⟨altNode s i rest.next (concatNode s i x.next x.expressions) rest.expressions, rest.next⟩ total

def layer (p : RegexSourceLanguage.Policy) (s : String) : Nat → Layer
  | 0 =>
    let stop {α : Type} (i : Nat) : Result α := .error (ParserSites.abortAt s i)
    ⟨fun i => Meter.record (stop i) [], fun v i => (Meter.record (stop i) []).hold v.live,
      fun v i => (Meter.record (stop i) []).hold v.live, fun i => Meter.record (stop i) []⟩
  | n + 1 =>
    let g := layer p s n
    ⟨atom p s g.alt, concat p s g, branches s g, alt s g⟩

def index (s : String) : List Block := block 16 (NativeTarget.capacity s.utf8ByteSize)

def measure (p : RegexSourceLanguage.Policy) (s : String) : Meter Parsed :=
  let raw := (layer p s (6 * (s.toList.length + 1))).alt 0
  let run := (raw.after fun t xs =>
    Meter.record (ParserSites.complete s t >>= ParserSites.anchor) xs).hold (index s)
  run.observe (index s ++ index s)

def pair (p : RegexSourceLanguage.Policy) (left right : String) : Meter (Parsed × Parsed) :=
  (measure p left).after fun x xs =>
    ((measure p right).hold xs).after fun y ys =>
      Meter.done (x, y) (xs ++ ys)

theorem project_layer (p : RegexSourceLanguage.Policy) (s : String) (fuel : Nat) :
    (∀ i, ((layer p s fuel).atom i).project = (Grammar.layer p s fuel).atom i) ∧
    (∀ v i, ((layer p s fuel).concat v i).project = (Grammar.layer p s fuel).concat v.bytes i) ∧
    (∀ v i, ((layer p s fuel).branches v i).project = (Grammar.layer p s fuel).branches v.bytes i) ∧
    (∀ i, ((layer p s fuel).alt i).project = (Grammar.layer p s fuel).alt i) := by
  induction fuel with
  | zero =>
    exact ⟨fun _ => rfl, fun _ _ => by simp [layer, Grammar.layer],
      fun _ _ => by simp [layer, Grammar.layer], fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨atomEq, concatEq, branchesEq, altEq⟩ := ih
    simp only [layer, Grammar.layer]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      unfold atom Grammar.atom
      split
      · apply Meter.project_after_eq
        · exact altEq _
        · intro t xs
          simp
      · simp
    · intro v i
      unfold concat Grammar.concat
      split
      · simp
      · apply Meter.project_after_eq
        · simp [atomEq]
        · intro x xs
          cases step : ParserSites.repeatAt p s x.expr x.next with
          | error f =>
            simp [Meter.after, Meter.hold, Meter.record, Meter.project, Grammar.Meter.after,
              Grammar.Meter.charge, Grammar.Meter.hold, Except.map, Bind.bind, Except.bind]
          | ok answer =>
            obtain ⟨body, j⟩ := answer
            simp only [Except.map, Meter.project_record_after_ok]
            have tail :
                ((((layer p s n).concat (v.push (xs ++ repeatBlock x.next j)) j).observe
                    (v.pushPeak (xs ++ repeatBlock x.next j))).after fun rest total =>
                      Meter.done (⟨body :: rest.expressions, rest.next⟩ : Sequence) total).project =
                ((((Grammar.layer p s n).concat (v.bytes.push (payload xs + Grammar.repeatBox x.next j)) j).observe
                    (v.bytes.pushPeak (payload xs + Grammar.repeatBox x.next j))).after fun rest total =>
                      Grammar.Meter.done (⟨body :: rest.expressions, rest.next⟩ : Sequence) total) := by
              apply Meter.project_after_eq
              · simp [concatEq]
              · intro rest total
                simp
            rw [tail, Pending.payload_live]
            rfl
    · intro v i
      unfold branches Grammar.branches
      split
      · apply Meter.project_after_eq
        · simp [concatEq]
        · intro x xs
          apply Meter.project_after_eq
          · simp [branchesEq]
          · intro rest total
            simp
      · simp
    · intro i
      unfold alt Grammar.alt
      apply Meter.project_after_eq
      · simp [concatEq]
      · intro x xs
        apply Meter.project_after_eq
        · simp [branchesEq]
        · intro rest total
          simp

@[simp] theorem payload_index (s : String) : payload (index s) = Grammar.indexBytes s :=
  ConstructionBudget.payload_block _ _

theorem project_measure (p : RegexSourceLanguage.Policy) (s : String) :
    (measure p s).project = Grammar.measure p s := by
  unfold measure Grammar.measure Grammar.raw
  rw [Meter.project_observe, Meter.project_hold, payload_append, payload_index, ← Nat.two_mul]
  congr 2
  apply Meter.project_after_eq
  · exact (project_layer p s _).2.2.2 _
  · intro t xs
    simp

theorem project_pair (p : RegexSourceLanguage.Policy) (left right : String) :
    (pair p left right).project = Grammar.pair p left right := by
  unfold pair Grammar.pair
  apply Meter.project_after_eq
  · rw [project_measure]
  · intro x xs
    apply Meter.project_after_eq
    · rw [Meter.project_hold, project_measure]
    · intro y ys
      simp


/-- Largest modeled simultaneous block count, including the retained
result that crosses from parsing into construction. -/
def Meter.blockCount (m : Meter α) : Nat :=
  (m.cuts.map List.length).foldr max m.retained.length

private theorem le_fold_max (ns : List Nat) (base n : Nat) (h : n = base ∨ n ∈ ns) :
    n ≤ ns.foldr max base := by
  induction ns with
  | nil =>
    exact (Or.resolve_right h (by simp)).le
  | cons hd tl ih =>
    rcases h with rfl | found
    · exact (ih (.inl rfl)).trans (Nat.le_max_right _ _)
    · rcases List.mem_cons.mp found with rfl | rest
      · exact Nat.le_max_left _ _
      · exact (ih (.inr rest)).trans (Nat.le_max_right _ _)

theorem Meter.cut_count (m : Meter α) {xs : List Block} (seen : xs ∈ m.cuts) :
    xs.length ≤ m.blockCount :=
  le_fold_max _ _ _ (.inr (List.mem_map_of_mem seen))

theorem Meter.retained_count (m : Meter α) : m.retained.length ≤ m.blockCount :=
  le_fold_max _ _ _ (.inl rfl)

theorem charge_le_payload (f : Fees) (aligned : 0 < f.alignment) (xs : List Block) :
    charge f xs ≤ payload xs + xs.length * tax f := by
  induction xs with
  | nil => simp [charge]
  | cons x xs ih =>
    have h := Nat.add_le_add (round_bounds f aligned x.payload).2 ih
    simpa [charge, payload, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

def count (p : RegexSourceLanguage.Policy) : RelationModel.Request → Nat
  | .empty text => (measure p text).blockCount
  | .pair _ l r => (pair p l r).blockCount

/-- Extra bytes for metadata and alignment of the modeled parser blocks.
The estimate follows parser decisions, including early errors. -/
def parserAllowance (f : Fees) (p : RegexSourceLanguage.Policy) (x : RelationModel.Request) : Nat :=
  count p x * tax f

open RelationEvidence
open RouteEnvelope (env)
open BudgetedHeaders (Limit Ran Calls)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open Trust

/-- Reuse the joint phase budget with a sufficient parser supplement.
The existing scalar supplement also appears in publication, so this
route conservatively carries the parser supplement there. -/
def routeFees (ctx : Canonical.Context) (f : Fees) (x : RelationModel.Request) : Fees :=
  {f with libraryHeap := f.libraryHeap + parserAllowance f ctx.cfg.policy x}

def routeLimit (ctx : Canonical.Context) (a : Limit) (x : RelationModel.Request) : Limit :=
  {a with fees := routeFees ctx a.fees x}

def quote {pin : Canonical.Capture} (pg : CheckedReceipts.Program pin)
    (l : Launch) (f : Fees) : Option Price :=
  MeteredRoute.quote pg l (routeFees (env pin l.route) f l.route.val.fields.request)

def permits (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price) : Bool :=
  let ctx := env pin l.route
  MeteredRoute.permits ctx early (routeLimit ctx a l.route.val.fields.request) l p

@[simp] theorem charge_routeFees (ctx : Canonical.Context) (f : Fees) (x : RelationModel.Request) (xs : List Block) :
    charge (routeFees ctx f x) xs = charge f xs := rfl

@[simp] theorem carry_routeLimit (ctx : Canonical.Context) (a : Limit) (x : RelationModel.Request)
    (early : Bool) (l : Launch) :
    MeteredRoute.carry early (routeLimit ctx a x) l = MeteredRoute.carry early a l := rfl

private theorem cut_charge (m : Meter α) (f : Fees) (aligned : 0 < f.alignment) {room}
    (fit : ∀ n ∈ m.project.cuts, (f.libraryHeap + m.blockCount * tax f) + n ≤ room)
    {xs : List Block} (seen : xs ∈ m.cuts) :
    f.libraryHeap + charge f xs ≤ room := by
  have b := fit (payload xs) (List.mem_map_of_mem seen)
  have c := (charge_le_payload f aligned xs).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (m.cut_count seen)) _)
  omega

private theorem retained_charge (m : Meter α) (f : Fees) (aligned : 0 < f.alignment) :
    f.libraryHeap + charge f m.retained ≤
      (f.libraryHeap + m.blockCount * tax f) + m.project.retained := by
  have c := (charge_le_payload f aligned m.retained).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ m.retained_count) _)
  rw [m.retained_payload] at c
  omega

open ConstructionBudget (cuts resident)
open RegexScalarCodec (QueryInput)

/-- Every live cut uses the original allocator tariff, including the
parser blocks that stay alive during a build. The right builder also
holds the left builder's final arena. -/
def Built (ctx : Canonical.Context) (f : Fees) (x : RelationModel.Request) (q : QueryInput) (room : Nat) : Prop :=
  let rs := FrontendStorage.reserve q
  match x with
  | .empty text =>
    let parser := measure ctx.cfg.policy text
    ∃ t, Parse.run ctx.cfg text = .ok t ∧ ArenaPlan.space rs t = true ∧
      text.utf8ByteSize < 2^64 ∧
      (∀ xs ∈ parser.cuts, f.libraryHeap + charge f xs ≤ room) ∧
      ∃ g : MatchRelC2Compile.Trace.Fragment rs,
        ArenaPlan.collect rs t = some g ∧ Build.run rs t = some g.graph ∧
        ∀ xs ∈ cuts g.storage.history,
          f.libraryHeap + charge f parser.retained + charge f xs ≤ room
  | .pair _ l r =>
    let parser := pair ctx.cfg.policy l r
    ∃ t u, SourceRelation.parsePair ctx.cfg l r = .ok (t, u) ∧
      ArenaPlan.space rs t = true ∧ ArenaPlan.space rs u = true ∧
      (∀ xs ∈ parser.cuts, f.libraryHeap + charge f xs ≤ room) ∧
      ∃ g h : MatchRelC2Compile.Trace.Fragment rs,
        Build.run rs t = some g.graph ∧ Build.run rs u = some h.graph ∧
        (∀ xs ∈ cuts g.storage.history,
          f.libraryHeap + charge f parser.retained + charge f xs ≤ room) ∧
        ∀ xs ∈ cuts h.storage.history, f.libraryHeap + charge f parser.retained +
          (charge f (resident g.graph.states) + charge f xs) ≤ room

theorem built_of_metered {ctx : Canonical.Context} {f : Fees} {x : RelationModel.Request}
    {q : QueryInput} {room : Nat} (aligned : 0 < f.alignment)
    (got : MeteredRoute.Built ctx (routeFees ctx f x) x q room) :
    Built ctx f x q room := by
  cases x with
  | empty text =>
    obtain ⟨t, parsed, space, width, heap, g, trace, run, builds⟩ := got
    let parser := measure ctx.cfg.policy text
    have retained := retained_charge parser f aligned
    rw [project_measure] at retained
    refine ⟨t, parsed, space, width, fun xs seen => cut_charge parser f aligned ?_ seen, g, trace, run, ?_⟩
    · simpa only [parser, project_measure, routeFees, parserAllowance, count] using heap
    · intro xs seen
      have bound := builds xs seen
      rw [charge_routeFees] at bound
      exact (Nat.add_le_add_right retained _).trans bound.1
  | pair kind l r =>
    obtain ⟨t, u, parsed, first, second, heap, g, h, buildL, buildR, cutsL, cutsR⟩ := got
    let parser := pair ctx.cfg.policy l r
    have retained := retained_charge parser f aligned
    rw [project_pair] at retained
    refine ⟨t, u, parsed, first, second, fun xs seen => cut_charge parser f aligned ?_ seen, g, h, buildL, buildR, ?_, ?_⟩
    · simpa only [parser, project_pair, routeFees, parserAllowance, count] using heap
    · intro xs seen
      have bound := cutsL xs seen
      rw [charge_routeFees] at bound
      exact (Nat.add_le_add_right retained _).trans bound
    · intro xs seen
      have bound := cutsR xs seen
      rw [charge_routeFees, charge_routeFees] at bound
      exact (Nat.add_le_add_right retained _).trans bound

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {a : Limit} {l : Launch} {p : Price} {early : Bool}
  {limits : Schema.Limits} {raw : List ClockSites.Reading} {pk : CommandTrace.Packet}

theorem constructed (price : quote pg l a.fees = some p) (ok : permits pin early a l p = true) :
    Built (env pin l.route) a.fees l.route.val.fields.request p.input
      (a.heap - MeteredRoute.carry early a l) := by
  let limit := routeLimit (env pin l.route) a l.route.val.fields.request
  exact built_of_metered (MeteredRoute.split (a := limit) ok).1
    (MeteredRoute.constructed (a := limit) price ok)

/-- The joint check composes the charged frontend with the same walked,
published and process evidence. The parser allowance depends only on
the request and the allocator tariff. -/
theorem bounded (price : quote pg l a.fees = some p) (ok : permits pin early a l p = true)
    (ran : Ran pg limits l raw pk) :
    Built (env pin l.route) a.fees l.route.val.fields.request p.input
      (a.heap - MeteredRoute.carry early a l) ∧
    MeteredRoute.Walked pin l (routeFees (env pin l.route) a.fees l.route.val.fields.request)
      p.input p.graphs pk ∧
    MeteredRoute.Published (env pin l.route)
      (routeFees (env pin l.route) a.fees l.route.val.fields.request)
      l.route.val.fields.request p.graphs pk ∧
    Calls pg l p.input p.graphs pk ∧ Explains (PinDelta.authority limits) l.route pk pk.file := by
  let limit := routeLimit (env pin l.route) a l.route.val.fields.request
  obtain ⟨built, walked, published, calls, verdict⟩ := MeteredRoute.bounded (a := limit) price ok ran
  exact ⟨built_of_metered (MeteredRoute.split (a := limit) ok).1 built, walked, published, calls, verdict⟩

/-- The accepted live-cut envelope also validates the signed layout and
64-bit tariff arithmetic of each block at that cut. -/
theorem block_words (ok : permits pin early a l p = true) {xs : List Block} {b : Block}
    (fit : a.fees.libraryHeap + charge a.fees xs ≤ a.heap - MeteredRoute.carry early a l)
    (seen : b ∈ xs) :
    OutputStorage.charged a.fees b.payload < 2^63 ∧
    (BitVec.ofNat 64 b.stride * BitVec.ofNat 64 b.slots).toNat = b.payload ∧
    (BitVec.ofNat 64 b.payload + BitVec.ofNat 64 a.fees.metadata +
      BitVec.ofNat 64 (a.fees.alignment - 1)).toNat = b.payload + a.fees.metadata + (a.fees.alignment - 1) := by
  let limit := routeLimit (env pin l.route) a l.route.val.fields.request
  obtain ⟨pos, align, _, _, _, _, width, _, _⟩ :=
    (MeteredRoute.permits_iff (a := limit) (h := a.heap) (s := a.stack)).mp ok
  have safe : charge a.fees xs < 2^63 :=
    ((Nat.le_add_left _ _).trans (fit.trans (Nat.sub_le ..))).trans_lt width
  exact ConstructionBudget.block_words pos align safe seen

end RegexRel.SourceMatch.Resource.FrontendBlocks
