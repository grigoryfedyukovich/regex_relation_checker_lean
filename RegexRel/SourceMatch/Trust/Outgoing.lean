module

public import RegexRel.SourceMatch.Trust.Ownership
public import RegexRel.SourceMatch.Trust.Representatives
public import RegexRel.SourceMatch.Trust.Parser
public import RegexRel.SourceRelation.Checked.LiveStorage
public import RegexRel.RustSearchOrder

/-! Outgoing labels and representative characters on the two worker paths.
The projection reads the actual graph registers, key fields, chain operands,
callback projections, Option branches and boundary constants. Admission also
requires the fixed operands, continuations and block order of the selected
bodies. The candidate reader alone is untrusted and can execute edited operands.

A slice iterator enumerates its live borrow in order. The normal-return
contracts cover state indexing, Vec dereference and push, allocation and
alignment, Borrow, sorting, adjacent deduplication and char::from_u32.
The two nested boundary loops execute their own discriminants. An invalid
index, unknown continuation or overflow has no successful return. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Outgoing

open RustNfaArena (Nfa Transition State readState labelAdmitted)
open RustAstAdapter (CheckedSet)
open RustSearchMachine (Query Profile Key Side Valid)
open RustSearchExpand (ObservationSupply)
open SourceRelation
open SourceRelation.Checked
open SourceMatch.Artifact (rows)
open _root_.RegexRel.SourceMatch.Trust.Parser (branchPairs branchTarget uniqueLine literalBetween)
open Representatives (selectUnique)
open MatchRelA1MirDecode (Lookup)
open MatchRelA1MirCaptured (captured)

abbrev Table := List (String × Nat)

structure Operand where
  receiver : Nat
  projection : Nat
  deriving DecidableEq

structure Pull where
  single : Operand
  first : Operand
  second : Operand
  chain : Nat × Nat
  edgeField : Nat
  labelField : Nat
  intervalsField : Nat
  deriving DecidableEq

structure Push where
  sets : Table
  ranges : Table
  initial : Nat × Nat
  lower : Nat
  upper : Nat
  increment : Nat
  deriving DecidableEq

structure Program where
  pull : Pull
  push : Push
  lookup : Lookup
  deriving DecidableEq

def canonical : Program :=
  ⟨⟨⟨1,0⟩,⟨2,0⟩,⟨3,1⟩,(70,75),1,0,0⟩,
    ⟨[("0",8),("1",7),("otherwise",6)],[("0",4),("1",14),("otherwise",6)],
      (55296,57344),0,1,1⟩, captured⟩

def number (lines : List String) (lhs rhs : String) : Option Nat := do
  let lead := "        " ++ lhs
  (← literalBetween (← uniqueLine lines lead) lead rhs).toNat?

def readChain (lines : List String) : Option (Nat × Nat) := do
  let line ← uniqueLine lines "        _69 = <FlatMap"
  let [_,args] := line.splitOn ">>(move _" | none
  let [a,rest] := args.splitOn ", move _" | none
  let [b,""] := rest.splitOn ") -> [return: bb43, unwind unreachable];" | none
  return (← a.toNat?, ← b.toNat?)

def readPull (source : List String) : Option Pull := do
  let one := rows (← Inventory.single.select source)
  let two := rows (← Inventory.product.select source)
  let row := rows (← selectUnique source Representatives.outgoingRowHeader)
  let lab := rows (← selectUnique source Representatives.outgoingLabelHeader)
  let sets := rows (← selectUnique source Representatives.intervalsHeader)
  let single ← number one "_59 = Nfa::outgoing_sets(copy _" ", copy _60) -> [return: bb34, unwind unreachable];"
  let left ← number two "_70 = Nfa::outgoing_sets(copy _" ", copy _71) -> [return: bb39, unwind unreachable];"
  let right ← number two "_75 = Nfa::outgoing_sets(copy _" ", copy _76) -> [return: bb42, unwind unreachable];"
  let key ← number one "_61 = &(((*_62).0: analysis::SubsetKey)." ": std::vec::Vec<usize>);"
  let first ← number two "_72 = &(((*_73).0: analysis::ProductKey)." ": std::vec::Vec<usize>);"
  let second ← number two "_77 = &(((*_78).0: analysis::ProductKey)." ": std::vec::Vec<usize>);"
  let transitions ← number row "_5 = &((*_6)." ": std::vec::Vec<nfa::Transition>);"
  let label ← number lab "_0 = &((*_2)." ": charset::CharSet);"
  let intervals ← number sets "_2 = &((*_1)." ": std::vec::Vec<charset::Interval>);"
  return ⟨⟨single,key⟩, ⟨left,first⟩, ⟨right,second⟩, ← readChain two, transitions,label,intervals⟩

def readPush (code : List String) : Option Push := do
  let lead := "        (((*_31).1: std::mem::ManuallyDrop<[u32; 2]>).0: [u32; 2]) = [const "
  let init ← literalBetween (← uniqueLine code lead) lead "_u32];"
  let [low, high] := init.splitOn "_u32, const " | none
  let lower ← number code "_20 = copy ((*_17)." ": u32);"
  let upper ← number code "_24 = copy ((*_17)." ": u32);"
  let increment ← number code "_25 = AddWithOverflow(copy _24, const " "_u32);"
  return ⟨← branchPairs code 8, ← branchPairs code 16,
    (← low.toNat?, ← high.toNat?), lower, upper, increment⟩

def candidate (mir : String) : Option Program := do
  let source := rows mir
  let pull ← readPull source
  let push ← readPush (rows (← selectUnique source Representatives.boundaryHeader))
  let lookup ← (SourceMatch.Artifact.select mir).bind SourceMatch.Renderer.decode
  return ⟨pull,push,lookup⟩

def Bound (mir : String) : Prop :=
  Inventory.check mir = true ∧
  Representatives.decodeOutgoing mir = some .mapLabels ∧
  Representatives.decode mir = some Representatives.canonical

instance (mir : String) : Decidable (Bound mir) := by unfold Bound; infer_instance

def decode (mir : String) : Option Program := do
  let p ← candidate mir
  if p = canonical ∧ Bound mir then some p else none

variable {mir : String} {p : Program}

theorem decode_iff : decode mir = some p ↔
    candidate mir = some p ∧ p = canonical ∧ Bound mir := by
  constructor
  · intro read
    obtain ⟨q,got,ok⟩ := Option.bind_eq_some_iff.mp read
    split at ok
    · cases ok; exact ⟨got,by assumption⟩
    · cases ok
  · rintro ⟨got,eq,ok⟩
    simp [decode,got,eq,ok]

/-- The row callback executes the transition-vector projection before
the iterator starts. The label field is reached only on a nonempty row. -/
def project (program : Pull) (s : State) : Option (List CheckedSet) := do
  guard (program.edgeField == 1)
  s.transitions.mapM fun e => do
    guard (program.labelField == 0)
    return e.label

def pullRows (program : Pull) (g : Nfa) : List Nat → Option (List CheckedSet)
  | [] => some []
  | id :: ids => do
    let row ← readState g.states id
    let here ← project program row
    return here ++ (← pullRows program g ids)

/-- A product projection selects the key and receiver independently. -/
def pullSide (program : Pull) (site : Operand) (left right : Nfa)
    (x y : List Nat) : Option (List CheckedSet) := do
  let receiver ← match site.receiver with
    | 2 => some left
    | 3 => some right
    | _ => none
  let keys ← match site.projection with
    | 0 => some x
    | 1 => some y
    | _ => none
  pullRows program receiver keys

def labels (p : Program) : (q : Query) → Key q → Option (List CheckedSet)
  | .single g, ids => do
    guard (p.pull.single.receiver == 1 && p.pull.single.projection == 0)
    pullRows p.pull g ids
  | .product _ left right, (x,y) => do
    let a ← pullSide p.pull p.pull.first left right x y
    let b ← pullSide p.pull p.pull.second left right x y
    match p.pull.chain with
    | (70,75) => return a ++ b
    | (75,70) => return b ++ a
    | _ => none

theorem project_exact (row : State) :
    project canonical.pull row = some (row.transitions.map Transition.label) := by
  cases row with
  | mk eps edges =>
    change edges.mapM (fun e => some e.label) = some (edges.map Transition.label)
    induction edges with
    | nil => rfl
    | cons x xs ih => simp [ih]

theorem rows_exact (g : Nfa) (ids : List Nat) :
    pullRows canonical.pull g ids = RustNfaOutgoing.outgoing g ids := by
  rw [← show Representatives.collectOutgoing .mapLabels g.states ids =
    RustNfaOutgoing.outgoing g ids from Representatives.outgoing_exact _ _ _]
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    cases h : readState g.states x with
    | none => simp [pullRows,Representatives.collectOutgoing,h]
    | some row => simp [pullRows,Representatives.collectOutgoing,h,project_exact,ih]

theorem labels_exact (ok : decode mir = some p) (q : Query) (key : Key q) :
    labels p q key = RustSearchExpand.outgoing q key := by
  obtain rfl := (decode_iff.mp ok).2.1
  cases q with
  | single g => exact rows_exact g key
  | product k a b =>
    obtain ⟨x,y⟩ := key
    change (do
      let first ← pullRows canonical.pull a x
      let second ← pullRows canonical.pull b y
      pure (first ++ second)) = RustNfaOutgoing.product a b x y
    rw [rows_exact]
    simp only [rows_exact,RustNfaOutgoing.product]

theorem row_admission {g : Nfa} (side : Side g) {ids : List Nat} {sets : List CheckedSet}
    (made : RustNfaOutgoing.outgoing g ids = some sets) :
    ∀ label ∈ sets, labelAdmitted label = true := by
  obtain ⟨rs,selected,rfl⟩ := Option.map_eq_some_iff.mp made
  intro label h
  obtain ⟨state,inRows,here⟩ := List.mem_flatMap.mp h
  obtain ⟨transition,member,rfl⟩ := List.mem_map.mp here
  obtain ⟨id,_,found⟩ := (RustNfaOutgoing.row_membership selected state).mp inRows
  exact side.wellFormed.labels state (List.mem_of_getElem? found) transition member

/-- Admission follows from the graph profiles even for an unsorted
subset or repeated state IDs. Out-of-range lookups cannot produce labels. -/
theorem admission {q : Query} (profile : Profile q) {key : Key q} {sets : List CheckedSet}
    (made : RustSearchExpand.outgoing q key = some sets) :
    ∀ label ∈ sets, labelAdmitted label = true := by
  cases q with
  | single g => exact row_admission profile made
  | product kind a b =>
    obtain ⟨xs,left,more⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨ys,right,last⟩ := Option.bind_eq_some_iff.mp more
    cases last
    intro label h
    exact (List.mem_append.mp h).elim (row_admission profile.1 left label)
      (row_admission profile.2 right label)

/-! `alphabet_boundaries` operates on a single growing Vec. The accumulator
below holds its reverse, including both initial Unicode cut points. -/

def endpoint (i : Interval) : Nat → Option Nat
  | 0 => some i.lo
  | 1 => some i.hi
  | _ => none

def ranges (push : Push) : List Interval → List Nat → Option (List Nat)
  | [], acc =>
    if branchTarget push.ranges "0" = some 4 then some acc else none
  | i :: rest, acc =>
    if branchTarget push.ranges "1" = some 14 then do
      let low ← endpoint i push.lower
      let acc := low :: acc
      let high ← endpoint i push.upper
      let upper := high + push.increment
      if upper < 2^32 then ranges push rest (upper :: acc) else none
    else none

def sets (p : Program) : List CheckedSet → List Nat → Option (List Nat)
  | [], acc =>
    if branchTarget p.push.sets "0" = some 8 then some acc else none
  | first :: rest, acc =>
    if branchTarget p.push.sets "1" = some 7 ∧ p.pull.intervalsField = 0 then do
      let more ← ranges p.push first.val acc
      sets p rest more
    else none

def raw (p : Program) (xs : List CheckedSet) : Option (List Nat) :=
  (sets p xs [p.push.initial.2,p.push.initial.1]).map List.reverse

def boundaries (p : Program) (xs : List CheckedSet) : Option (List Nat) := do
  let vector ← raw p xs
  let sorted := RustNfaRepresentatives.sortBoundaries vector
  return RustNormalization.dedupAdjacent (· == ·) sorted

def bounds (values : List Interval) : List Nat :=
  values.flatMap fun i => [i.lo,i.hi + 1]

/-- Non-wrapping success is equivalent to the checked addition test
for every reached upper endpoint. -/
theorem ranges_iff (values : List Interval) (acc result : List Nat) :
    ranges canonical.push values acc = some result ↔
      (∀ i ∈ values, i.hi + 1 < 2^32) ∧ result = (bounds values).reverse ++ acc := by
  induction values generalizing acc with
  | nil =>
    change some acc = some result ↔ _
    simp [bounds,eq_comm]
  | cons i rest ih =>
    rw [ranges]
    change (if i.hi + 1 < 2^32 then ranges canonical.push rest ((i.hi + 1) :: i.lo :: acc)
      else none) = some result ↔ _
    simp [ih,bounds,and_assoc]

theorem sets_iff (xs : List CheckedSet) (acc result : List Nat) :
    sets canonical xs acc = some result ↔
      (∀ s ∈ xs, ∀ i ∈ s.val, i.hi + 1 < 2^32) ∧
      result = (bounds (xs.map Subtype.val).flatten).reverse ++ acc := by
  induction xs generalizing acc with
  | nil =>
    change some acc = some result ↔ _
    simp [bounds,eq_comm]
  | cons s xs ih =>
    rw [sets]
    change (ranges canonical.push s.val acc).bind (sets canonical xs) = some result ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨a,first,rest⟩
      obtain ⟨safe,rfl⟩ := (ranges_iff _ _ _).mp first
      obtain ⟨other,rfl⟩ := (ih _).mp rest
      refine ⟨fun t h i m => (List.mem_cons.mp h).elim (fun eq => safe i (eq ▸ m))
        (fun mem => other t mem i m), by simp [bounds]⟩
    · rintro ⟨all,eq⟩
      refine ⟨_, (ranges_iff _ _ _).mpr ⟨all s (by simp),rfl⟩,
        (ih _).mpr ⟨fun t h => all t (List.mem_cons_of_mem s h),?_⟩⟩
      simpa [bounds] using eq

theorem raw_exact (xs : List CheckedSet) (valid : ∀ s ∈ xs, labelAdmitted s = true) :
    raw canonical xs = some (RustNfaRepresentatives.raw xs) := by
  have fit : ∀ s ∈ xs, ∀ i ∈ s.val, i.hi + 1 < 2^32 :=
    fun s h i mem => (RustNfaRepresentatives.endpoint_fits _ (valid s h) _ mem).2.2
  unfold raw
  rw [(sets_iff _ _ _).mpr ⟨fit,rfl⟩]
  simp only [Option.map_some,List.reverse_append,List.reverse_reverse]
  rfl

theorem boundaries_exact (xs : List CheckedSet) (valid : ∀ s ∈ xs, labelAdmitted s = true) :
    boundaries canonical xs = some (RustNfaRepresentatives.sortedBoundaries xs) := by
  rw [boundaries, raw_exact _ valid]
  rfl

/-- The filter_map under `representative_chars` converts a boundary to
a scalar once. The short-circuiting existential test runs the decoded
interval lookup on the same borrowed labels as the boundary generator. -/
def filterChars (lookup : Lookup) (xs : List CheckedSet) : List Nat → Option (List Scalar)
  | [] => some []
  | n :: ns =>
    match Representatives.scalar n with
    | none => filterChars lookup xs ns
    | some c => do
      let accept ← Representatives.hasLabel lookup c xs
      let more ← filterChars lookup xs ns
      return if accept then c :: more else more

theorem filter_exact (xs : List CheckedSet) (ns : List Nat) :
    ∃ chars, filterChars captured xs ns = some chars ∧
      chars.map Subtype.val = ns.filter fun n =>
        decide (IsScalar n) && xs.any (fun x => RustIntervals.containsRaw x.val n) := by
  induction ns with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons n ns ih =>
    obtain ⟨cs,run,map⟩ := ih
    by_cases h : IsScalar n
    · let c : Scalar := ⟨n,h⟩
      by_cases hit : xs.any (fun x => RustIntervals.containsRaw x.val n) = true
      · refine ⟨c :: cs,?_,?_⟩
        · simp [filterChars,Representatives.scalar,h,Representatives.hasLabel_exact,hit,run,c]
        · simp only [List.filter_cons,decide_eq_true h,Bool.true_and,hit,↓reduceIte,List.map_cons,map,c]
      · refine ⟨cs,?_,?_⟩
        · simp [filterChars,Representatives.scalar,h,Representatives.hasLabel_exact,hit,run]
        · simp only [List.filter_cons,decide_eq_true h,Bool.true_and,hit,Bool.false_eq_true,↓reduceIte,map]
    · exact ⟨cs,by simp [filterChars,Representatives.scalar,h,run],by simp [h,map]⟩

def enumerate (p : Program) (xs : List CheckedSet) : Option (List Scalar) := do
  let cuts ← boundaries p xs
  filterChars p.lookup xs cuts

theorem enumerate_exact (ok : decode mir = some p) (xs : List CheckedSet)
    (valid : ∀ s ∈ xs, labelAdmitted s = true) :
    enumerate p xs = some (RustSearchExpand.representatives xs) := by
  obtain rfl := (decode_iff.mp ok).2.1
  obtain ⟨cs,run,same⟩ := filter_exact xs (RustNfaRepresentatives.sortedBoundaries xs)
  have eq : cs = RustSearchExpand.representatives xs := by
    have injective : Function.Injective (fun l : List Scalar => l.map Subtype.val) :=
      List.map_injective_iff.mpr (fun _ _ h => Subtype.ext h)
    apply injective
    dsimp only
    rw [RustSearchExpand.representatives,List.map_map]
    exact same.trans (List.attach_map_subtype_val _).symm
  rw [enumerate,boundaries_exact _ valid,← eq]
  exact run

def letters (p : Program) (q : Query) (key : Key q) : Option (List Scalar) :=
  (labels p q key).bind (enumerate p)

theorem letters_exact (ok : decode mir = some p) {q : Query} (profile : Profile q) (key : Key q) :
    letters p q key = (RustSearchExpand.outgoing q key).map RustSearchExpand.representatives := by
  rw [letters,labels_exact ok]
  cases made : RustSearchExpand.outgoing q key with
  | none => rfl
  | some xs => exact enumerate_exact ok xs (admission profile made)

variable {g : Nfa}

def ownedExpand (p : Program) (frame : StorageFrames.Program) (edges : Checked.Expansion.Program)
    (profile : Profile (.single g)) (cap deadline : Nat) (clock : ObservationSupply)
    (id : Nat) (before : Ownership.Live g) : Option (RustSearchExpand.Result (.single g)) := do
  let node ← RustSearchStorage.nodeAt before.store id
  let chars ← letters p (.single g) node.key
  Ownership.expand frame edges profile cap id deadline clock chars before

theorem owned_expand_exact (ok : decode mir = some p) (frame : StorageFrames.Program)
    (edges : Checked.Expansion.Program) (profile : Profile (.single g))
    (cap deadline : Nat) (clock : ObservationSupply) :
    ownedExpand p frame edges profile cap deadline clock =
      Ownership.expandAt frame edges profile cap deadline clock := by
  funext id before
  unfold ownedExpand Ownership.expandAt
  cases RustSearchStorage.nodeAt before.store id with
  | none => rfl
  | some node =>
    simp only [Bind.bind,Option.bind_some,letters_exact ok profile]
    cases RustSearchExpand.outgoing (.single g) node.key <;> rfl

def owned (p : Program) (frame : StorageFrames.Program) (image : Checked.Image)
    (profile : Profile (.single g)) (cap deadline : Nat) (clock : ObservationSupply) :
    Option (RustSearchDriver.Report (.single g)) :=
  (Checked.readSeed image profile).bind
    (Checked.loop (Checked.readHead image deadline clock)
      (ownedExpand p frame image.edges profile cap deadline clock) (max 1 cap))

theorem owned_exact (ok : decode mir = some p) (frame : StorageFrames.Program)
    (image : Checked.Image) (profile : Profile (.single g)) (cap deadline : Nat)
    (clock : ObservationSupply) :
    owned p frame image profile cap deadline clock =
      Ownership.execute frame image profile cap deadline clock := by
  rw [owned,owned_expand_exact ok]
  rfl

/-! The worker receives a strictly increasing sequence, independent of
duplicate labels, their order, and the identity of their originating rows.
The exact raw buffer length can still differ between such executions. -/

theorem same_support {xs ys : List CheckedSet}
    (same : ∀ s, s ∈ xs ↔ s ∈ ys) :
    RustSearchExpand.representatives xs = RustSearchExpand.representatives ys := by
  have lists : ∀ v, v ∈ xs.map Subtype.val ↔ v ∈ ys.map Subtype.val := by
    intro v
    simp only [List.mem_map,same]
  have flat : ∀ i, i ∈ (xs.map Subtype.val).flatten ↔ i ∈ (ys.map Subtype.val).flatten := by
    intro i
    simp only [List.mem_flatten,lists]
  have shared : ∀ n, n ∈ RustNfaRepresentatives.representatives xs ↔
      n ∈ RustNfaRepresentatives.representatives ys := by
    intro n
    rw [RustNfaRepresentatives.representatives_exact,RustNfaRepresentatives.representatives_exact]
    simp only [RustIntervals.representatives,Finset.mem_filter,RustIntervals.boundaries,
      List.mem_toFinset,RustIntervals.rawBoundaries,List.mem_cons,List.mem_flatMap,
      List.any_eq_true,flat,lists]
  obtain ⟨left,nl⟩ := RustNfaRepresentatives.representatives_sorted_nodup xs
  obtain ⟨right,nr⟩ := RustNfaRepresentatives.representatives_sorted_nodup ys
  have eq := List.Perm.eq_of_pairwise (fun _ _ _ _ le ge => Nat.le_antisymm le ge)
    (left.imp Nat.le_of_lt) (right.imp Nat.le_of_lt)
    ((List.perm_ext_iff_of_nodup nl nr).mpr shared)
  have injective : Function.Injective (fun cs : List Scalar => cs.map Subtype.val) :=
    List.map_injective_iff.mpr (fun _ _ h => Subtype.ext h)
  apply injective
  dsimp only
  rw [RustSearchExpand.representatives,RustSearchExpand.representatives,List.map_map,List.map_map]
  exact (List.attach_map_subtype_val _).trans (eq.trans (List.attach_map_subtype_val _).symm)

theorem history_independent (ok : decode mir = some p) {q r : Query}
    (one : Profile q) (two : Profile r) {a : Key q} {b : Key r}
    {xs ys : List CheckedSet} (left : labels p q a = some xs) (right : labels p r b = some ys)
    (same : ∀ s, s ∈ xs ↔ s ∈ ys) :
    letters p q a = letters p r b := by
  rw [letters_exact ok one,letters_exact ok two,
      ← labels_exact ok q a,← labels_exact ok r b,left,right]
  exact congrArg some (same_support same)

/-- A decoded expansion covers every live successor with a scalar no
later in shortlex. A skipped scalar can otherwise reach only the dead key. -/
theorem ordered_cover (ok : decode mir = some p) {q : Query} (profile : Profile q)
    (key : Key q) (valid : Valid q key) :
    ∃ chars, letters p q key = some chars ∧ chars.Pairwise (fun a b => a.val < b.val) ∧
      ∀ stem c, (∃ earlier ∈ chars, RustSearchOrder.Shortlex (stem ++ [earlier]) (stem ++ [c]) ∧
        RustSearchMachine.step q profile key earlier = RustSearchMachine.step q profile key c) ∨
        RustSearchMachine.step q profile key c = some (RustSearchMachine.dead q) := by
  obtain ⟨xs,got⟩ := RustSearchExpand.outgoing_total q key valid
  exact ⟨RustSearchExpand.representatives xs, by rw [letters_exact ok profile,got]; rfl,
    RustSearchOrder.representatives_order xs,
    RustSearchOrder.representative_not_later profile key valid xs got⟩

/-- Measured vectors at three points in one expansion. The first number
counts the borrowed references, including repeated labels, the second
counts u32 cells before deduplication and the third counts emitted chars. -/
structure Counts where
  references : Nat
  cuts : Nat
  chars : Nat
  deriving DecidableEq, Repr

def observed (p : Program) (q : Query) (key : Key q) : Option Counts := do
  let xs ← labels p q key
  let values ← raw p xs
  let sorted := RustNfaRepresentatives.sortBoundaries values
  let filtered := RustNormalization.dedupAdjacent (· == ·) sorted
  let cs ← filterChars p.lookup xs filtered
  return ⟨xs.length,values.length,cs.length⟩

theorem raw_size (xs : List CheckedSet) :
    (RustNfaRepresentatives.raw xs).length = 2 + 2 * RustNfaOutgoing.intervals xs := by
  have count (ranges : List Interval) : (bounds ranges).length = 2 * ranges.length := by
    unfold bounds
    induction ranges with
    | nil => rfl
    | cons i tail ih => simp [ih]; omega
  have total : (xs.map Subtype.val).flatten.length = RustNfaOutgoing.intervals xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [RustNfaOutgoing.intervals] at ih ⊢
  change (0xD800 :: 0xE000 :: bounds (xs.map Subtype.val).flatten).length = _
  rw [List.length_cons,List.length_cons,count,total]
  omega

theorem observed_exact (ok : decode mir = some p) {q : Query} (profile : Profile q)
    {key : Key q} {xs : List CheckedSet} (got : RustSearchExpand.outgoing q key = some xs) :
    observed p q key = some ⟨xs.length,2 + 2 * RustNfaOutgoing.intervals xs,
      (RustSearchExpand.representatives xs).length⟩ := by
  have valid := admission profile got
  have emit := enumerate_exact ok xs valid
  have selected := (labels_exact ok q key).trans got
  obtain rfl := (decode_iff.mp ok).2.1
  rw [enumerate,boundaries_exact xs valid] at emit
  change filterChars captured xs (RustNfaRepresentatives.sortedBoundaries xs) = _ at emit
  unfold observed
  simp only [selected,Bind.bind,Option.bind_some,raw_exact xs valid,raw_size]
  change (filterChars captured xs (RustNfaRepresentatives.sortedBoundaries xs)).bind _ = _
  rw [emit]
  rfl

open Resource.LiveStorage

theorem capacity (ok : decode mir = some p) {q : Query} (profile : Profile q)
    (key : Key q) (valid : Valid q key) :
    ∃ m, observed p q key = some m ∧ m.references ≤ labelCeiling q ∧
      m.chars ≤ m.cuts ∧ m.cuts ≤ RustSearchResources.fanout q := by
  obtain ⟨xs,got⟩ := RustSearchExpand.outgoing_total q key valid
  exact ⟨_, observed_exact ok profile got,label_count_bound q key xs valid got,
    RustSearchExpand.length_bound xs,RustSearchResources.outgoing_bound q key xs valid got⟩

def payload (policy : Policy) {q : Query} (owners : Owners q) (cap : Nat)
    (store : RustSearchStorage.Store q) (m : Counts) : Nat :=
  retained policy owners + storePayload policy cap store +
    (stepWorkspace policy q + 2 * keyCeiling policy q +
      policy.vector.resizing policy.layout.labelRef m.references +
      policy.vector.resizing policy.layout.scalar m.cuts +
      policy.vector.resizing policy.layout.scalar m.chars)

/-- This bound uses the lengths generated by the decoded iteration.
It covers the vector relocation policy from LiveStorage, under the same
store invariant. Physical allocation and clock acquisition remain external. -/
theorem payload_bound (ok : decode mir = some p) {q : Query} (profile : Profile q)
    (policy : Policy) (owners : Owners q) (cap : Nat) (store : RustSearchStorage.Store q)
    {pending : Option (Key q)}
    (wf : RustSearchStorage.StoreWF (RustSearchStorage.forCap cap) store pending)
    {key : Key q} (valid : Valid q key) {m : Counts} (run : observed p q key = some m) :
    payload policy owners cap store m ≤ peakPayload policy owners cap := by
  obtain ⟨xs,got⟩ := RustSearchExpand.outgoing_total q key valid
  cases run.symm.trans (observed_exact ok profile got)
  exact expansion_payload_sound policy owners cap store wf valid got

/-! Reordering and duplicating state IDs also preserves the representative
sequence. This statement allows malformed input on both sides. It compares
the optional result and therefore also covers equal histories of bad IDs. -/

def InArena (g : Nfa) (ids : List Nat) : Prop := ∀ id ∈ ids, id < g.states.length

def Addressable : (q : Query) → Key q → Prop
  | .single g, ids => InArena g ids
  | .product _ left right, (a,b) => InArena left a ∧ InArena right b

def SameIds (xs ys : List Nat) : Prop := ∀ id, id ∈ xs ↔ id ∈ ys

def SameRows : (q : Query) → Key q → Key q → Prop
  | .single _, xs, ys => SameIds xs ys
  | .product .., (xs,ys), (us,vs) => SameIds xs us ∧ SameIds ys vs

theorem selected_iff (g : Nfa) (ids : List Nat) :
    (∃ xs, RustNfaOutgoing.outgoing g ids = some xs) ↔ InArena g ids := by
  constructor
  · rintro ⟨xs,h⟩ id mem
    rw [← rows_exact] at h
    induction ids generalizing xs with
    | nil => cases mem
    | cons i rest ih =>
      obtain ⟨row,hit,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp h
      rcases List.mem_cons.mp mem with rfl | later
      · exact (List.getElem?_eq_some_iff.mp hit).choose
      · exact ih _ tail later
  · intro inside
    have found : ∃ rs, RustNfaOutgoing.selectedRows g.states ids = some rs := by
      induction ids with
      | nil => exact ⟨[],rfl⟩
      | cons id rest ih =>
        obtain ⟨rs,tail⟩ := ih (fun i h => inside i (List.mem_cons_of_mem id h))
        have hit : readState g.states id = some (g.states[id]'(inside id (by simp))) :=
          List.getElem?_eq_getElem _
        exact ⟨_, by rw [RustNfaOutgoing.selectedRows,hit]; simp only [Bind.bind,Option.bind_some,tail]; rfl⟩
    obtain ⟨rs,h⟩ := found
    exact ⟨_,by rw [RustNfaOutgoing.outgoing,h]; rfl⟩

theorem outgoing_iff (q : Query) (key : Key q) :
    (∃ xs, RustSearchExpand.outgoing q key = some xs) ↔ Addressable q key := by
  cases q with
  | single g => exact selected_iff g key
  | product k a b =>
    obtain ⟨x,y⟩ := key
    constructor
    · rintro ⟨xs,h⟩
      obtain ⟨u,left,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v,right,_⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨(selected_iff a x).mp ⟨u,left⟩,(selected_iff b y).mp ⟨v,right⟩⟩
    · rintro ⟨one,two⟩
      obtain ⟨u,left⟩ := (selected_iff a x).mpr one
      obtain ⟨v,right⟩ := (selected_iff b y).mpr two
      exact ⟨_,RustNfaOutgoing.product_order a b x y u v left right⟩

theorem letters_defined (ok : decode mir = some p) {q : Query} (profile : Profile q)
    (key : Key q) : (∃ cs, letters p q key = some cs) ↔ Addressable q key := by
  rw [letters_exact ok profile, ← outgoing_iff]
  cases RustSearchExpand.outgoing q key <;> simp

theorem same_ids (g : Nfa) {ids ids' : List Nat} (same : SameIds ids ids')
    {xs ys : List CheckedSet} (left : RustNfaOutgoing.outgoing g ids = some xs)
    (right : RustNfaOutgoing.outgoing g ids' = some ys) (v : CheckedSet) :
    v ∈ xs ↔ v ∈ ys := by
  obtain ⟨u,one,rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨w,two,rfl⟩ := Option.map_eq_some_iff.mp right
  have agree : ∀ r, r ∈ u ↔ r ∈ w := by
    intro row
    unfold SameIds at same
    rw [RustNfaOutgoing.row_membership one,RustNfaOutgoing.row_membership two]
    simp only [same]
  simp only [RustNfaOutgoing.labels,List.mem_flatMap,agree]

theorem same_rows {q : Query} {a b : Key q} (same : SameRows q a b)
    {xs ys : List CheckedSet} (left : RustSearchExpand.outgoing q a = some xs)
    (right : RustSearchExpand.outgoing q b = some ys) (v : CheckedSet) :
    v ∈ xs ↔ v ∈ ys := by
  cases q with
  | single g => exact same_ids g same left right v
  | product k g h =>
    obtain ⟨x,y⟩ := a
    obtain ⟨u,w⟩ := b
    obtain ⟨one,two⟩ := same
    obtain ⟨_,lx,t⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨_,ly,e⟩ := Option.bind_eq_some_iff.mp t
    obtain ⟨_,ru,t⟩ := Option.bind_eq_some_iff.mp right
    obtain ⟨_,rw,e'⟩ := Option.bind_eq_some_iff.mp t
    cases e
    cases e'
    simp only [List.mem_append, same_ids g one lx ru, same_ids h two ly rw]

theorem same_arena {q : Query} {a b : Key q} (same : SameRows q a b) :
    Addressable q a ↔ Addressable q b := by
  cases q with
  | single g =>
    change SameIds a b at same
    unfold SameIds at same
    simp only [Addressable,InArena,same]
  | product k g h =>
    obtain ⟨x,y⟩ := a
    obtain ⟨u,w⟩ := b
    obtain ⟨one,two⟩ := same
    unfold SameIds at one two
    simp only [Addressable,InArena,one,two]

theorem reorder_ids (ok : decode mir = some p) {q : Query} (profile : Profile q)
    {a b : Key q} (same : SameRows q a b) : letters p q a = letters p q b := by
  rw [letters_exact ok profile,letters_exact ok profile]
  have defined := (outgoing_iff q a).trans ((same_arena same).trans (outgoing_iff q b).symm)
  cases left : RustSearchExpand.outgoing q a <;>
    cases right : RustSearchExpand.outgoing q b
  · rfl
  · simp [left,right] at defined
  · simp [left,right] at defined
  · exact congrArg some (same_support (same_rows same left right))

end RegexRel.SourceMatch.Trust.Outgoing
