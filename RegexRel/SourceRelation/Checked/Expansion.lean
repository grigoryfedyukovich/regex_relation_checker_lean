module

public import RegexRel.SourceRelation.SourceBridgeSearch

/-! The forward workers' expansion regions. Decoding recognizes operands,
call return edges, normal drops and switch destinations. Execution uses the
models of NFA stepping and outgoing sets on prepared graphs, representative
enumeration, elapsed comparisons, collection operations and normal drops.
The clock input accounts for deadline observations. Timing-only reads in
report and witness services belong to the enclosing worker's contract. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Expansion

open SourceMatch.Artifact (rows)
open RustSearchMachine RustSearchStorage RustSearchInit
open RustSearchExpand (ObservationSupply Result)
open RustSearchSuccessor (Attempt)
open SourceBridgeSearch (Comparison Next)

structure Edges where
  iterator : Nat × Nat
  deadline : Comparison
  deadlineTargets : Nat × Nat
  increment : Nat
  deriving DecidableEq

structure SingleInsertion where
  inserted : Nat × Nat
  compare : Comparison
  capacity : Nat × Nat
  deriving DecidableEq

structure Program where
  singleEdges : Edges
  productEdges : Edges
  singleInsertion : SingleInsertion
  productInsertion : SourceBridgeSearch.Program
  deriving DecidableEq

def canonical : Program :=
  ⟨⟨(43, 42), .ge, (48, 46), 1⟩, ⟨(52, 51), .ge, (57, 55), 1⟩,
    ⟨(56, 55), .ge, (61, 58)⟩, SourceBridgeSearch.canonical⟩

def singleWorker : Pin.Body := Pin.analysisBodies[11]'(by decide)

def blockText (body : List String) (id : Nat) : Option String :=
  (Pin.Block.mk id "").select body

def numberedBlocks (body : List String) (count : Nat) : Bool :=
  body.filter (·.startsWith "    bb") ==
    (List.range count).map (fun id => (Pin.Block.mk id "").marker)

def matchBlocks (body : List String) (blocks : List Pin.Block) : Bool :=
  blocks.all (fun block => block.select body == some block.body)

def singleCalls : List Pin.Block := [
  ⟨31, r###"        _63 = &_8;
        _62 = <Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index(move _63, copy _23) -> [return: bb32, unwind unreachable];
"###⟩,
  ⟨32, r###"        _61 = &(((*_62).0: analysis::SubsetKey).0: std::vec::Vec<usize>);
        _60 = <Vec<usize> as Deref>::deref(copy _61) -> [return: bb33, unwind unreachable];
"###⟩,
  ⟨33, r###"        _59 = Nfa::outgoing_sets(copy _1, copy _60) -> [return: bb34, unwind unreachable];
"###⟩,
  ⟨34, r###"        _58 = <FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> as Iterator>::collect::<Vec<&CharSet>>(move _59) -> [return: bb35, unwind unreachable];
"###⟩,
  ⟨35, r###"        _66 = &_58;
        _65 = <Vec<&CharSet> as Deref>::deref(copy _66) -> [return: bb36, unwind unreachable];
"###⟩,
  ⟨36, r###"        _64 = representative_chars::<&CharSet>(copy _65) -> [return: bb37, unwind unreachable];
"###⟩,
  ⟨37, r###"        _67 = <Vec<char> as IntoIterator>::into_iter(copy _64) -> [return: bb38, unwind unreachable];
"###⟩,
  ⟨38, r###"        _68 = move _67;
        goto -> bb39;
"###⟩,
  ⟨39, r###"        _70 = &mut _68;
        _69 = <std::vec::IntoIter<char> as Iterator>::next(copy _70) -> [return: bb40, unwind unreachable];
"###⟩,
  ⟨41, r###"        unreachable;
"###⟩,
  ⟨42, r###"        _72 = copy ((_69 as Some).0: char);
        _76 = &_3;
        _75 = Instant::elapsed(move _76) -> [return: bb44, unwind unreachable];
"###⟩,
  ⟨43, r###"        drop(_68) -> [return: bb64, unwind unreachable];
"###⟩,
  ⟨46, r###"        _78 = BackendStatus::Timeout;
        _80 = &_8;
        _79 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _80) -> [return: bb47, unwind unreachable];
"###⟩,
  ⟨47, r###"        _81 = copy _19;
        _0 = analysis::stopped_result(move _78, move _79, move _81, copy _3) -> [return: bb70, unwind unreachable];
"###⟩,
  ⟨49, r###"        _19 = move (_82.0: usize);
        _88 = &_8;
        _87 = <Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index(move _88, copy _23) -> [return: bb50, unwind unreachable];
"###⟩,
  ⟨50, r###"        _86 = &(((*_87).0: analysis::SubsetKey).0: std::vec::Vec<usize>);
        _85 = <Vec<usize> as Deref>::deref(copy _86) -> [return: bb51, unwind unreachable];
"###⟩,
  ⟨51, r###"        _84 = Nfa::step(copy _1, copy _85, copy _72) -> [return: bb52, unwind unreachable];
"###⟩,
  ⟨52, r###"        _83 = SubsetKey(move _84);
        _90 = &mut _14;
        _92 = &_83;
        _91 = <SubsetKey as Clone>::clone(move _92) -> [return: bb53, unwind unreachable];
"###⟩,
  ⟨53, r###"        _89 = HashSet::<SubsetKey>::insert(move _90, move _91) -> [return: bb54, unwind unreachable];
"###⟩,
  ⟨55, r###"        _95 = &_8;
        _94 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _95) -> [return: bb57, unwind unreachable];
"###⟩,
  ⟨56, r###"        drop(_83) -> [return: bb39, unwind unreachable];
"###⟩,
  ⟨58, r###"        _97 = BackendStatus::StateLimit;
        _99 = &_8;
        _98 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _99) -> [return: bb59, unwind unreachable];
"###⟩,
  ⟨59, r###"        _100 = copy _19;
        _0 = analysis::stopped_result(move _97, move _98, move _100, copy _3) -> [return: bb60, unwind unreachable];
"###⟩,
  ⟨60, r###"        drop(_83) -> [return: bb70, unwind unreachable];
"###⟩,
  ⟨61, r###"        _102 = &_8;
        _101 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _102) -> [return: bb62, unwind unreachable];
"###⟩,
  ⟨62, r###"        _104 = &mut _8;
        _106 = move _83;
        _108 = (copy _23, copy _72);
        _107 = std::option::Option::<(usize, char)>::Some(move _108);
        _105 = analysis::SearchNode::<SubsetKey> { key: move _106, parent: move _107 };
        _103 = Vec::<analysis::SearchNode<SubsetKey>>::push(move _104, move _105) -> [return: bb63, unwind unreachable];
"###⟩,
  ⟨63, r###"        _110 = &mut _17;
        _109 = VecDeque::<usize>::push_back(move _110, copy _101) -> [return: bb39, unwind unreachable];
"###⟩,
  ⟨64, r###"        drop(_58) -> [return: bb10, unwind unreachable];
"###⟩,
  ⟨70, r###"        drop(_68) -> [return: bb71, unwind unreachable];
"###⟩,
  ⟨71, r###"        drop(_58) -> [return: bb72, unwind unreachable];
"###⟩,
  ⟨72, r###"        drop(_17) -> [return: bb73, unwind unreachable];
"###⟩,
  ⟨73, r###"        drop(_14) -> [return: bb74, unwind unreachable];
"###⟩,
  ⟨74, r###"        drop(_8) -> [return: bb75, unwind unreachable];
"###⟩,
  ⟨75, r###"        return;
"###⟩
]


def productCalls : List Pin.Block := [
  ⟨36, r###"        _74 = &_11;
        _73 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _74, copy _26) -> [return: bb37, unwind unreachable];
"###⟩,
  ⟨37, r###"        _72 = &(((*_73).0: analysis::ProductKey).0: std::vec::Vec<usize>);
        _71 = <Vec<usize> as Deref>::deref(copy _72) -> [return: bb38, unwind unreachable];
"###⟩,
  ⟨38, r###"        _70 = Nfa::outgoing_sets(copy _2, copy _71) -> [return: bb39, unwind unreachable];
"###⟩,
  ⟨39, r###"        _79 = &_11;
        _78 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _79, copy _26) -> [return: bb40, unwind unreachable];
"###⟩,
  ⟨40, r###"        _77 = &(((*_78).0: analysis::ProductKey).1: std::vec::Vec<usize>);
        _76 = <Vec<usize> as Deref>::deref(copy _77) -> [return: bb41, unwind unreachable];
"###⟩,
  ⟨41, r###"        _75 = Nfa::outgoing_sets(copy _3, copy _76) -> [return: bb42, unwind unreachable];
"###⟩,
  ⟨42, r###"        _69 = <FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> as Iterator>::chain::<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>>(move _70, move _75) -> [return: bb43, unwind unreachable];
"###⟩,
  ⟨43, r###"        _68 = <std::iter::Chain<FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>, FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>> as Iterator>::collect::<Vec<&CharSet>>(move _69) -> [return: bb44, unwind unreachable];
"###⟩,
  ⟨44, r###"        _82 = &_68;
        _81 = <Vec<&CharSet> as Deref>::deref(copy _82) -> [return: bb45, unwind unreachable];
"###⟩,
  ⟨45, r###"        _80 = representative_chars::<&CharSet>(copy _81) -> [return: bb46, unwind unreachable];
"###⟩,
  ⟨46, r###"        _83 = <Vec<char> as IntoIterator>::into_iter(copy _80) -> [return: bb47, unwind unreachable];
"###⟩,
  ⟨47, r###"        _84 = move _83;
        goto -> bb48;
"###⟩,
  ⟨48, r###"        _86 = &mut _84;
        _85 = <std::vec::IntoIter<char> as Iterator>::next(copy _86) -> [return: bb49, unwind unreachable];
"###⟩,
  ⟨50, r###"        unreachable;
"###⟩,
  ⟨51, r###"        _88 = copy ((_85 as Some).0: char);
        _92 = &_5;
        _91 = Instant::elapsed(move _92) -> [return: bb53, unwind unreachable];
"###⟩,
  ⟨52, r###"        drop(_84) -> [return: bb76, unwind unreachable];
"###⟩,
  ⟨55, r###"        _94 = BackendStatus::Timeout;
        _96 = &_11;
        _95 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _96) -> [return: bb56, unwind unreachable];
"###⟩,
  ⟨56, r###"        _97 = copy _22;
        _0 = analysis::stopped_result(move _94, move _95, move _97, copy _5) -> [return: bb82, unwind unreachable];
"###⟩,
  ⟨58, r###"        _22 = move (_98.0: usize);
        _104 = &_11;
        _103 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _104, copy _26) -> [return: bb59, unwind unreachable];
"###⟩,
  ⟨59, r###"        _102 = &(((*_103).0: analysis::ProductKey).0: std::vec::Vec<usize>);
        _101 = <Vec<usize> as Deref>::deref(copy _102) -> [return: bb60, unwind unreachable];
"###⟩,
  ⟨60, r###"        _100 = Nfa::step(copy _2, copy _101, copy _88) -> [return: bb61, unwind unreachable];
"###⟩,
  ⟨61, r###"        _109 = &_11;
        _108 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _109, copy _26) -> [return: bb62, unwind unreachable];
"###⟩,
  ⟨62, r###"        _107 = &(((*_108).0: analysis::ProductKey).1: std::vec::Vec<usize>);
        _106 = <Vec<usize> as Deref>::deref(copy _107) -> [return: bb63, unwind unreachable];
"###⟩,
  ⟨63, r###"        _105 = Nfa::step(copy _3, copy _106, copy _88) -> [return: bb64, unwind unreachable];
"###⟩,
  ⟨64, r###"        _99 = analysis::ProductKey { left: move _100, right: move _105 };
        _111 = &mut _17;
        _113 = &_99;
        _112 = <analysis::ProductKey as Clone>::clone(move _113) -> [return: bb65, unwind unreachable];
"###⟩,
  ⟨65, r###"        _110 = HashSet::<analysis::ProductKey>::insert(move _111, move _112) -> [return: bb66, unwind unreachable];
"###⟩,
  ⟨67, r###"        _116 = &_11;
        _115 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _116) -> [return: bb69, unwind unreachable];
"###⟩,
  ⟨68, r###"        drop(_99) -> [return: bb48, unwind unreachable];
"###⟩,
  ⟨70, r###"        _118 = BackendStatus::StateLimit;
        _120 = &_11;
        _119 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _120) -> [return: bb71, unwind unreachable];
"###⟩,
  ⟨71, r###"        _121 = copy _22;
        _0 = analysis::stopped_result(move _118, move _119, move _121, copy _5) -> [return: bb72, unwind unreachable];
"###⟩,
  ⟨72, r###"        drop(_99) -> [return: bb82, unwind unreachable];
"###⟩,
  ⟨73, r###"        _123 = &_11;
        _122 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _123) -> [return: bb74, unwind unreachable];
"###⟩,
  ⟨74, r###"        _125 = &mut _11;
        _127 = move _99;
        _129 = (copy _26, copy _88);
        _128 = std::option::Option::<(usize, char)>::Some(move _129);
        _126 = analysis::SearchNode::<analysis::ProductKey> { key: move _127, parent: move _128 };
        _124 = Vec::<analysis::SearchNode<analysis::ProductKey>>::push(move _125, move _126) -> [return: bb75, unwind unreachable];
"###⟩,
  ⟨75, r###"        _131 = &mut _20;
        _130 = VecDeque::<usize>::push_back(move _131, copy _122) -> [return: bb48, unwind unreachable];
"###⟩,
  ⟨76, r###"        drop(_68) -> [return: bb11, unwind unreachable];
"###⟩,
  ⟨82, r###"        drop(_84) -> [return: bb83, unwind unreachable];
"###⟩,
  ⟨83, r###"        drop(_68) -> [return: bb84, unwind unreachable];
"###⟩,
  ⟨84, r###"        drop(_20) -> [return: bb85, unwind unreachable];
"###⟩,
  ⟨85, r###"        drop(_17) -> [return: bb86, unwind unreachable];
"###⟩,
  ⟨86, r###"        drop(_11) -> [return: bb87, unwind unreachable];
"###⟩,
  ⟨87, r###"        return;
"###⟩
]


def decodeComparison (text ge gt : String) : Option Comparison :=
  if text == ge then some .ge else if text == gt then some .gt else none

def decodeSingleEdges (body : List String) : Option Edges := do
  let iterator ← blockText body 40
  if iterator != r###"        _71 = discriminant(_69);
        switchInt(move _71) -> [0: bb43, 1: bb42, otherwise: bb41];
"### then none else
  let cmp ← blockText body 44
  let deadline ← decodeComparison cmp r###"        _74 = &_75;
        _77 = &_4;
        _73 = <Duration as PartialOrd>::ge(move _74, move _77) -> [return: bb45, unwind unreachable];
"### (r###"        _74 = &_75;
        _77 = &_4;
        _73 = <Duration as PartialOrd>::ge(move _74, move _77) -> [return: bb45, unwind unreachable];
"###.replace "::ge(" "::gt(")
  let branch ← blockText body 45
  if branch != r###"        switchInt(move _73) -> [0: bb48, otherwise: bb46];
"### then none else
  let add ← blockText body 48
  if add != r###"        _82 = AddWithOverflow(copy _19, const 1_usize);
        assert(!move (_82.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _19, const 1_usize) -> [success: bb49, unwind unreachable];
"### then none else
  pure ⟨(43, 42), deadline, (48, 46), 1⟩

def decodeSingleInsertion (body : List String) : Option SingleInsertion := do
  let inserted ← blockText body 54
  if inserted != r###"        switchInt(move _89) -> [0: bb56, otherwise: bb55];
"### then none else
  let cap ← blockText body 57
  let cmp ← decodeComparison cap r###"        _96 = copy ((*_2).1: usize);
        _93 = Ge(move _94, move _96);
        switchInt(move _93) -> [0: bb61, otherwise: bb58];
"### (r###"        _96 = copy ((*_2).1: usize);
        _93 = Ge(move _94, move _96);
        switchInt(move _93) -> [0: bb61, otherwise: bb58];
"###.replace "Ge(" "Gt(")
  pure ⟨(56, 55), cmp, (61, 58)⟩

def decodeProductEdges (body : List String) : Option Edges := do
  let iterator ← blockText body 49
  if iterator != r###"        _87 = discriminant(_85);
        switchInt(move _87) -> [0: bb52, 1: bb51, otherwise: bb50];
"### then none else
  let cmp ← blockText body 53
  let deadline ← decodeComparison cmp r###"        _90 = &_91;
        _93 = &_6;
        _89 = <Duration as PartialOrd>::ge(move _90, move _93) -> [return: bb54, unwind unreachable];
"### (r###"        _90 = &_91;
        _93 = &_6;
        _89 = <Duration as PartialOrd>::ge(move _90, move _93) -> [return: bb54, unwind unreachable];
"###.replace "::ge(" "::gt(")
  let branch ← blockText body 54
  if branch != r###"        switchInt(move _89) -> [0: bb57, otherwise: bb55];
"### then none else
  let add ← blockText body 57
  if add != r###"        _98 = AddWithOverflow(copy _22, const 1_usize);
        assert(!move (_98.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _22, const 1_usize) -> [success: bb58, unwind unreachable];
"### then none else
  pure ⟨(52, 51), deadline, (57, 55), 1⟩

/-- Select the two actual loop bodies and recognize the reached expansion
operations. Tightening the deadline or cap comparator is decoded with its
own semantics. Changes to operands or landing edges reject this slice. -/
def decode (mir : String) : Option Program := do
  let source := rows mir
  let single ← singleWorker.select source
  let product ← SourceBridgeSearch.worker.select source
  let unaryBody := rows single
  let productBody := rows product
  if !(numberedBlocks unaryBody 78 && numberedBlocks productBody 90 &&
      matchBlocks unaryBody singleCalls && matchBlocks productBody productCalls) then none else
  let unary ← decodeSingleEdges unaryBody
  let binary ← decodeProductEdges productBody
  let unaryInsert ← decodeSingleInsertion unaryBody
  let insert ← blockText productBody 66
  let cap ← blockText productBody 69
  let binaryInsert ← SourceBridgeSearch.decodeBranches insert cap
  pure ⟨unary, binary, unaryInsert, binaryInsert⟩

def Program.edges (p : Program) : Query → Edges
  | .single _ => p.singleEdges
  | .product .. => p.productEdges

def Edges.iteratorTarget (p : Edges) (more : Bool) : Nat :=
  if more then p.iterator.2 else p.iterator.1

def Edges.deadlineTarget (p : Edges) (elapsed deadline : Nat) : Nat :=
  if p.deadline.test elapsed deadline then p.deadlineTargets.2 else p.deadlineTargets.1

/-- The two iterator paths end at the enclosing FIFO loop or at the elapsed
observation, respectively. The remaining Option discriminant is unreachable. -/
def iteratorContinues (query : Query) (target : Nat) : Option Bool :=
  match query with
  | .single _ => if target == 43 then some false else if target == 42 then some true else none
  | .product .. => if target == 52 then some false else if target == 51 then some true else none

def deadlineStops (query : Query) (target : Nat) : Option Bool :=
  match query with
  | .single _ => if target == 48 then some false else if target == 46 then some true else none
  | .product .. => if target == 57 then some false else if target == 55 then some true else none

def SingleInsertion.execute (p : SingleInsertion) (fresh : Bool) (count cap : Nat) : Option Next :=
  match (if fresh then p.inserted.2 else p.inserted.1) with
  | 56 => some .duplicate
  | 55 =>
    match (if p.compare.test count cap then p.capacity.2 else p.capacity.1) with
    | 58 => some .refused
    | 61 => some .append
    | _ => none
  | _ => none

def Program.insertedBranch (p : Program) (query : Query) (fresh : Bool)
    (count cap : Nat) : Option Next :=
  match query with
  | .single _ => p.singleInsertion.execute fresh count cap
  | .product .. => p.productInsertion.execute fresh count cap

/-- Normal return of cloning the key into the set. Keep the original key
available for the moved field of a new predecessor cell. -/
def insertClone {query : Query} (store : Store query) (key : Key query) : Bool × Store query :=
  if visitedLookup store key then (false, store)
  else (true, {store with visited := store.visited ++ [key]})

/-- The checked add has a normal successor when the sum fits the machine
word. The abstract interpreter uses natural counters. A finite word bound
can be supplied to check the assertion before taking the success edge. -/
def generatedNext (wordLimit : Option Nat) (count increment : Nat) : Option Nat :=
  let sum := count + increment
  match wordLimit with
  | none => some sum
  | some bound => if sum ≤ bound then some sum else none

theorem generatedNext_fits (count bound : Nat) (room : count < bound) :
    generatedNext (some bound) count 1 = some (count + 1) := by
  simp [generatedNext, Nat.succ_le_of_lt room]

def attempt (p : Program) {query : Query} (profile : Profile query) (cap : Nat)
    (before : State query) (parent : Nat) (letter : Scalar) (wordLimit : Option Nat := none) :
    Option (Attempt query) := do
  let generated ← generatedNext wordLimit before.generated (p.edges query).increment
  let advanced := {before with generated := generated}
  let current ← nodeAt before.store parent
  let key ← step query profile current.key letter
  let (fresh, inserted) := insertClone before.store key
  let branch ← p.insertedBranch query fresh inserted.nodes.length cap
  match branch with
  | .duplicate => pure (.duplicate advanced)
  | .refused => pure (.limit {advanced with store := inserted})
  | .append =>
    let id := inserted.nodes.length
    let allocated := {inserted with nodes := inserted.nodes ++ [Node.mk key (some (parent, letter))]}
    pure (.queued id {advanced with store := {allocated with queue := allocated.queue ++ [id]}})

def expand (p : Program) {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (wordLimit : Option Nat := none) :
    List Scalar → State query → Option (Result query)
  | [], before => do
    let more ← iteratorContinues query ((p.edges query).iteratorTarget false)
    if more then none else some (.complete before)
  | letter :: later, before => do
    let more ← iteratorContinues query ((p.edges query).iteratorTarget true)
    if !more then pure (.complete before) else
      let polled := RustSearchExpand.poll before
      let late ← deadlineStops query ((p.edges query).deadlineTarget (clock before.observations) deadline)
      if late then pure (.timeout polled (letter :: later)) else
        let attempted ← attempt p profile cap polled parent letter wordLimit
        match attempted with
        | .duplicate after | .queued _ after => expand p profile cap parent deadline clock wordLimit later after
        | .limit after => pure (.limit after later)

def expandAt (p : Program) {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (state : State query) : Option (Result query) := do
  let current ← nodeAt state.store parent
  let labels ← RustSearchExpand.outgoing query current.key
  expand p profile cap parent deadline clock none (RustSearchExpand.representatives labels) state

theorem canonical_increment (query : Query) : (canonical.edges query).increment = 1 := by
  cases query <;> rfl

theorem canonical_iterator (query : Query) (more : Bool) :
    iteratorContinues query ((canonical.edges query).iteratorTarget more) = some more := by
  cases query <;> cases more <;> rfl

theorem canonical_deadline (query : Query) (elapsed deadline : Nat) :
    deadlineStops query ((canonical.edges query).deadlineTarget elapsed deadline) =
      some (decide (deadline ≤ elapsed)) := by
  cases query <;> by_cases late : deadline ≤ elapsed <;>
    simp [canonical, Program.edges, Edges.deadlineTarget, deadlineStops, Comparison.test, late]

theorem canonical_duplicate (query : Query) (count cap : Nat) :
    canonical.insertedBranch query false count cap = some .duplicate := by
  cases query <;> rfl

theorem canonical_fresh (query : Query) (count cap : Nat) :
    canonical.insertedBranch query true count cap =
      some (if cap ≤ count then .refused else .append) := by
  cases query <;> by_cases full : cap ≤ count <;>
    simp [Program.insertedBranch, canonical, SingleInsertion.execute, Comparison.test,
      SourceBridgeSearch.Program.execute, SourceBridgeSearch.canonical, full]

theorem attempt_exact {query : Query} (profile : Profile query) (cap : Nat)
    (before : State query) (parent : Nat) (letter : Scalar) (wordLimit : Option Nat)
    (fits : generatedNext wordLimit before.generated 1 = some (before.generated + 1)) :
    attempt canonical profile cap before parent letter wordLimit =
      Search.attempt profile cap before parent letter := by
  unfold attempt Search.attempt
  rw [canonical_increment, fits]
  cases selected : nodeAt before.store parent with
  | none => rfl
  | some current =>
    simp only [Bind.bind, Option.bind]
    cases moved : step query profile current.key letter with
    | none => rfl
    | some key =>
      simp only [insertClone]
      cases visitedLookup before.store key
      · by_cases full : cap ≤ before.store.nodes.length <;>
          simp [canonical_fresh, full]
      · simp [canonical_duplicate]

theorem expand_exact {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (letters : List Scalar) (state : State query) :
    expand canonical profile cap parent deadline clock none letters state =
      Search.expand profile cap parent deadline clock letters state := by
  induction letters generalizing state with
  | nil => simp [expand, Search.expand, canonical_iterator]
  | cons letter later ih =>
    rw [expand, Search.expand]
    simp only [canonical_iterator, canonical_deadline]
    by_cases late : deadline ≤ clock state.observations
    · simp [late]
    · simp only [late, ↓reduceIte]
      rw [attempt_exact profile cap (RustSearchExpand.poll state) parent letter none rfl]
      cases Search.attempt profile cap (RustSearchExpand.poll state) parent letter with
      | none => rfl
      | some outcome =>
        cases outcome <;> simp [ih]

theorem expandAt_exact {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (state : State query) :
    expandAt canonical profile cap parent deadline clock state =
      Search.expandAt profile cap parent deadline clock state := by
  simp only [expandAt, Search.expandAt, expand_exact]

theorem attempt_duplicate {query : Query} (profile : Profile query) (cap parent : Nat)
    (before : State query) (letter : Scalar) (current : Node query) (key : Key query)
    (selected : nodeAt before.store parent = some current)
    (computed : step query profile current.key letter = some key)
    (seen : visitedLookup before.store key = true) :
    attempt canonical profile cap before parent letter =
      some (.duplicate {before with generated := before.generated + 1}) := by
  rw [attempt_exact profile cap before parent letter none rfl]
  simp [Search.attempt, selected, computed, seen]

theorem attempt_refused {query : Query} (profile : Profile query) (cap parent : Nat)
    (before : State query) (letter : Scalar) (current : Node query) (key : Key query)
    (selected : nodeAt before.store parent = some current)
    (computed : step query profile current.key letter = some key)
    (fresh : visitedLookup before.store key = false) (full : cap ≤ before.store.nodes.length) :
    attempt canonical profile cap before parent letter =
      some (.limit {before with
        generated := before.generated + 1
        store := {before.store with visited := before.store.visited ++ [key]}}) := by
  rw [attempt_exact profile cap before parent letter none rfl]
  simp [Search.attempt, selected, computed, fresh, full]

/-- Returning from a fresh insertion at the cap requires a transient slot
for the newly cloned key. The refusal keeps the existing arena and queue,
and includes the transition that encountered the cap in its generated count. -/
theorem refused_extra_slot {query : Query} (profile : Profile query) (cap parent : Nat)
    (before : State query) (letter : Scalar) (current : Node query) (key : Key query)
    (selected : nodeAt before.store parent = some current)
    (computed : step query profile current.key letter = some key)
    (fresh : visitedLookup before.store key = false)
    (live : Search.Live cap before) (full : cap ≤ before.store.nodes.length) :
    ∃ after, attempt canonical profile cap before parent letter = some (.limit after) ∧
      after.store.nodes = before.store.nodes ∧ after.store.queue = before.store.queue ∧
      after.store.visited = before.store.visited ++ [key] ∧ after.store.visited.length = cap + 1 ∧
      after.generated = before.generated + 1 ∧ after.observations = before.observations := by
  refine ⟨_, attempt_refused profile cap parent before letter current key selected computed fresh full,
    rfl, rfl, rfl, ?_, rfl, rfl⟩
  change (before.store.visited ++ [key]).length = cap + 1
  rw [List.length_append, List.length_singleton, live.visits, Nat.le_antisymm live.nodes full]

theorem expand_no_letters {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (wordLimit : Option Nat) (before : State query) :
    expand canonical profile cap parent deadline clock wordLimit [] before = some (.complete before) := by
  simp [expand, canonical_iterator]

/-- An expired poll leaves the entire unprocessed scalar suffix in place
and returns before the add, step, insertion and capacity comparison. -/
theorem expand_late_precedes_insert {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (wordLimit : Option Nat) (before : State query)
    (letter : Scalar) (later : List Scalar) (late : deadline ≤ clock before.observations) :
    expand canonical profile cap parent deadline clock wordLimit (letter :: later) before =
      some (.timeout (RustSearchExpand.poll before) (letter :: later)) := by
  simp [expand, canonical_iterator, canonical_deadline, late]

theorem expand_duplicate_at_full_cap {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (before : State query) (letter : Scalar) (later : List Scalar)
    (current : Node query) (key : Key query) (selected : nodeAt before.store parent = some current)
    (computed : step query profile current.key letter = some key)
    (seen : visitedLookup before.store key = true) (full : before.store.nodes.length = cap)
    (timely : clock before.observations < deadline) :
    expand canonical profile cap parent deadline clock none (letter :: later) before =
      expand canonical profile cap parent deadline clock none later
        {before with generated := before.generated + 1, observations := before.observations + 1} := by
  subst cap
  have duplicate := attempt_duplicate profile before.store.nodes.length parent (RustSearchExpand.poll before)
    letter current key selected computed seen
  simp only [expand, canonical_iterator, canonical_deadline]
  simp [Nat.not_le_of_gt timely, duplicate]
  rfl

theorem expand_timely_refuses {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (before : State query) (letter : Scalar) (later : List Scalar)
    (current : Node query) (key : Key query) (selected : nodeAt before.store parent = some current)
    (computed : step query profile current.key letter = some key)
    (fresh : visitedLookup before.store key = false) (full : cap ≤ before.store.nodes.length)
    (timely : clock before.observations < deadline) :
    expand canonical profile cap parent deadline clock none (letter :: later) before =
      some (.limit {before with
        generated := before.generated + 1
        observations := before.observations + 1
        store := {before.store with visited := before.store.visited ++ [key]}} later) := by
  have refused := attempt_refused profile cap parent (RustSearchExpand.poll before)
    letter current key selected computed fresh full
  simp only [expand, canonical_iterator, canonical_deadline]
  simp [Nat.not_le_of_gt timely, refused]
  simp [RustSearchExpand.poll]

theorem attempt_enqueues {query : Query} (profile : Profile query) (cap parent : Nat)
    (before : State query) (letter : Scalar) (current : Node query) (key : Key query)
    (selected : nodeAt before.store parent = some current)
    (computed : step query profile current.key letter = some key)
    (fresh : visitedLookup before.store key = false) (room : before.store.nodes.length < cap) :
    let id := before.store.nodes.length
    attempt canonical profile cap before parent letter =
      some (.queued id {before with
        generated := before.generated + 1
        store := ⟨before.store.nodes ++ [⟨key, some (parent, letter)⟩],
          before.store.visited ++ [key], before.store.queue ++ [id]⟩}) := by
  rw [attempt_exact profile cap before parent letter none rfl]
  simp [Search.attempt, selected, computed, fresh, Nat.not_le_of_gt room]

def outcomeGenerated {query : Query} : Attempt query → Nat
  | .duplicate after | .queued _ after | .limit after => after.generated

theorem source_attempt_generated {query : Query} (profile : Profile query) (cap parent : Nat)
    (before : State query) (letter : Scalar) (outcome : Attempt query)
    (ran : Search.attempt profile cap before parent letter = some outcome) :
    outcomeGenerated outcome = before.generated + 1 := by
  cases selected : nodeAt before.store parent with
  | none => simp [Search.attempt, selected] at ran
  | some current =>
    cases computed : step query profile current.key letter with
    | none => simp [Search.attempt, selected, computed] at ran
    | some key =>
      by_cases seen : visitedLookup before.store key = true <;>
        by_cases full : cap ≤ before.store.nodes.length <;>
        simp [Search.attempt, selected, computed, seen, full] at ran <;>
        subst outcome <;> rfl

/-- The same execution reaches the normal successor of every checked add
whenever there is machine-word room for the pending representatives. -/
theorem expand_finite_exact {query : Query} (profile : Profile query)
    (cap parent deadline bound : Nat) (clock : ObservationSupply) (letters : List Scalar)
    (state : State query) (fits : state.generated + letters.length ≤ bound) :
    expand canonical profile cap parent deadline clock (some bound) letters state =
      Search.expand profile cap parent deadline clock letters state := by
  induction letters generalizing state with
  | nil => simp [expand, Search.expand, canonical_iterator]
  | cons letter later ih =>
    rw [expand, Search.expand]
    simp only [canonical_iterator, canonical_deadline]
    by_cases late : deadline ≤ clock state.observations
    · simp [late]
    · simp only [late, ↓reduceIte]
      have room : (RustSearchExpand.poll state).generated < bound := by
        change state.generated < bound
        simp only [List.length_cons] at fits
        omega
      rw [attempt_exact profile cap (RustSearchExpand.poll state) parent letter _ (generatedNext_fits _ _ room)]
      cases ran : Search.attempt profile cap (RustSearchExpand.poll state) parent letter with
      | none => rfl
      | some outcome =>
        have count := source_attempt_generated profile cap parent (RustSearchExpand.poll state) letter outcome ran
        have tail_fits (count' : Nat) (generated : count' = (RustSearchExpand.poll state).generated + 1) :
            count' + later.length ≤ bound := by
          rw [generated]
          change state.generated + 1 + later.length ≤ bound
          simp only [List.length_cons] at fits
          omega
        cases outcome with
        | duplicate after => exact ih after (tail_fits after.generated count)
        | queued id after => exact ih after (tail_fits after.generated count)
        | limit after => rfl

def expandAtBounded (p : Program) {query : Query} (profile : Profile query)
    (cap parent deadline wordLimit : Nat) (clock : ObservationSupply)
    (state : State query) : Option (Result query) := do
  let current ← nodeAt state.store parent
  let labels ← RustSearchExpand.outgoing query current.key
  expand p profile cap parent deadline clock (some wordLimit) (RustSearchExpand.representatives labels) state

theorem expandAt_bounded_exact {query : Query} (profile : Profile query)
    (cap parent deadline wordLimit : Nat) (clock : ObservationSupply) (state : State query)
    (room : ∀ current labels, nodeAt state.store parent = some current →
      RustSearchExpand.outgoing query current.key = some labels →
      state.generated + (RustSearchExpand.representatives labels).length ≤ wordLimit) :
    expandAtBounded canonical profile cap parent deadline wordLimit clock state =
      Search.expandAt profile cap parent deadline clock state := by
  unfold expandAtBounded Search.expandAt
  cases selected : nodeAt state.store parent with
  | none => rfl
  | some current =>
    cases listed : RustSearchExpand.outgoing query current.key with
    | none => simp [listed]
    | some labels =>
      simpa [listed] using expand_finite_exact profile cap parent deadline wordLimit clock
        (RustSearchExpand.representatives labels) state (room current labels selected listed)

end RegexRel.SourceRelation.Checked.Expansion
