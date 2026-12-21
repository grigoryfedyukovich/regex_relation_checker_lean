module

public import RegexRel.SourceRelation.Checked.Reconstruct
public import RegexRel.RustSearchFound
public import RegexRel.RustNfaBackend
public import RegexRel.RustSearchWitness
public import RegexRel.RustSearchDriver

/-! Decode the seed and head of the forward product worker and the branch
program in its relation classifier. Calls to the NFA services, FIFO, node
arena and witness reconstruction use their prepared-search models. The
observation index counts deadline reads. Timing-only reporting reads and
physical drops are checked at their call sites but are outside this projection. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Product

open RustSearchMachine RustSearchStorage RustSearchInit
open RustNfaArena (Nfa)
open RustSearchExpand (ObservationSupply)
open RustSearchFound (RelationTag)
open SourceMatch.Artifact (rows)

inductive Operand where
  | left
  | right
  deriving DecidableEq

def Operand.select (side : Operand) (left right : α) : α :=
  match side with
  | .left => left
  | .right => right

structure Switch where
  arms : List (Nat × Nat)
  fallback : Nat
  deriving DecidableEq

def Switch.destination (branch : Switch) (discriminant : Nat) : Nat :=
  ((branch.arms.find? (fun arm => arm.1 == discriminant)).map Prod.snd).getD branch.fallback

inductive DeadlineTest where
  | ge
  | gt
  deriving DecidableEq

def DeadlineTest.late (test : DeadlineTest) (elapsed deadline : Nat) : Bool :=
  match test with
  | .ge => decide (deadline ≤ elapsed)
  | .gt => decide (deadline < elapsed)

inductive ClassOp where
  | test (operand : Operand) (branch : Switch)
  | emit (tag : RelationTag)
  | reject
  deriving DecidableEq

structure Classifier where
  mode : Switch
  code : List (Nat × ClassOp)
  deriving DecidableEq

structure Program where
  firstSeed : Operand
  secondSeed : Operand
  queueSeed : Nat
  generatedSeed : Nat
  pop : Switch
  deadlineTest : DeadlineTest
  deadlineBranch : Switch
  firstGraph : Operand
  firstSubset : Operand
  secondGraph : Operand
  secondSubset : Operand
  classifier : Classifier
  targetBranch : Switch
  reconstruction : Reconstruct.Program
  deriving DecidableEq

def boolTag (value : Bool) : Nat := if value then 1 else 0

def classifyAt (code : List (Nat × ClassOp)) (left right : Bool) :
    Nat → Nat → Option (Option RelationTag)
  | 0, _ => none
  | fuel + 1, block => do
    let (_, op) ← code.find? (fun entry => entry.1 == block)
    match op with
    | .test operand branch =>
      classifyAt code left right fuel (branch.destination (boolTag (operand.select left right)))
    | .emit tag => pure (some tag)
    | .reject => pure none

def modeTag : ProductQuery → Nat
  | .overlap => 1
  | .inclusion => 2
  | .equivalence => 3

/-- The outer option records interpreter failure. The inner option is the
MIR return value, including the direction tag on an accepting branch. -/
def classify (program : Classifier) (kind : ProductQuery) (left right : Bool) :
    Option (Option RelationTag) :=
  classifyAt program.code left right program.code.length (program.mode.destination (modeTag kind))

def boolSwitch (onFalse onTrue : Nat) : Switch :=
  ⟨[(0, onFalse)], onTrue⟩

def canonical : Program where
  firstSeed := .left
  secondSeed := .right
  queueSeed := 0
  generatedSeed := 0
  pop := ⟨[(1, 13), (0, 77)], 50⟩
  deadlineTest := .ge
  deadlineBranch := boolSwitch 18 16
  firstGraph := .left
  firstSubset := .left
  secondGraph := .right
  secondSubset := .right
  classifier := ⟨⟨[(1, 5), (2, 4), (3, 3)], 1⟩, [
    (1, .reject),
    (2, .test .left (boolSwitch 12 1)),
    (3, .test .left (boolSwitch 2 10)),
    (4, .test .left (boolSwitch 1 8)),
    (5, .test .left (boolSwitch 1 6)),
    (6, .test .right (boolSwitch 1 7)),
    (7, .emit .overlap),
    (8, .test .right (boolSwitch 9 1)),
    (9, .emit .leftOnly),
    (10, .test .right (boolSwitch 11 2)),
    (11, .emit .leftOnly),
    (12, .test .right (boolSwitch 1 13)),
    (13, .emit .rightOnly)
  ]⟩
  targetBranch := ⟨[(1, 26), (0, 36)], 50⟩
  reconstruction := Reconstruct.canonical

def strip (text opening : String) : Option String :=
  (text.dropPrefix? opening).map String.Slice.copy

def numberBefore (text suffix : String) : Option Nat := do
  let [number, ""] := text.splitOn suffix | none
  number.toNat?

def decodeEdge (text : String) : Option (Nat × Nat) := do
  let [value, target] := text.splitOn ": bb" | none
  pure (← value.toNat?, ← target.toNat?)

def decodeSwitch (text opening : String) : Option Switch := do
  let arms ← strip text (opening ++ " -> [")
  let [explicit, fallback] := arms.splitOn ", otherwise: bb" | none
  pure ⟨← (explicit.splitOn ", ").mapM decodeEdge, ← numberBefore fallback "];\n"⟩

def decodeOperand (text : String) : Option Operand :=
  match text with
  | "2" => some .left
  | "3" => some .right
  | _ => none

def decodeCall (text opening suffix : String) : Option Operand := do
  let rest ← strip text opening
  let [reg, ""] := rest.splitOn suffix | none
  decodeOperand reg

def block (body : List String) (id : Nat) : Option String :=
  (Pin.Block.mk id "").select body

def checkBlocks (body : List String) (expected : List (Nat × String)) : Bool :=
  expected.all (fun (id, statements) => block body id == some statements)

def searchHeader : String :=
  "fn analysis::search_product(_1: Query, _2: &Nfa, _3: &Nfa, _4: &Config) -> BackendResult {"

def classifierHeader : String :=
  "fn analysis::classify_relation(_1: Query, _2: bool, _3: bool) -> std::option::Option<&str> {"

def searchStatements : List (Nat × String) := [
  (0, r###"        _5 = Instant::now() -> [return: bb1, unwind unreachable];
"###),
  (1, r###"        _7 = copy ((*_4).2: u64);
        _6 = Duration::from_millis(move _7) -> [return: bb2, unwind unreachable];
"###),
  (4, r###"        _8 = analysis::ProductKey { left: move _9, right: move _10 };
        _12 = Box::<[analysis::SearchNode<analysis::ProductKey>; 1]>::new_uninit() -> [return: bb5, unwind unreachable];
"###),
  (5, r###"        _15 = &_8;
        _14 = <analysis::ProductKey as Clone>::clone(move _15) -> [return: bb6, unwind unreachable];
"###),
  (6, r###"        _16 = std::option::Option::<(usize, char)>::None;
        _13 = analysis::SearchNode::<analysis::ProductKey> { key: move _14, parent: move _16 };
        _136 = copy (_12.0: std::ptr::Unique<std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]>>) as *const std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> (BoxDerefTransmute);
        _137 = copy _136 as *const () (PtrToPtr);
        _138 = copy _137 as usize (Transmute);
        _139 = Sub(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);
        _140 = BitAnd(copy _138, copy _139);
        _141 = Eq(copy _140, const 0_usize);
        assert(copy _141, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _138) -> [success: bb88, unwind unreachable];
"###),
  (7, r###"        _17 = HashSet::<analysis::ProductKey>::new() -> [return: bb8, unwind unreachable];
"###),
  (8, r###"        _19 = &mut _17;
        _18 = HashSet::<analysis::ProductKey>::insert(move _19, copy _8) -> [return: bb9, unwind unreachable];
"###),
  (88, r###"        _142 = copy _136 as *const () (PtrToPtr);
        _143 = copy _142 as usize (Transmute);
        _144 = Ne(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::ProductKey>; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);
        _145 = Eq(copy _143, const 0_usize);
        _146 = BitAnd(copy _145, copy _144);
        _147 = Not(copy _146);
        assert(copy _147, "null pointer dereference occurred") -> [success: bb89, unwind unreachable];
"###),
  (89, r###"        (((*_136).1: std::mem::ManuallyDrop<[analysis::SearchNode<analysis::ProductKey>; 1]>).0: [analysis::SearchNode<analysis::ProductKey>; 1]) = [move _13];
        _11 = std::boxed::box_assume_init_into_vec_unsafe::<analysis::SearchNode<analysis::ProductKey>, 1>(copy _12) -> [return: bb7, unwind unreachable];
"###),
  (11, r###"        _24 = &mut _20;
        _23 = VecDeque::<usize>::pop_front(move _24) -> [return: bb12, unwind unreachable];
"###),
  (13, r###"        _26 = copy ((_23 as Some).0: usize);
        _30 = &_5;
        _29 = Instant::elapsed(move _30) -> [return: bb14, unwind unreachable];
"###),
  (16, r###"        _32 = BackendStatus::Timeout;
        _34 = &_11;
        _33 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _34) -> [return: bb17, unwind unreachable];
"###),
  (17, r###"        _35 = copy _22;
        _0 = analysis::stopped_result(move _32, move _33, move _35, copy _5) -> [return: bb84, unwind unreachable];
"###),
  (18, r###"        _40 = &_11;
        _39 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _40, copy _26) -> [return: bb19, unwind unreachable];
"###),
  (21, r###"        _45 = &_11;
        _44 = <Vec<analysis::SearchNode<analysis::ProductKey>> as std::ops::Index<usize>>::index(move _45, copy _26) -> [return: bb22, unwind unreachable];
"###),
  (24, r###"        _46 = analysis::classify_relation(copy _1, copy _36, copy _41) -> [return: bb25, unwind unreachable];
"###),
  (26, r###"        _48 = copy ((_46 as Some).0: &str);
        _52 = &_5;
        _51 = Instant::elapsed(move _52) -> [return: bb27, unwind unreachable];
"###),
  (27, r###"        _50 = &_51;
        _49 = Duration::as_millis(move _50) -> [return: bb28, unwind unreachable];
"###),
  (28, r###"        _53 = Instant::now() -> [return: bb29, unwind unreachable];
"###),
  (29, r###"        _56 = &_11;
        _55 = <Vec<analysis::SearchNode<analysis::ProductKey>> as Deref>::deref(copy _56) -> [return: bb30, unwind unreachable];
"###),
  (30, r###"        _54 = analysis::reconstruct::<analysis::ProductKey>(copy _55, copy _26) -> [return: bb31, unwind unreachable];
"###),
  (31, r###"        _60 = &_53;
        _59 = Instant::elapsed(move _60) -> [return: bb32, unwind unreachable];
"###),
  (32, r###"        _58 = &_59;
        _57 = Duration::as_millis(move _58) -> [return: bb33, unwind unreachable];
"###),
  (33, r###"        _61 = BackendStatus::Found;
        _62 = std::option::Option::<std::string::String>::Some(copy _54);
        _64 = <str as ToOwned>::to_owned(copy _48) -> [return: bb34, unwind unreachable];
"###),
  (34, r###"        _63 = std::option::Option::<std::string::String>::Some(move _64);
        _66 = &_11;
        _65 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _66) -> [return: bb35, unwind unreachable];
"###),
  (35, r###"        _67 = copy _22;
        _0 = BackendResult { status: move _61, witness: move _62, relation: move _63, visited_states: move _65, generated_transitions: move _67, analysis_ms: copy _49, witness_extraction_ms: copy _57 };
        goto -> bb84;
"###),
  (50, r###"        unreachable;
"###),
  (77, r###"        _132 = BackendStatus::Exhausted;
        _134 = &_11;
        _133 = Vec::<analysis::SearchNode<analysis::ProductKey>>::len(move _134) -> [return: bb78, unwind unreachable];
"###),
  (78, r###"        _135 = copy _22;
        _0 = analysis::stopped_result(move _132, move _133, move _135, copy _5) -> [return: bb79, unwind unreachable];
"###),
  (79, r###"        drop(_20) -> [return: bb80, unwind unreachable];
"###),
  (80, r###"        drop(_17) -> [return: bb81, unwind unreachable];
"###),
  (81, r###"        drop(_11) -> [return: bb87, unwind unreachable];
"###),
  (84, r###"        drop(_20) -> [return: bb85, unwind unreachable];
"###),
  (85, r###"        drop(_17) -> [return: bb86, unwind unreachable];
"###),
  (86, r###"        drop(_11) -> [return: bb87, unwind unreachable];
"###),
  (87, r###"        return;
"###)
]

def readClassifierTest (body : List String) (id : Nat) : Option (Nat × ClassOp) := do
  let text ← block body id
  let rest ← strip text "        switchInt(copy _"
  let [operand, branch] := rest.splitOn ")" | none
  pure (id, .test (← decodeOperand operand) (← decodeSwitch branch ""))

def readClassifierTag (body : List String) (id localId : Nat) :
    Option (Nat × ClassOp) := do
  let localName := "_" ++ toString localId
  let text ← block body id
  let rest ← strip text ("        " ++ localName ++ " = const report::relation::")
  let [name, ""] := rest.splitOn
    (";\n        _0 = std::option::Option::<&str>::Some(move " ++ localName ++
      ");\n        goto -> bb14;\n") | none
  let tag ← match name with
    | "IN_BOTH" => some RelationTag.overlap
    | "LEFT_ONLY" => some .leftOnly
    | "RIGHT_ONLY" => some .rightOnly
    | _ => none
  pure (id, .emit tag)

def readClassifier (body : List String) : Option Classifier := do
  if !checkBlocks body [
      (1, "        _0 = std::option::Option::<&str>::None;\n        goto -> bb14;\n"),
      (14, "        return;\n")] then
    none
  else
    let mode ← decodeSwitch (← block body 0) "        _4 = discriminant(_1);\n        switchInt(move _4)"
    let leftMiss ← readClassifierTest body 2
    let equivalent ← readClassifierTest body 3
    let includes ← readClassifierTest body 4
    let overlap ← readClassifierTest body 5
    let both ← readClassifierTest body 6
    let bothTag ← readClassifierTag body 7 5
    let leftOnly ← readClassifierTest body 8
    let includesTag ← readClassifierTag body 9 6
    let unequal ← readClassifierTest body 10
    let equivalentLeft ← readClassifierTag body 11 7
    let rightOnly ← readClassifierTest body 12
    let equivalentRight ← readClassifierTag body 13 8
    pure ⟨mode, [(1, .reject), leftMiss, equivalent, includes, overlap, both, bothTag,
      leftOnly, includesTag, unequal, equivalentLeft, rightOnly, equivalentRight]⟩

def readSubset (text : String) (register owner dereferenced successor : Nat) : Option Operand := do
  let rest ← strip text
    s!"        _{register} = &(((*_{owner}).0: analysis::ProductKey)."
  let [field, ""] := rest.splitOn
    s!": std::vec::Vec<usize>);\n        _{dereferenced} = <Vec<usize> as Deref>::deref(copy _{register}) -> [return: bb{successor}, unwind unreachable];\n" | none
  match field with
  | "0" => some .left
  | "1" => some .right
  | _ => none

def readDeadlineTest (text : String) : Option DeadlineTest := do
  let rest ← strip text
    "        _28 = &_29;\n        _31 = &_6;\n        _27 = <Duration as PartialOrd>::"
  let [op, ""] := rest.splitOn
    "(move _28, move _31) -> [return: bb15, unwind unreachable];\n" | none
  match op with
  | "ge" => some .ge
  | "gt" => some .gt
  | _ => none

def capture (header : String) (first : Nat) (image : List String) : Option (List String) :=
  (SourceMatch.Artifact.readBody header (image.drop (first - 1))).map (rows ∘ Prod.fst)

def readProgram (mir : String) : Option Program := do
  let image := rows mir
  let body ← capture searchHeader 13240 image
  if !checkBlocks body searchStatements then
    none
  else
    let firstSeed ← decodeCall (← block body 2) "        _9 = Nfa::start_subset(copy _"
      ") -> [return: bb3, unwind unreachable];\n"
    let secondSeed ← decodeCall (← block body 3) "        _10 = Nfa::start_subset(copy _"
      ") -> [return: bb4, unwind unreachable];\n"
    let queue ← strip (← block body 9) "        _21 = [const "
    let queueSeed ← numberBefore queue
      "_usize];\n        _20 = <VecDeque<usize> as From<[usize; 1]>>::from(move _21) -> [return: bb10, unwind unreachable];\n"
    let generated ← strip (← block body 10) "        _22 = const "
    let generatedSeed ← numberBefore generated "_usize;\n        goto -> bb11;\n"
    let pop ← decodeSwitch (← block body 12)
      "        _25 = discriminant(_23);\n        switchInt(move _25)"
    let deadlineTest ← readDeadlineTest (← block body 14)
    let deadlineBranch ← decodeSwitch (← block body 15) "        switchInt(move _27)"
    let firstSubset ← readSubset (← block body 19) 38 39 37 20
    let firstGraph ← decodeCall (← block body 20) "        _36 = Nfa::is_accepting(copy _"
      ", copy _37) -> [return: bb21, unwind unreachable];\n"
    let secondSubset ← readSubset (← block body 22) 43 44 42 23
    let secondGraph ← decodeCall (← block body 23) "        _41 = Nfa::is_accepting(copy _"
      ", copy _42) -> [return: bb24, unwind unreachable];\n"
    let classifier ← readClassifier (← capture classifierHeader 14508 image)
    let targetBranch ← decodeSwitch (← block body 25)
      "        _47 = discriminant(_46);\n        switchInt(move _47)"
    let reconstruction ← Reconstruct.decodeCandidate mir
    pure ⟨firstSeed, secondSeed, queueSeed, generatedSeed, pop, deadlineTest, deadlineBranch,
      firstGraph, firstSubset, secondGraph, secondSubset, classifier, targetBranch, reconstruction⟩

/-- Admit exactly the operand bindings, branches and literals of the pinned
prepared forward slice. The returned program is the decoded data. -/
def decode (mir : String) : Option Program := do
  let program ← readProgram mir
  if program = canonical then pure program else none

theorem decoded_canonical {mir : String} {program : Program}
    (decoded : decode mir = some program) : program = canonical := by
  unfold decode at decoded
  cases ran : readProgram mir with
  | none => simp [ran] at decoded
  | some candidate =>
    rw [ran] at decoded
    change (if candidate = canonical then some candidate else none) = some program at decoded
    split at decoded
    · rename_i canonicalProgram
      cases decoded
      exact canonicalProgram
    · contradiction

def startSide (operand : Operand) {left right : Nfa} (a : Side left) (b : Side right) :
    Option (List Nat) :=
  match operand with
  | .left => RustNfaStep.startSubset left a.capacity
  | .right => RustNfaStep.startSubset right b.capacity

def seed (program : Program) {kind : ProductQuery} {left right : Nfa}
    (profile : Profile (.product kind left right)) : Option (State (.product kind left right)) := do
  let first ← startSide program.firstSeed profile.1 profile.2
  let second ← startSide program.secondSeed profile.1 profile.2
  let key : Key (.product kind left right) := (first, second)
  let store : Store (.product kind left right) :=
    ⟨[⟨key, none⟩], [key], [program.queueSeed]⟩
  pure ⟨store, program.generatedSeed, 0⟩

theorem seed_exact {kind : ProductQuery} {left right : Nfa}
    (profile : Profile (.product kind left right)) :
    seed canonical profile = seedSpec profile := by
  obtain ⟨a, b⟩ := profile
  simp only [seed, seedSpec, canonical, startSide, start, rootStore]
  cases RustNfaStep.startSubset left a.capacity <;>
    cases RustNfaStep.startSubset right b.capacity <;> rfl

theorem classify_exact (kind : ProductQuery) (left right : Bool) :
    classify canonical.classifier kind left right = some (RustNfaBackend.binaryTag kind left right) := by
  cases kind <;> cases left <;> cases right <;> rfl

/-- The two node projections and graph operands are read independently.
The classifier dispatch uses the actual discriminant and Boolean switches. -/
def target (program : Program) (kind : ProductQuery) (left right : Nfa)
    (key : Key (.product kind left right)) : Option (Option RelationTag) := do
  let first ← RustNfaSubset.accepting (program.firstGraph.select left right)
    (program.firstSubset.select key.1 key.2)
  let second ← RustNfaSubset.accepting (program.secondGraph.select left right)
    (program.secondSubset.select key.1 key.2)
  classify program.classifier kind first second

theorem target_exact (kind : ProductQuery) (left right : Nfa) (key : Key (.product kind left right)) :
    target canonical kind left right key = (do
      let first ← RustNfaSubset.accepting left key.1
      let second ← RustNfaSubset.accepting right key.2
      pure (RustNfaBackend.binaryTag kind first second)) := by
  simp only [target, canonical, Operand.select]
  congr 1
  funext first
  congr 1
  funext second
  exact classify_exact kind first second

theorem target_flag_exact (kind : ProductQuery) (left right : Nfa)
    (key : Key (.product kind left right)) :
    (target canonical kind left right key).map Option.isSome = queryBad (.product kind left right) key := by
  rw [target_exact]
  obtain ⟨first, second⟩ := key
  simp only [queryBad]
  cases RustNfaSubset.accepting left first with
  | none => rfl
  | some a =>
    cases RustNfaSubset.accepting right second with
    | none => rfl
    | some b => cases kind <;> cases a <;> cases b <;> rfl

/-- Execute the product head through dispatch to exhaustion, timeout,
target reconstruction, or the entrance of outgoing-label enumeration. -/
def head (program : Program) {kind : ProductQuery} {left right : Nfa}
    (deadline : Nat) (clock : ObservationSupply) (fuel : Nat)
    (before : State (.product kind left right)) : Option (Head (.product kind left right)) :=
  let popped := queuePop before.store
  match program.pop.destination (boolTag popped.isSome) with
  | 77 => some (.halt ⟨.exhausted, before⟩)
  | 13 => do
    let (id, poppedStore) ← popped
    match fuel with
    | 0 => none
    | _ + 1 =>
      let polled := RustSearchExpand.poll {before with store := poppedStore}
      let late := program.deadlineTest.late (clock before.observations) deadline
      match program.deadlineBranch.destination (boolTag late) with
      | 16 => some (Head.halt ⟨.timeoutHead id, polled⟩)
      | 18 => do
        let current ← nodeAt polled.store id
        let tag ← target program kind left right current.key
        match program.targetBranch.destination (boolTag tag.isSome) with
        | 26 => do
          let word ← Reconstruct.reconstruct program.reconstruction polled.store id
          pure (.halt ⟨.found word, polled⟩)
        | 36 => pure (.expand id polled)
        | _ => none
      | _ => none
  | _ => none

theorem head_exact {kind : ProductQuery} {left right : Nfa}
    (deadline : Nat) (clock : ObservationSupply) (fuel : Nat)
    (before : State (.product kind left right)) :
    head canonical deadline clock fuel before = headSpec deadline clock fuel before := by
  unfold head headSpec
  cases popped : queuePop before.store with
  | none => rfl
  | some selected =>
    obtain ⟨id, poppedStore⟩ := selected
    cases fuel with
    | zero => rfl
    | succ gas =>
      change (match canonical.deadlineBranch.destination
        (boolTag (canonical.deadlineTest.late (clock before.observations) deadline)) with
        | 16 => some _
        | 18 => _
        | _ => none) = _
      by_cases late : deadline ≤ clock before.observations
      · simp [canonical, DeadlineTest.late, late, boolTag, boolSwitch, Switch.destination]
      · simp only [canonical, DeadlineTest.late, late, decide_false, boolTag, Bool.false_eq_true,
          ↓reduceIte, boolSwitch, Switch.destination, List.find?_cons, List.find?_nil]
        let polled := RustSearchExpand.poll {before with store := poppedStore}
        change (nodeAt polled.store id >>= _) = (nodeAt polled.store id >>= _)
        cases read : nodeAt polled.store id with
        | none => rfl
        | some current =>
          change (target canonical kind left right current.key >>= _) =
            (queryBad (.product kind left right) current.key >>= _)
          rw [← target_flag_exact kind left right current.key]
          cases result : target canonical kind left right current.key with
          | none => rfl
          | some tag =>
            cases tag with
            | none => rfl
            | some _ =>
              change (Reconstruct.reconstruct Reconstruct.canonical polled.store id >>= _) =
                (Search.sourceReconstruct polled.store id >>= _)
              rw [Reconstruct.reconstruct_exact]

private theorem advance_operands {kind : ProductQuery} {left right : Nfa}
    (profile : Profile (.product kind left right)) (word : List Scalar)
    (initial final : Key (.product kind left right))
    (ran : RustSearchWitness.advance profile initial word = some final) :
    RustNfaStep.runFrom left profile.1.capacity word initial.1 = some final.1 ∧
      RustNfaStep.runFrom right profile.2.capacity word initial.2 = some final.2 := by
  induction word generalizing initial with
  | nil =>
    obtain rfl := Option.some.inj ran
    exact ⟨rfl, rfl⟩
  | cons letter suffix ih =>
    obtain ⟨first, second⟩ := initial
    cases a : RustNfaStep.step left profile.1.capacity first letter with
    | none => simp [RustSearchWitness.advance, step, a] at ran
    | some next =>
      cases b : RustNfaStep.step right profile.2.capacity second letter with
      | none => simp [RustSearchWitness.advance, step, a, b] at ran
      | some following =>
        have continued := ih (next, following) (by simpa [RustSearchWitness.advance, step, a, b] using ran)
        simpa [RustNfaStep.runFrom, a, b] using continued

private theorem execute_operands {kind : ProductQuery} {left right : Nfa}
    (profile : Profile (.product kind left right)) (word : List Scalar)
    (final : Key (.product kind left right))
    (ran : RustSearchWitness.execute (.product kind left right) profile word = some final) :
    RustNfaStep.runWord left profile.1.capacity word = some final.1 ∧
      RustNfaStep.runWord right profile.2.capacity word = some final.2 := by
  obtain ⟨a, b⟩ := profile
  cases startedLeft : RustNfaStep.startSubset left a.capacity with
  | none => simp [RustSearchWitness.execute, start, startedLeft] at ran
  | some first =>
    cases startedRight : RustNfaStep.startSubset right b.capacity with
    | none => simp [RustSearchWitness.execute, start, startedLeft, startedRight] at ran
    | some second =>
      have continued := advance_operands (kind := kind) (left := left) (right := right)
        (a, b) word (first, second) final
        (by simpa [RustSearchWitness.execute, start, startedLeft, startedRight] using ran)
      simpa [RustNfaStep.runWord, startedLeft, startedRight] using continued

/-- The decoded target tag agrees with independently replaying a word that
reaches the same product key, including the two directions of equivalence. -/
theorem target_replay_exact {mir : String} {program : Program}
    (checked : decode mir = some program) {kind : ProductQuery} {left right : Nfa}
    (profile : Profile (.product kind left right)) (word : List Scalar)
    (key : Key (.product kind left right))
    (replayed : RustSearchWitness.execute (.product kind left right) profile word = some key) :
    (target program kind left right key).join =
      RustNfaBackend.replayTag (.product kind left right) profile word := by
  rw [decoded_canonical checked]
  obtain ⟨first, second⟩ := key
  obtain ⟨leftWord, rightWord⟩ := execute_operands profile word (first, second) replayed
  have normalize (graph : Nfa) (capacity : Nat) :
      RustNfaStep.«matches» graph capacity word =
        (RustNfaStep.runWord graph capacity word).bind (RustNfaSubset.accepting graph) := by
    simp [RustNfaStep.«matches», RustNfaStep.runWord, Option.bind_assoc,
      RustNfaStep.early_exit_preserves_result]
  obtain ⟨a, b⟩ := profile
  rw [target_exact, RustNfaBackend.replayTag, normalize left, normalize right, leftWord, rightWord]
  simp only [Option.bind_some]
  cases RustNfaSubset.accepting left first <;> cases RustNfaSubset.accepting right second <;> rfl

/-- On a found report with a valid predecessor arena, replay of its reconstructed
word delivers the tag selected by the decoded target block for that head. -/
theorem found_relation_exact {mir : String} {program : Program} (checked : decode mir = some program)
    {kind : ProductQuery} {left right : Nfa}
    (profile : Profile (.product kind left right)) (report : RustSearchDriver.Report (.product kind left right))
    (word : List Scalar) (id : Nat) (node : Node (.product kind left right)) (tag : RelationTag)
    (found : report.reason = .found word)
    (parents : RustSearchWitness.ParentWF report.after.store)
    (edges : RustSearchWitness.EdgesExact (.product kind left right) profile report.after.store)
    (read : nodeAt report.after.store id = some node)
    (rebuilt : Reconstruct.reconstruct program.reconstruction report.after.store id = some word)
    (selected : target program kind left right node.key = some (some tag)) :
    (RustNfaBackend.project profile report).relation = some tag := by
  obtain ⟨actual, reconstruction, replayed⟩ :=
    RustSearchWitness.reconstruct_path profile report.after.store parents edges id node read
  rw [decoded_canonical checked] at rebuilt
  change Reconstruct.reconstruct Reconstruct.canonical report.after.store id = some word at rebuilt
  rw [Reconstruct.reconstruct_exact, Search.source_reconstruct_exact] at rebuilt
  have same := Option.some.inj (rebuilt.symm.trans reconstruction)
  have agrees := target_replay_exact checked profile actual node.key replayed
  rw [← same, selected] at agrees
  simpa [RustNfaBackend.project, found] using agrees.symm

/-- A checked found head emits the same direction tag that the driver reports
after word replay, under the predecessor-arena invariant. -/
theorem head_found_relation {mir : String} {program : Program} (checked : decode mir = some program)
    {kind : ProductQuery} {left right : Nfa}
    (profile : Profile (.product kind left right))
    (deadline : Nat) (clock : ObservationSupply) (fuel : Nat)
    (before : State (.product kind left right))
    (report : RustSearchDriver.Report (.product kind left right)) (word : List Scalar)
    (ran : head program deadline clock fuel before = some (.halt report))
    (found : report.reason = .found word)
    (parents : RustSearchWitness.ParentWF report.after.store)
    (edges : RustSearchWitness.EdgesExact (.product kind left right) profile report.after.store) :
    ∃ id node tag, nodeAt report.after.store id = some node ∧
      target program kind left right node.key = some (some tag) ∧
      (RustNfaBackend.project profile report).relation = some tag := by
  have admitted := decoded_canonical checked
  subst program
  unfold head at ran
  cases popped : queuePop before.store with
  | none =>
    rw [popped] at ran
    have equal : (⟨.exhausted, before⟩ : RustSearchDriver.Report _) = report :=
      Head.halt.inj (Option.some.inj ran)
    rw [← equal] at found
    contradiction
  | some selected =>
    obtain ⟨id, poppedStore⟩ := selected
    rw [popped] at ran
    cases fuel with
    | zero => contradiction
    | succ gas =>
      let polled := RustSearchExpand.poll {before with store := poppedStore}
      change (match canonical.deadlineBranch.destination
        (boolTag (canonical.deadlineTest.late (clock before.observations) deadline)) with
        | 16 => some (Head.halt ⟨.timeoutHead id, polled⟩)
        | 18 => _
        | _ => none) = _ at ran
      by_cases late : deadline ≤ clock before.observations
      · simp only [canonical, DeadlineTest.late, late, decide_true, boolTag, ↓reduceIte] at ran
        have equal : (⟨.timeoutHead id, polled⟩ : RustSearchDriver.Report _) = report :=
          Head.halt.inj (Option.some.inj ran)
        rw [← equal] at found
        contradiction
      · simp only [canonical, DeadlineTest.late, late, decide_false, boolTag, Bool.false_eq_true,
          ↓reduceIte, boolSwitch, Switch.destination, List.find?_cons, List.find?_nil] at ran
        change (nodeAt polled.store id >>= _) = _ at ran
        cases read : nodeAt polled.store id with
        | none => rw [read] at ran; contradiction
        | some current =>
          rw [read] at ran
          change (target canonical kind left right current.key >>= _) = _ at ran
          cases observed : target canonical kind left right current.key with
          | none => rw [observed] at ran; contradiction
          | some optionTag =>
            rw [observed] at ran
            cases optionTag with
            | none =>
              change some (Head.expand id polled) = some (Head.halt report) at ran
              cases ran
            | some tag =>
              change (Reconstruct.reconstruct Reconstruct.canonical polled.store id >>= _) = _ at ran
              cases rebuilt : Reconstruct.reconstruct Reconstruct.canonical polled.store id with
              | none => rw [rebuilt] at ran; contradiction
              | some witness =>
                rw [rebuilt] at ran
                have reportEq : (⟨.found witness, polled⟩ : RustSearchDriver.Report _) = report :=
                  Head.halt.inj (Option.some.inj ran)
                subst report
                cases found
                exact ⟨id, current, tag, read, observed,
                  found_relation_exact checked profile _ _ id current tag rfl parents edges read rebuilt observed⟩

end RegexRel.SourceRelation.Checked.Product
