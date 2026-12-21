module

public import RegexRel.SourceRelation.Checked.Reconstruct

/-!
The unary worker checks the argument and result operands of its initialization
and head blocks. The decoder reads the root queue entry and generated count,
the discriminant edges, and the two Boolean switches from the selected MIR.

The storage projection uses successful allocation, clone, and initialization
contracts for the root, and list-based contracts for the vector, set and queue.
Other contracted operations are the start-subset and acceptance calls, the
elapsed duration observation. The predecessor loop is decoded separately. The checks on
report construction and terminal drops identify the source continuation.
Report timing, string allocation and destruction are outside this logical
head result. The observation index counts only search deadline comparisons.
-/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Unary

open SourceMatch.Artifact (readBody rows)
open RustNfaArena (Nfa)
open RustSearchMachine RustSearchStorage RustSearchInit
open RustSearchExpand (ObservationSupply)

def header : String :=
  "fn analysis::search_single(_1: &Nfa, _2: &Config) -> BackendResult {"

/-- Exact instructions at sites with fixed operations and landing blocks. -/
def fixedSites : List Pin.Block := [
  ⟨0, r###"        _3 = Instant::now() -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1, r###"        _5 = copy ((*_2).2: u64);
        _4 = Duration::from_millis(move _5) -> [return: bb2, unwind unreachable];
"###⟩,
  ⟨2, r###"        _7 = Nfa::start_subset(copy _1) -> [return: bb3, unwind unreachable];
"###⟩,
  ⟨3, r###"        _6 = SubsetKey(move _7);
        _9 = Box::<[analysis::SearchNode<SubsetKey>; 1]>::new_uninit() -> [return: bb4, unwind unreachable];
"###⟩,
  ⟨4, r###"        _12 = &_6;
        _11 = <SubsetKey as Clone>::clone(move _12) -> [return: bb5, unwind unreachable];
"###⟩,
  ⟨5, r###"        _13 = std::option::Option::<(usize, char)>::None;
        _10 = analysis::SearchNode::<SubsetKey> { key: move _11, parent: move _13 };
        _115 = copy (_9.0: std::ptr::Unique<std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]>>) as *const std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> (BoxDerefTransmute);
        _116 = copy _115 as *const () (PtrToPtr);
        _117 = copy _116 as usize (Transmute);
        _118 = Sub(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);
        _119 = BitAnd(copy _117, copy _118);
        _120 = Eq(copy _119, const 0_usize);
        assert(copy _120, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _117) -> [success: bb76, unwind unreachable];
"###⟩,
  ⟨76, r###"        _121 = copy _115 as *const () (PtrToPtr);
        _122 = copy _121 as usize (Transmute);
        _123 = Ne(const <std::mem::MaybeUninit<[analysis::SearchNode<analysis::SubsetKey>; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);
        _124 = Eq(copy _122, const 0_usize);
        _125 = BitAnd(copy _124, copy _123);
        _126 = Not(copy _125);
        assert(copy _126, "null pointer dereference occurred") -> [success: bb77, unwind unreachable];
"###⟩,
  ⟨77, r###"        (((*_115).1: std::mem::ManuallyDrop<[analysis::SearchNode<analysis::SubsetKey>; 1]>).0: [analysis::SearchNode<analysis::SubsetKey>; 1]) = [move _10];
        _8 = std::boxed::box_assume_init_into_vec_unsafe::<analysis::SearchNode<SubsetKey>, 1>(copy _9) -> [return: bb6, unwind unreachable];
"###⟩,
  ⟨6, r###"        _14 = HashSet::<SubsetKey>::new() -> [return: bb7, unwind unreachable];
"###⟩,
  ⟨7, r###"        _16 = &mut _14;
        _15 = HashSet::<SubsetKey>::insert(move _16, copy _6) -> [return: bb8, unwind unreachable];
"###⟩,
  ⟨10, r###"        _21 = &mut _17;
        _20 = VecDeque::<usize>::pop_front(move _21) -> [return: bb11, unwind unreachable];
"###⟩,
  ⟨12, r###"        _23 = copy ((_20 as Some).0: usize);
        _27 = &_3;
        _26 = Instant::elapsed(move _27) -> [return: bb13, unwind unreachable];
"###⟩,
  ⟨13, r###"        _25 = &_26;
        _28 = &_4;
        _24 = <Duration as PartialOrd>::ge(move _25, move _28) -> [return: bb14, unwind unreachable];
"###⟩,
  ⟨15, r###"        _29 = BackendStatus::Timeout;
        _31 = &_8;
        _30 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _31) -> [return: bb16, unwind unreachable];
"###⟩,
  ⟨16, r###"        _32 = copy _19;
        _0 = analysis::stopped_result(move _29, move _30, move _32, copy _3) -> [return: bb72, unwind unreachable];
"###⟩,
  ⟨17, r###"        _37 = &_8;
        _36 = <Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index(move _37, copy _23) -> [return: bb18, unwind unreachable];
"###⟩,
  ⟨18, r###"        _35 = &(((*_36).0: analysis::SubsetKey).0: std::vec::Vec<usize>);
        _34 = <Vec<usize> as Deref>::deref(copy _35) -> [return: bb19, unwind unreachable];
"###⟩,
  ⟨19, r###"        _33 = Nfa::is_accepting(copy _1, copy _34) -> [return: bb20, unwind unreachable];
"###⟩,
  ⟨21, r###"        _41 = &_3;
        _40 = Instant::elapsed(move _41) -> [return: bb22, unwind unreachable];
"###⟩,
  ⟨22, r###"        _39 = &_40;
        _38 = Duration::as_millis(move _39) -> [return: bb23, unwind unreachable];
"###⟩,
  ⟨23, r###"        _42 = Instant::now() -> [return: bb24, unwind unreachable];
"###⟩,
  ⟨24, r###"        _45 = &_8;
        _44 = <Vec<analysis::SearchNode<SubsetKey>> as Deref>::deref(copy _45) -> [return: bb25, unwind unreachable];
"###⟩,
  ⟨25, r###"        _43 = analysis::reconstruct::<SubsetKey>(copy _44, copy _23) -> [return: bb26, unwind unreachable];
"###⟩,
  ⟨26, r###"        _49 = &_42;
        _48 = Instant::elapsed(move _49) -> [return: bb27, unwind unreachable];
"###⟩,
  ⟨27, r###"        _47 = &_48;
        _46 = Duration::as_millis(move _47) -> [return: bb28, unwind unreachable];
"###⟩,
  ⟨28, r###"        _50 = BackendStatus::Found;
        _51 = std::option::Option::<std::string::String>::Some(copy _43);
        _54 = const report::relation::IN_LANGUAGE;
        _53 = <str as ToOwned>::to_owned(move _54) -> [return: bb29, unwind unreachable];
"###⟩,
  ⟨29, r###"        _52 = std::option::Option::<std::string::String>::Some(move _53);
        _56 = &_8;
        _55 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _56) -> [return: bb30, unwind unreachable];
"###⟩,
  ⟨30, r###"        _57 = copy _19;
        _0 = BackendResult { status: move _50, witness: move _51, relation: move _52, visited_states: move _55, generated_transitions: move _57, analysis_ms: copy _38, witness_extraction_ms: copy _46 };
        goto -> bb72;
"###⟩,
  ⟨41, r###"        unreachable;
"###⟩,
  ⟨65, r###"        _111 = BackendStatus::Exhausted;
        _113 = &_8;
        _112 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _113) -> [return: bb66, unwind unreachable];
"###⟩,
  ⟨66, r###"        _114 = copy _19;
        _0 = analysis::stopped_result(move _111, move _112, move _114, copy _3) -> [return: bb67, unwind unreachable];
"###⟩,
  ⟨67, r###"        drop(_17) -> [return: bb68, unwind unreachable];
"###⟩,
  ⟨68, r###"        drop(_14) -> [return: bb69, unwind unreachable];
"###⟩,
  ⟨69, r###"        drop(_8) -> [return: bb75, unwind unreachable];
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

structure BitBranch where
  zero : Nat
  otherwise : Nat
  deriving DecidableEq, Repr

def BitBranch.choose (branch : BitBranch) (test : Bool) : Nat :=
  if test then branch.otherwise else branch.zero

structure PopBranch where
  present : Nat
  absent : Nat
  otherwise : Nat
  deriving DecidableEq, Repr

structure Program where
  rootIndex : Nat
  initialGenerated : Nat
  pop : PopBranch
  deadline : BitBranch
  acceptance : BitBranch
  reconstruction : Reconstruct.Program
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨0, 0, ⟨12, 65, 41⟩, ⟨17, 15⟩, ⟨31, 21⟩, Reconstruct.canonical⟩

/-- A consulted block has exactly one definition in this body. -/
def selectBlock := Reconstruct.selectBlock

def checkFixed (ls : List String) : Bool :=
  fixedSites.all fun block => selectBlock ls block.id == some block.body

def popPrefix : String :=
  "        _22 = discriminant(_20);\n        switchInt(move _22) -> [1: bb"

def readBitBranch (register : Nat) (text : String) : Option BitBranch := do
  let leading := "        switchInt(move _" ++ toString register ++ ") -> [0: bb"
  let ["", tails] := text.splitOn leading | none
  let [zero, tail] := tails.splitOn ", otherwise: bb" | none
  let [other, ""] := tail.splitOn "];\n" | none
  return ⟨← zero.toNat?, ← other.toNat?⟩

def readPopBranch (text : String) : Option PopBranch := do
  let ["", tails] := text.splitOn popPrefix | none
  let [yes, noAndOther] := tails.splitOn ", 0: bb" | none
  let [no, tail] := noAndOther.splitOn ", otherwise: bb" | none
  let [other, ""] := tail.splitOn "];\n" | none
  return ⟨← yes.toNat?, ← no.toNat?, ← other.toNat?⟩

def rootSuffix : String :=
  "_usize];\n        _17 = <VecDeque<usize> as From<[usize; 1]>>::from(move _18) -> [return: bb9, unwind unreachable];\n"

def readLiteral (leading suffix text : String) : Option Nat := do
  let ["", tail] := text.splitOn leading | none
  let [literal, ""] := tail.splitOn suffix | none
  literal.toNat?

/-- Decode the reached head sites before checking the supported control graph.
This intermediate form is useful for exercising altered decisions. -/
def decodeCandidate (mir : String) : Option Program := do
  let ls := rows mir
  let [entry] := ls.filter (·.startsWith "fn analysis::search_single(") | none
  let (body, _) ← readBody header (ls.dropWhile (· != entry))
  let captured := rows body
  if checkFixed captured then
    let root ← selectBlock captured 8 >>= readLiteral "        _18 = [const " rootSuffix
    let generated ← selectBlock captured 9 >>=
      readLiteral "        _19 = const " "_usize;\n        goto -> bb10;\n"
    let pop ← selectBlock captured 11 >>= readPopBranch
    let deadline ← selectBlock captured 14 >>= readBitBranch 24
    let accepted ← selectBlock captured 20 >>= readBitBranch 33
    let reconstruction ← Reconstruct.decodeCandidate mir
    return ⟨root, generated, pop, deadline, accepted, reconstruction⟩
  else none

/-- Only the checked graph is admitted. Timing-only calls on terminal paths
retain their fixed syntax and do not consume a deadline comparison. -/
def decode (mir : String) : Option Program := do
  let program ← decodeCandidate mir
  if program = canonical then some program else none

theorem decode_exact {mir : String} {program : Program}
    (decoded : decode mir = some program) : program = canonical := by
  unfold decode at decoded
  cases h : decodeCandidate mir with
  | none => simp [h] at decoded
  | some decodedProgram =>
    by_cases accepted : decodedProgram = canonical
    · simp [h, accepted] at decoded
      exact decoded.symm
    · simp [h, accepted] at decoded

/-- bb2 obtains the closed subset. bb3–bb7 and bb76–bb77 install the
cloned root and its visited key under the allocation and copy contracts.
bb8–bb9 supply the decoded queue index and generated count. -/
def seed (program : Program) {nfa : Nfa} (profile : Profile (.single nfa)) :
    Option (State (.single nfa)) := do
  let subset ← RustNfaStep.startSubset nfa profile.capacity
  let store : Store (.single nfa) := ⟨[⟨subset, none⟩], [subset], [program.rootIndex]⟩
  return ⟨store, program.initialGenerated, 0⟩

theorem seed_exact {nfa : Nfa} (profile : Profile (.single nfa)) :
    seed canonical profile = seedSpec profile := rfl

/-- bb17–bb20 read the popped node and branch on the NFA accepting call.
bb21–bb30 reconstruct and return the witness. bb31 enters expansion. -/
def afterAcceptance (program : Program) {nfa : Nfa} (id : Nat)
    (state : State (.single nfa)) : Option (Head (.single nfa)) := do
  let node ← nodeAt state.store id
  let accepted ← RustNfaSubset.accepting nfa node.key
  match program.acceptance.choose accepted with
  | 21 => do
    let word ← Reconstruct.reconstruct program.reconstruction state.store id
    return .halt ⟨.found word, state⟩
  | 31 => return .expand id state
  | _ => none

theorem after_acceptance_exact {nfa : Nfa} (id : Nat) (state : State (.single nfa)) :
    afterAcceptance canonical id state = (do
      let node ← nodeAt state.store id
      let accepted ← queryBad (.single nfa) node.key
      if accepted then
        let word ← Search.sourceReconstruct state.store id
        return .halt ⟨.found word, state⟩
      else
        return .expand id state) := by
  unfold afterAcceptance
  cases nodeAt state.store id with
  | none => rfl
  | some node =>
    change (RustNfaSubset.accepting nfa node.key >>= _) =
      (RustNfaSubset.accepting nfa node.key >>= _)
    cases RustNfaSubset.accepting nfa node.key with
    | none => rfl
    | some accepted =>
      cases accepted with
      | false => rfl
      | true => simp [canonical, BitBranch.choose, Reconstruct.reconstruct_exact]

/-- bb12–bb14 read elapsed time at the current index. The tested
duration is greater than or equal to the deadline when the bit is true. -/
def afterPoll (program : Program) {nfa : Nfa} (id deadline : Nat)
    (clock : ObservationSupply) (popped : State (.single nfa)) :
    Option (Head (.single nfa)) :=
  let late := decide (deadline ≤ clock popped.observations)
  let state := {popped with observations := popped.observations + 1}
  match program.deadline.choose late with
  | 15 => some (.halt ⟨.timeoutHead id, state⟩)
  | 17 => afterAcceptance program id state
  | _ => none

/-- bb10 pops the FIFO. The bb11 discriminant routes exhaustion directly
to bb65 and a present head to bb12, before lookup or acceptance. -/
def head (program : Program) {nfa : Nfa} (deadline : Nat)
    (clock : ObservationSupply) (fuel : Nat) (before : State (.single nfa)) :
    Option (Head (.single nfa)) :=
  match queuePop before.store with
  | none =>
    match program.pop.absent with
    | 65 => some (.halt ⟨.exhausted, before⟩)
    | _ => none
  | some (id, store) =>
    match fuel with
    | 0 => none
    | _ + 1 =>
      let popped := {before with store := store}
      match program.pop.present with
      | 12 => afterPoll program id deadline clock popped
      | 17 => afterAcceptance program id popped
      | _ => none

/-- Full equality before expansion or on return, including on malformed
abstract stores where a lookup can fail. The otherwise discriminant edge
is unreachable for the normal return of the queue operation. -/
theorem head_exact {nfa : Nfa} (deadline : Nat) (clock : ObservationSupply)
    (fuel : Nat) (before : State (.single nfa)) :
    head canonical deadline clock fuel before = headSpec deadline clock fuel before := by
  rw [head, headSpec]
  cases queuePop before.store with
  | none => rfl
  | some entry =>
    obtain ⟨id, store⟩ := entry
    cases fuel with
    | zero => rfl
    | succ fuel =>
      by_cases late : deadline ≤ clock before.observations
      · simp [canonical, afterPoll, BitBranch.choose, late, RustSearchExpand.poll]
      · simp [canonical, afterPoll, BitBranch.choose, late, RustSearchExpand.poll]
        exact after_acceptance_exact id ⟨store, before.generated, before.observations + 1⟩

namespace Controls

open RustSearchInit.Controls (noEdges side)

def sample (program : Program) (clock : ObservationSupply) :
    Option (Option (List Scalar) × Nat × List Nat) := do
  let initial ← seed program side
  match ← head program 5 clock 1 initial with
  | .halt ⟨.found word, after⟩ => return (some word, after.observations, after.store.queue)
  | .halt ⟨.timeoutHead _, after⟩ => return (none, after.observations, after.store.queue)
  | _ => none

theorem epsilon_after_poll :
    sample canonical (fun _ => 0) = some (some [], 1, []) := by decide +kernel

theorem epsilon_loses_at_deadline :
    sample canonical (fun _ => 5) = some (none, 1, []) := by decide +kernel

/-- A changed Some edge that bypasses the poll is observable on the
same epsilon graph at the deadline. -/
theorem acceptance_without_poll_changes_result :
    let program := {canonical with pop := {canonical.pop with present := 17}}
    sample program (fun _ => 5) = some (some [], 0, []) := by decide +kernel

theorem reversed_acceptance_changes_result :
    let program := {canonical with acceptance := ⟨21, 31⟩}
    sample program (fun _ => 0) = none := by decide +kernel

theorem exhaustion_keeps_observation (before : State (.single noEdges))
    (queueEmpty : before.store.queue = []) :
    head canonical 0 (fun _ => 100) 0 before = some (.halt ⟨.exhausted, before⟩) := by
  simp [head, queuePop, canonical, queueEmpty]

/-- The replacement leaves the affected block syntactically decodable.
The altered graph is excluded during admission. -/
def moveAcceptanceBeforePoll (text : String) : String :=
  text.replace (popPrefix ++ "12, 0: bb65, otherwise: bb41];")
    (popPrefix ++ "17, 0: bb65, otherwise: bb41];")

/-- Add a second elapsed call before returning from the empty-queue arm. -/
def addExhaustionPoll (text : String) : String :=
  text.replace
    "    bb65: {\n        _111 = BackendStatus::Exhausted;"
    ("    bb65: {\n        _27 = &_3;\n" ++
      "        _26 = Instant::elapsed(move _27) -> [return: bb78, unwind unreachable];\n" ++
      "    }\n\n    bb78: {\n        _111 = BackendStatus::Exhausted;")

end Controls

end RegexRel.SourceRelation.Checked.Unary
