module

public import RegexRel.SourceRelation.Checked.Core

/-!
Both relation workers call the same generic predecessor traversal. Its
checked projection appends the letter field of each Some edge, follows the
parent field, and reverses at the None edge. The vector and final String
collection use their list and scalar-sequence contracts. No wall-clock or
allocation observations are modeled inside this projection.

The abstract interpreter bounds the walk by the arena size and rejects
nondecreasing parents or a nonzero root. These guards cover states outside
the admitted predecessor invariant. The Rust MIR instead uses its slice
bounds assertion and the typed Option discriminant.
-/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Reconstruct

open SourceMatch.Artifact (readBody rows)
open RustSearchMachine RustSearchStorage

def header : String :=
  "fn analysis::reconstruct(_1: &[analysis::SearchNode<K>], _2: usize) -> std::string::String {"

def fixedSites : List Pin.Block := [
  ⟨0, r###"        _3 = Vec::<char>::new() -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1, r###"        _4 = copy _2;
        _5 = PtrMetadata(copy _1);
        _6 = Lt(copy _4, copy _5);
        assert(move _6, "index out of bounds: the length is {} but the index is {}", move _5, copy _4) -> [success: bb2, unwind unreachable];
"###⟩,
  ⟨3, r###"        _8 = copy (((((*_1)[_4].1: std::option::Option<(usize, char)>) as Some).0: (usize, char)).0: usize);
        _9 = copy (((((*_1)[_4].1: std::option::Option<(usize, char)>) as Some).0: (usize, char)).1: char);
        _11 = &mut _3;
        _10 = Vec::<char>::push(move _11, copy _9) -> [return: bb4, unwind unreachable];
"###⟩,
  ⟨4, r###"        _2 = copy _8;
        goto -> bb1;
"###⟩,
  ⟨5, r###"        _14 = &mut _3;
        _13 = <Vec<char> as DerefMut>::deref_mut(move _14) -> [return: bb6, unwind unreachable];
"###⟩,
  ⟨7, r###"        _16 = move _3;
        _15 = <Vec<char> as IntoIterator>::into_iter(move _16) -> [return: bb8, unwind unreachable];
"###⟩,
  ⟨8, r###"        _0 = <std::vec::IntoIter<char> as Iterator>::collect::<std::string::String>(move _15) -> [return: bb9, unwind unreachable];
"###⟩,
  ⟨9, r###"        return;
"###⟩,
  ⟨10, r###"        unreachable;
"###⟩
]

/-- Ensure every consulted label has a single definition. -/
def selectBlock (ls : List String) (id : Nat) : Option String := do
  let block : Pin.Block := ⟨id, ""⟩
  if (ls.filter (· == block.marker)).length = 1 then
    block.select ls
  else none

structure Program where
  someParent : Nat
  root : Nat
  otherwise : Nat
  reverse : Bool
  deriving DecidableEq, Repr

def canonical : Program := ⟨3, 5, 10, true⟩

def branchStart : String :=
  "        _7 = discriminant(((*_1)[_4].1: std::option::Option<(usize, char)>));\n" ++
    "        switchInt(move _7) -> [1: bb"

def readBranch (text : String) : Option (Nat × Nat × Nat) := do
  let ["", rest] := text.splitOn branchStart | none
  let [yes, rest] := rest.splitOn ", 0: bb" | none
  let [no, rest] := rest.splitOn ", otherwise: bb" | none
  let [other, ""] := rest.splitOn "];\n" | none
  return (← yes.toNat?, ← no.toNat?, ← other.toNat?)

def reversal : String :=
  "        _12 = core::slice::<impl [char]>::reverse(copy _13) -> [return: bb7, unwind unreachable];\n"

def decodeCandidate (mir : String) : Option Program := do
  let ls := rows mir
  let [entry] := ls.filter (·.startsWith "fn analysis::reconstruct(") | none
  let (body, _) ← readBody header (ls.dropWhile (· != entry))
  let captured := rows body
  if fixedSites.all (fun site => selectBlock captured site.id == some site.body) then
    let (yes, no, other) ← selectBlock captured 2 >>= readBranch
    let op ← selectBlock captured 6
    if op = reversal then
      return ⟨yes, no, other, true⟩
    else if op = "        goto -> bb7;\n" then
      return ⟨yes, no, other, false⟩
    else none
  else none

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

/-- Decode bb2 using a typed Option. The otherwise edge cannot be reached.
A Some edge supplies the two operands checked in bb3. The root exit runs
the operation decoded from bb6. -/
def walkWith (program : Program) (guarded : Bool) {query : Query} (store : Store query) :
    Nat → Nat → List Scalar → Option (List Scalar)
  | 0, _, _ => none
  | fuel + 1, id, reversed => do
    let node ← nodeAt store id
    match node.incoming with
    | some (parent, letter) =>
      if program.someParent = 3 ∧ (guarded = false ∨ parent < id) then
        walkWith program guarded store fuel parent (reversed ++ [letter])
      else none
    | none =>
      if program.root = 5 ∧ (guarded = false ∨ id = 0) then
        some (if program.reverse then reversed.reverse else reversed)
      else none

def reconstruct (program : Program) {query : Query} (store : Store query) (id : Nat) :
    Option (List Scalar) :=
  walkWith program true store store.nodes.length id []

theorem walk_exact {query : Query} (store : Store query) (fuel id : Nat) (reversed : List Scalar) :
    walkWith canonical true store fuel id reversed = Search.collectReversed store fuel id reversed := by
  induction fuel generalizing id reversed with
  | zero => rfl
  | succ fuel ih =>
    rw [walkWith, Search.collectReversed]
    cases nodeAt store id with
    | none => rfl
    | some node =>
      cases incoming : node.incoming with
      | none => simp [incoming, canonical]
      | some edge =>
        obtain ⟨parent, letter⟩ := edge
        by_cases earlier : parent < id
        · simpa [incoming, canonical, earlier] using ih parent (reversed ++ [letter])
        · simp [incoming, canonical, earlier]

theorem reconstruct_exact {query : Query} (store : Store query) (id : Nat) :
    reconstruct canonical store id = Search.sourceReconstruct store id :=
  walk_exact store store.nodes.length id []

/-- On the predecessor invariant the guarded walk takes exactly the same
decoded branches as the MIR walk for every available step budget. -/
theorem guards_redundant {query : Query} (program : Program) (store : Store query)
    (parents : RustSearchWitness.ParentWF store) (fuel id : Nat) (reversed : List Scalar) :
    walkWith program true store fuel id reversed = walkWith program false store fuel id reversed := by
  induction fuel generalizing id reversed with
  | zero => rfl
  | succ fuel ih =>
    rw [walkWith, walkWith]
    cases read : nodeAt store id with
    | none => rfl
    | some node =>
      cases id with
      | zero => simp [parents.root node read]
      | succ id =>
        obtain ⟨parent, letter, incoming, smaller⟩ :=
          parents.child (id + 1) node (Nat.zero_lt_succ _) read
        simp [incoming, smaller, ih]

theorem reconstruct_admitted {query : Query} (store : Store query)
    (parents : RustSearchWitness.ParentWF store) (id : Nat) (inRange : id < store.nodes.length) :
    ∃ word, walkWith canonical false store store.nodes.length id [] = some word ∧
      RustSearchWitness.Chain store id word ∧ word.length ≤ id := by
  rw [← guards_redundant canonical store parents]
  change ∃ word, reconstruct canonical store id = some word ∧
    RustSearchWitness.Chain store id word ∧ word.length ≤ id
  rw [reconstruct_exact, Search.source_reconstruct_exact]
  exact RustSearchWitness.reconstruct_admitted store parents id inRange

namespace Controls

open RustSearchWitness.Controls (ascii)
open RustSearchInit.Controls (noEdges)

def snow := RustDebugChar.ofChar '雪'

def arena : Store (.single noEdges) :=
  ⟨[⟨[0], none⟩, ⟨[0], some (0, ascii)⟩, ⟨[0], some (1, snow)⟩], [[0]], []⟩

theorem omission_of_reverse_changes_word :
    reconstruct canonical arena 2 = some [ascii, snow] ∧
      reconstruct {canonical with reverse := false} arena 2 = some [snow, ascii] := by
  decide +kernel

def omitReverse (text : String) : String :=
  text.replace reversal "        goto -> bb7;\n"

end Controls

end RegexRel.SourceRelation.Checked.Reconstruct
