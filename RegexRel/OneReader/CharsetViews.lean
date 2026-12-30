import RegexRel.OneReader.AlphabetUniverse
import RegexRel.OneReader.Intersection
import RegexRel.OneReader.Subtraction
import RegexRel.RustCharsetAlphabet

/-! Both captured alphabet wrappers materialize and retire a temporary
universe. Their first-party calls execute the separately checked MIR bodies. -/
namespace RegexRel.OneReader.CharsetViews

open LinkedBodies (Capture)
open RustCharsetPrimitives (alphabetIntervals u32Max)
open RustCharsetNormalize (Bounded)

def complementCapture : Capture := ⟨30663, 30675,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::complement(_1: &CharSet, _2: Alphabet) -> CharSet {",
  [([],
    "_5 = Alphabet::scalar_intervals(copy _2) -> [return: bb1, unwind unreachable];"),
   ([],
    "_4 = std::slice::<impl [Interval]>::to_vec(copy _5) -> [return: bb2, unwind unreachable];"),
   ([],
    "_3 = CharSet::from_u32_intervals(move _4) -> [return: bb3, unwind unreachable];"),
   (["_6 = &_3;"],
    "_0 = CharSet::subtract(move _6, copy _1) -> [return: bb4, unwind unreachable];"),
   ([],
    "drop(_3) -> [return: bb5, unwind unreachable];"),
   ([],
    "return;")]⟩

def clippedCapture : Capture := ⟨30701, 30710,
  "fn charset::<impl at src/charset.rs:26:1: 26:13>::clipped(_1: &CharSet, _2: Alphabet) -> CharSet {",
  [([],
    "_6 = Alphabet::scalar_intervals(copy _2) -> [return: bb1, unwind unreachable];"),
   ([],
    "_5 = std::slice::<impl [Interval]>::to_vec(copy _6) -> [return: bb2, unwind unreachable];"),
   ([],
    "_4 = CharSet::from_u32_intervals(move _5) -> [return: bb3, unwind unreachable];"),
   (["_3 = &_4;"],
    "_0 = CharSet::intersect(copy _1, copy _3) -> [return: bb4, unwind unreachable];"),
   ([],
    "drop(_4) -> [return: bb5, unwind unreachable];"),
   ([],
    "return;")]⟩

inductive Kind where | complement | clipped

private def Kind.capture : Kind → Capture
  | .complement => complementCapture
  | .clipped => clippedCapture
private def Kind.slice : Kind → Nat | .complement => 5 | .clipped => 6
private def Kind.vector : Kind → Nat | .complement => 4 | .clipped => 5
private def Kind.owner : Kind → Nat | .complement => 3 | .clipped => 4
private def Kind.borrow : Kind → Nat | .complement => 6 | .clipped => 3

private def arg (n : Nat) : Arg := .at ⟨n, []⟩
private def call (n : Nat) (name : String) (args : List Arg) (next : Nat) : End :=
  .call ⟨n, []⟩ name args next
private def scalarName := "Alphabet::scalar_intervals"
private def copyName := "std::slice::<impl [Interval]>::to_vec"
private def normalizeName := "CharSet::from_u32_intervals"
private def subtractName := "CharSet::subtract"
private def intersectName := "CharSet::intersect"

private def Kind.first (k : Kind) : Code := ⟨[], call k.slice scalarName [arg 2] 1⟩
private def Kind.second (k : Kind) : Code := ⟨[], call k.vector copyName [arg k.slice] 2⟩
private def Kind.third (k : Kind) : Code := ⟨[], call k.owner normalizeName [arg k.vector] 3⟩

private def Kind.operationCode : Kind → Code
  | .complement => ⟨[(⟨6, []⟩, .ref ⟨3, []⟩)], call 0 subtractName [arg 6,arg 1] 4⟩
  | .clipped => ⟨[(⟨3, []⟩, .ref ⟨4, []⟩)], call 0 intersectName [arg 1,arg 3] 4⟩

private def Kind.code (k : Kind) : List Code :=
  [k.first,k.second,k.third,k.operationCode,⟨[], .drop ⟨k.owner, []⟩ 5⟩,⟨[], .ret⟩]

private def Kind.binaryGate (k : Kind) : Array String → Bool :=
  match k with | .complement => Subtraction.check | .clipped => Intersection.check

def check (k : Kind) (image : Array String) : Bool :=
  k.capture.check image && decide (compile k.capture.text = some k.code) &&
    ScalarIntervals.check image && AlphabetUniverse.check image && k.binaryGate image

private def decodeInterval : Val → Option Interval
  | .node "Interval" [.nat lo,.nat hi] => some ⟨lo,hi⟩
  | _ => none

private theorem decodeIntervals (xs : List Interval) :
    xs.mapM (decodeInterval ∘ CharSets.interval) = some xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [CharSets.interval, decodeInterval, List.mapM_cons, ih]

private def readRef (s : Store) : Val → Option Val
  | .ref r path => sub (s r) path
  | _ => none

private def fromRef (s : Store) (r : Val) : Option (List Interval) := do
  let .node "CharSet" [.node "slice" entries] ← readRef s r | none
  entries.mapM decodeInterval

private def decodeAlphabet : Val → Option Alphabet
  | .node "Ascii" [] => some .ascii
  | .node "Unicode" [] => some .unicode
  | _ => none

private def base : Store := fun _ => .released

private def service (img : Array String) (fuel : Nat) (name : String)
    (args : List Val) (s : Store) : Option (Val × Store) :=
  if name = scalarName then
    match args with
    | [a] => do ScalarIntervals.invoke img s (← decodeAlphabet a)
    | _ => none
  else if name = copyName then
    match args with
    | [r] => do
      let .node "[]" entries ← readRef s r | none
      return (.node "slice" entries,s)
    | _ => none
  else if name = normalizeName then
    match args with
    | [v] => do
      let (out,.released) ← AlphabetUniverse.normalize img s v | none
      return (out,s)
    | _ => none
  else if name = subtractName then
    match args with
    | [l,r] => do
      let xs ← fromRef s l
      let ys ← fromRef s r
      return (← Subtraction.runChecked img base xs ys,s)
    | _ => none
  else if name = intersectName then
    match args with
    | [l,r] => do
      let xs ← fromRef s l
      let ys ← fromRef s r
      return (← Intersection.runChecked img base xs ys fuel,s)
    | _ => none
  else if name = "@drop" then
    match args with
    | [.ref _ [], .node "CharSet" [.node "slice" _]] => some (.node "()" [],s)
    | _ => none
  else none

private def world (image : Array String) (fuel : Nat) : World :=
  ⟨fun _ => 0,fun _ => none,service image fuel⟩

private def entry (s : Store) (xs : List Interval) (mode : Alphabet) : Store :=
  ((s.set 50 (CharSets.charset xs)).set 1 (.ref 50 [])).set 2 (ScalarIntervals.tag mode)

def observe (k : Kind) (s : Store) : Val × Val × Val × Option Val :=
  (s 0, s k.owner, s 50, load s ⟨k.borrow,[.deref,.field 0]⟩)

def runChecked (k : Kind) (img : Array String) (s : Store) (xs : List Interval)
    (mode : Alphabet) (fuel : Nat := 0) : Option (Val × Val × Val × Option Val) := do
  if !check k img then none else
    let code ← compile k.capture.text
    let t ← run (world img fuel) code 6 0 (entry s xs mode)
    return observe k t

private def afterScalar (k : Kind) (s : Store) (xs : List Interval) (mode : Alphabet) : Store :=
  (((entry s xs mode).set (ScalarIntervals.root mode) (ScalarIntervals.staticValue mode)).set
    k.slice (.ref (ScalarIntervals.root mode) []))

private def afterCopy (k : Kind) (s : Store) (xs : List Interval) (mode : Alphabet) : Store :=
  (afterScalar k s xs mode).set k.vector (CharSets.vector (alphabetIntervals mode))

private def domainFrame (k : Kind) (s : Store) (xs : List Interval) (mode : Alphabet) : Store :=
  (afterCopy k s xs mode).set k.owner (CharSets.charset (alphabetIntervals mode))

@[local simp] private theorem setSame (s : Store) (r : Nat) (v : Val) : s.set r v r = v := by
  simp [Store.set]

@[local simp] private theorem setOther (s : Store) {r j : Nat} (v : Val) (ne : j ≠ r) :
    s.set r v j = s j := by simp [Store.set, ne]

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private theorem boot (k : Kind) (s : Store) (xs : List Interval) (mode : Alphabet)
    (img : Array String) (fuel : Nat) (scalars : ScalarIntervals.check img = true)
    (normalizer : AlphabetUniverse.check img = true) :
    run (world img fuel) k.code 6 0 (entry s xs mode) =
      run (world img fuel) k.code 3 3 (domainFrame k s xs mode) := by
  have first : advance (world img fuel) k.first (entry s xs mode) =
      some (1,afterScalar k s xs mode) := by
    cases mode <;>
      simp [advance, Kind.first, End.next, assignAll, Arg.eval, load, store, locate, sub, put, call,
        arg, world, service, scalarName, entry, afterScalar, decodeAlphabet, ScalarIntervals.tag,
        ScalarIntervals.exact _ _ _ scalars]
  have copied : advance (world img fuel) k.second (afterScalar k s xs mode) =
      some (2,afterCopy k s xs mode) := by
    cases k <;> cases mode <;>
      simp [advance, Kind.second, Kind.slice, Kind.vector, End.next, assignAll, Arg.eval, load,
        store, locate, sub, put, call, arg, world, service, scalarName, copyName, entry,
        afterScalar, afterCopy, readRef, ScalarIntervals.root, ScalarIntervals.staticValue, CharSets.vector]
  have normalized : advance (world img fuel) k.third (afterCopy k s xs mode) =
      some (3,domainFrame k s xs mode) := by
    cases k <;>
      simp [advance, Kind.third, Kind.vector, Kind.owner, End.next, assignAll, Arg.eval, load,
        store, locate, sub, put, call, arg, world, service, scalarName, copyName, normalizeName,
        afterCopy, domainFrame, AlphabetUniverse.normalize_exact _ _ _ normalizer]
  rw [PushMerged.advanceRun (pc := 0) (k := 5) rfl (by simp [Kind.first, call]) first,
    PushMerged.advanceRun (pc := 1) (k := 4) rfl (by simp [Kind.second, call]) copied,
    PushMerged.advanceRun (pc := 2) (k := 3) rfl (by simp [Kind.third, call]) normalized]

private theorem prefix_exact (k : Kind) (img : Array String) (s : Store) (xs : List Interval)
    (mode : Alphabet) (fuel : Nat) (accepted : check k img = true) :
    runChecked k img s xs mode fuel =
      (run (world img fuel) k.code 3 3 (domainFrame k s xs mode)).map (observe k) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  unfold runChecked
  rw [show check k img = true from by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq]; exact accepted]
  rw [accepted.1.1.1.2]
  have enters := boot k s xs mode img fuel accepted.1.1.2 accepted.1.2
  change (run (world img fuel) k.code 6 0 (entry s xs mode)).bind
    (fun t => some (observe k t)) = _
  rw [enters]
  cases run (world img fuel) k.code 3 3 (domainFrame k s xs mode) <;> rfl

private theorem complement_tail (img : Array String) (s : Store) (xs : List Interval)
    (mode : Alphabet) (called : Subtraction.runChecked img base (alphabetIntervals mode) xs =
      some (CharSets.charset (RustCharsetAlphabet.complement mode xs))) :
    (run (world img 0) Kind.complement.code 3 3 (domainFrame .complement s xs mode)).map
      (observe .complement) =
      some (CharSets.charset (RustCharsetAlphabet.complement mode xs),
        .released, CharSets.charset xs, none) := by
  let t := domainFrame .complement s xs mode
  let out := CharSets.charset (RustCharsetAlphabet.complement mode xs)
  have done : advance (world img 0) Kind.complement.operationCode t =
      some (4,(t.set 6 (.ref 3 [])).set 0 out) := by
    cases mode <;>
      simp [advance, Kind.operationCode, End.next, assignAll, Rhs.eval, Arg.eval, load, store,
        locate, sub, put, arg, call, world, service, scalarName, copyName, normalizeName, subtractName,
        fromRef, readRef, decodeIntervals, CharSets.charset, CharSets.vector, t, out, domainFrame,
        afterCopy, afterScalar, entry, Kind.owner, Kind.vector, Kind.slice, ScalarIntervals.root, called]
  rw [PushMerged.advanceRun (pc := 3) (k := 2) rfl (by decide) done]
  cases mode <;> rfl

private theorem clipped_tail (img : Array String) (s : Store) (xs : List Interval)
    (mode : Alphabet) (fuel : Nat) (called : Intersection.runChecked img base xs (alphabetIntervals mode) fuel =
      some (CharSets.charset (RustCharsetAlphabet.clipped mode xs))) :
    (run (world img fuel) Kind.clipped.code 3 3 (domainFrame .clipped s xs mode)).map
      (observe .clipped) =
      some (CharSets.charset (RustCharsetAlphabet.clipped mode xs),
        .released, CharSets.charset xs, none) := by
  let t := domainFrame .clipped s xs mode
  let out := CharSets.charset (RustCharsetAlphabet.clipped mode xs)
  have done : advance (world img fuel) Kind.clipped.operationCode t =
      some (4,(t.set 3 (.ref 4 [])).set 0 out) := by
    cases mode <;>
      simp [advance, Kind.operationCode, End.next, assignAll, Rhs.eval, Arg.eval, load, store,
        locate, sub, put, arg, call, world, service, scalarName, copyName, normalizeName, subtractName,
        intersectName, fromRef, readRef, decodeIntervals, CharSets.charset, CharSets.vector, t, out,
        domainFrame, afterCopy, afterScalar, entry, Kind.owner, Kind.vector, Kind.slice, ScalarIntervals.root, called]
  rw [PushMerged.advanceRun (pc := 3) (k := 2) rfl (by decide) done]
  cases mode <;> rfl

theorem complement_exact (img : Array String) (s : Store) (xs : List Interval)
    (mode : Alphabet) (accepted : check .complement img = true) (bounded : Bounded u32Max xs) :
    runChecked .complement img s xs mode =
      some (CharSets.charset (RustCharsetAlphabet.complement mode xs),
        .released, CharSets.charset xs, none) := by
  rw [prefix_exact _ _ _ _ _ _ accepted]
  apply complement_tail
  exact Subtraction.exact img base (alphabetIntervals mode) xs (Bool.and_eq_true_iff.mp accepted).2 bounded

theorem clipped_exact (img : Array String) (s : Store) (xs : List Interval) (mode : Alphabet)
    (accepted : check .clipped img = true) (fits : xs.length < 2 ^ 64) :
    ∃ n, ∀ k, runChecked .clipped img s xs mode (n+k) =
      some (CharSets.charset (RustCharsetAlphabet.clipped mode xs),
        .released, CharSets.charset xs, none) := by
  have domainFits : (alphabetIntervals mode).length < 2 ^ 64 := by cases mode <;> decide
  obtain ⟨n,goal⟩ := Intersection.exact img (Bool.and_eq_true_iff.mp accepted).2 base
    xs (alphabetIntervals mode) fits domainFits
  refine ⟨n, fun k => ?_⟩
  rw [prefix_exact _ _ _ _ _ _ accepted]
  exact clipped_tail _ _ _ _ _ (goal k)

end RegexRel.OneReader.CharsetViews
