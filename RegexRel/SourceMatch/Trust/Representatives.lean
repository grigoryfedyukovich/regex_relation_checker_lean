module

public import RegexRel.SourceMatch.Contains
public import RegexRel.SourceMatch.EpsilonPin
public import RegexRel.RustNfaRepresentatives

/-! The pinned representative generator and outgoing-label iterator. These
plans bind the exact local declarations, projection and callback operands,
successors and return edges. The borrow contract for the reached instance
of Borrow<CharSet> returns the referent, and Vec dereference returns its
elements in order. Slice and Vec iterator operations are interpreted by
ordered lists. Allocation, pointer alignment and normal returns from the
standard library are assumed. Numeric sort means nondecreasing permutation,
dedup removes adjacent equal numbers, and char::from_u32 recognizes precisely
the Unicode scalar values. CharSet::contains runs the already checked method
and predicate, selected from the same MIR. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Representatives

open RustAstAdapter (CheckedSet)
open RustNfaArena (Nfa Arena State Transition readState labelAdmitted)
open MatchRelA1MirDecode (Lookup)
open MatchRelA1MirCaptured (captured)
open SourceMatch.Artifact (readBody rows)

structure Program where
  upperIncrement : Nat
  lookup : Lookup
  deriving DecidableEq

def canonical : Program := ⟨1, captured⟩

inductive OutgoingPlan where
  | mapLabels
  deriving DecidableEq

def boundaryHeader : String := "fn alphabet_boundaries(_1: &[T]) -> Vec<u32> {"
def representativeHeader : String := "fn representative_chars(_1: &[T]) -> Vec<char> {"
def anyHeader : String := "fn representative_chars::{closure#0}(_1: &mut {closure@src/charset.rs:316:17: 316:21}, _2: &char) -> bool {"
def containsHeader : String := "fn representative_chars::{closure#0}::{closure#0}(_1: &mut {closure@src/charset.rs:316:38: 316:43}, _2: &T) -> bool {"
def intervalsHeader : String := "fn charset::<impl at src/charset.rs:26:1: 26:13>::intervals(_1: &CharSet) -> &[Interval] {"
def outgoingHeader : String := "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets(_1: &Nfa, _2: &[usize]) -> FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> {"
def outgoingRowHeader : String := "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}(_1: &mut {closure@src/nfa.rs:99:32: 99:47}, _2: &usize) -> std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}> {"
def outgoingLabelHeader : String := "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}::{closure#0}(_1: &mut {closure@src/nfa.rs:103:22: 103:34}, _2: &Transition) -> &CharSet {"

def boundaryBody : String := r###"fn alphabet_boundaries(_1: &[T]) -> Vec<u32> {
    debug sets => _1;
    let mut _0: std::vec::Vec<u32>;
    let mut _2: std::vec::Vec<u32>;
    let mut _3: std::boxed::Box<std::mem::MaybeUninit<[u32; 2]>>;
    let mut _4: std::slice::Iter<'_, T>;
    let mut _6: std::option::Option<&T>;
    let mut _7: &mut std::slice::Iter<'_, T>;
    let mut _8: isize;
    let mut _10: std::slice::Iter<'_, charset::Interval>;
    let mut _11: &[charset::Interval];
    let _12: &charset::CharSet;
    let mut _14: std::option::Option<&charset::Interval>;
    let mut _15: &mut std::slice::Iter<'_, charset::Interval>;
    let mut _16: isize;
    let _18: ();
    let mut _19: &mut std::vec::Vec<u32>;
    let mut _20: u32;
    let _21: ();
    let mut _22: &mut std::vec::Vec<u32>;
    let mut _23: u32;
    let mut _24: u32;
    let mut _25: (u32, bool);
    let _26: ();
    let mut _27: &mut [u32];
    let mut _28: &mut std::vec::Vec<u32>;
    let _29: ();
    let mut _30: &mut std::vec::Vec<u32>;
    let mut _31: *const std::mem::MaybeUninit<[u32; 2]>;
    let mut _32: *const ();
    let mut _33: usize;
    let mut _34: usize;
    let mut _35: usize;
    let mut _36: bool;
    let mut _37: *const ();
    let mut _38: usize;
    let mut _39: bool;
    let mut _40: bool;
    let mut _41: bool;
    let mut _42: bool;
    scope 1 {
        debug boundaries => _2;
        let mut _5: std::slice::Iter<'_, T>;
        scope 2 {
            debug iter => _5;
            let _9: &T;
            scope 3 {
                debug set => _9;
                let mut _13: std::slice::Iter<'_, charset::Interval>;
                scope 4 {
                    debug iter => _13;
                    let _17: &charset::Interval;
                    scope 5 {
                        debug interval => _17;
                    }
                }
            }
        }
    }

    bb0: {
        _3 = Box::<[u32; 2]>::new_uninit() -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _31 = copy (_3.0: std::ptr::Unique<std::mem::MaybeUninit<[u32; 2]>>) as *const std::mem::MaybeUninit<[u32; 2]> (BoxDerefTransmute);
        _32 = copy _31 as *const () (PtrToPtr);
        _33 = copy _32 as usize (Transmute);
        _34 = Sub(const <std::mem::MaybeUninit<[u32; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);
        _35 = BitAnd(copy _33, copy _34);
        _36 = Eq(copy _35, const 0_usize);
        assert(copy _36, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[u32; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _33) -> [success: bb20, unwind unreachable];
    }

    bb2: {
        _4 = <&[T] as IntoIterator>::into_iter(copy _1) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _5 = move _4;
        goto -> bb4;
    }

    bb4: {
        _7 = &mut _5;
        _6 = <std::slice::Iter<'_, T> as Iterator>::next(copy _7) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        _8 = discriminant(_6);
        switchInt(move _8) -> [0: bb8, 1: bb7, otherwise: bb6];
    }

    bb6: {
        unreachable;
    }

    bb7: {
        _9 = copy ((_6 as Some).0: &T);
        _12 = <T as Borrow<CharSet>>::borrow(copy _9) -> [return: bb9, unwind unreachable];
    }

    bb8: {
        _28 = &mut _2;
        _27 = <Vec<u32> as DerefMut>::deref_mut(move _28) -> [return: bb17, unwind unreachable];
    }

    bb9: {
        _11 = CharSet::intervals(copy _12) -> [return: bb10, unwind unreachable];
    }

    bb10: {
        _10 = <&[Interval] as IntoIterator>::into_iter(move _11) -> [return: bb11, unwind unreachable];
    }

    bb11: {
        _13 = move _10;
        goto -> bb12;
    }

    bb12: {
        _15 = &mut _13;
        _14 = <std::slice::Iter<'_, Interval> as Iterator>::next(copy _15) -> [return: bb13, unwind unreachable];
    }

    bb13: {
        _16 = discriminant(_14);
        switchInt(move _16) -> [0: bb4, 1: bb14, otherwise: bb6];
    }

    bb14: {
        _17 = copy ((_14 as Some).0: &charset::Interval);
        _19 = &mut _2;
        _20 = copy ((*_17).0: u32);
        _18 = Vec::<u32>::push(move _19, move _20) -> [return: bb15, unwind unreachable];
    }

    bb15: {
        _22 = &mut _2;
        _24 = copy ((*_17).1: u32);
        _25 = AddWithOverflow(copy _24, const 1_u32);
        assert(!move (_25.1: bool), "attempt to compute `{} + {}`, which would overflow", move _24, const 1_u32) -> [success: bb16, unwind unreachable];
    }

    bb16: {
        _23 = move (_25.0: u32);
        _21 = Vec::<u32>::push(move _22, move _23) -> [return: bb12, unwind unreachable];
    }

    bb17: {
        _26 = core::slice::<impl [u32]>::sort_unstable(copy _27) -> [return: bb18, unwind unreachable];
    }

    bb18: {
        _30 = &mut _2;
        _29 = Vec::<u32>::dedup(move _30) -> [return: bb19, unwind unreachable];
    }

    bb19: {
        _0 = move _2;
        return;
    }

    bb20: {
        _37 = copy _31 as *const () (PtrToPtr);
        _38 = copy _37 as usize (Transmute);
        _39 = Ne(const <std::mem::MaybeUninit<[u32; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);
        _40 = Eq(copy _38, const 0_usize);
        _41 = BitAnd(copy _40, copy _39);
        _42 = Not(copy _41);
        assert(copy _42, "null pointer dereference occurred") -> [success: bb21, unwind unreachable];
    }

    bb21: {
        (((*_31).1: std::mem::ManuallyDrop<[u32; 2]>).0: [u32; 2]) = [const 55296_u32, const 57344_u32];
        _2 = std::boxed::box_assume_init_into_vec_unsafe::<u32, 2>(copy _3) -> [return: bb2, unwind unreachable];
    }
}
"###

def representativeBody : String := r###"fn representative_chars(_1: &[T]) -> Vec<char> {
    debug sets => _1;
    let mut _0: std::vec::Vec<char>;
    let mut _2: std::iter::Filter<std::iter::FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {std::char::methods::<impl char>::from_u32}>, {closure@src/charset.rs:316:17: 316:21}>;
    let mut _3: std::iter::FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {std::char::methods::<impl char>::from_u32}>;
    let mut _4: std::vec::IntoIter<u32>;
    let mut _5: std::vec::Vec<u32>;
    let mut _6: {closure@src/charset.rs:316:17: 316:21};

    bb0: {
        _5 = alphabet_boundaries::<T>(copy _1) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _4 = <Vec<u32> as IntoIterator>::into_iter(move _5) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _3 = <std::vec::IntoIter<u32> as Iterator>::filter_map::<char, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>(move _4, char::methods::<impl char>::from_u32) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _6 = {closure@src/charset.rs:316:17: 316:21} { sets: copy _1 };
        _2 = <FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}> as Iterator>::filter::<{closure@src/charset.rs:316:17: 316:21}>(move _3, move _6) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        _0 = <Filter<FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>, {closure@src/charset.rs:316:17: 316:21}> as Iterator>::collect::<Vec<char>>(move _2) -> [return: bb5, unwind unreachable];
    }

    bb5: {
        return;
    }
}
"###

def anyBody : String := r###"fn representative_chars::{closure#0}(_1: &mut {closure@src/charset.rs:316:17: 316:21}, _2: &char) -> bool {
    debug ch => _2;
    debug sets => (*((*_1).0: &[T]));
    let mut _0: bool;
    let mut _3: &mut std::slice::Iter<'_, T>;
    let mut _4: std::slice::Iter<'_, T>;
    let mut _5: {closure@src/charset.rs:316:38: 316:43};
    let mut _6: &[T];

    bb0: {
        _6 = no_retag copy ((*_1).0: &[T]);
        _4 = core::slice::<impl [T]>::iter(copy _6) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _3 = &mut _4;
        _5 = {closure@src/charset.rs:316:38: 316:43} { ch: copy _2 };
        _0 = <std::slice::Iter<'_, T> as Iterator>::any::<{closure@src/charset.rs:316:38: 316:43}>(move _3, move _5) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        return;
    }
}
"###

def containsBody : String := r###"fn representative_chars::{closure#0}::{closure#0}(_1: &mut {closure@src/charset.rs:316:38: 316:43}, _2: &T) -> bool {
    debug set => _2;
    debug ch => (*((*_1).0: &char));
    let mut _0: bool;
    let _3: &charset::CharSet;
    let mut _4: char;
    let mut _5: &char;

    bb0: {
        _3 = <T as Borrow<CharSet>>::borrow(copy _2) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _5 = no_retag copy ((*_1).0: &char);
        _4 = copy (*_5);
        _0 = CharSet::contains(copy _3, move _4) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        return;
    }
}
"###

def intervalsBody : String := r###"fn charset::<impl at src/charset.rs:26:1: 26:13>::intervals(_1: &CharSet) -> &[Interval] {
    debug self => _1;
    let mut _0: &[charset::Interval];
    let _2: &std::vec::Vec<charset::Interval>;

    bb0: {
        _2 = &((*_1).0: std::vec::Vec<charset::Interval>);
        _0 = <Vec<Interval> as Deref>::deref(copy _2) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        return;
    }
}
"###

def outgoingBody : String := r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets(_1: &Nfa, _2: &[usize]) -> FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> {
    debug self => _1;
    debug subset => _2;
    let mut _0: std::iter::FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, nfa::Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>;
    let mut _3: std::slice::Iter<'_, usize>;
    let mut _4: {closure@src/nfa.rs:99:32: 99:47};

    bb0: {
        _3 = core::slice::<impl [usize]>::iter(copy _2) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _4 = {closure@src/nfa.rs:99:32: 99:47} { self: copy _1 };
        _0 = <std::slice::Iter<'_, usize> as Iterator>::flat_map::<std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>(move _3, move _4) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        return;
    }
}
"###

def outgoingRowBody : String := r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}(_1: &mut {closure@src/nfa.rs:99:32: 99:47}, _2: &usize) -> std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}> {
    debug state_id => _2;
    debug self => ((*_1).0: &nfa::Nfa);
    let mut _0: std::iter::Map<std::slice::Iter<'_, nfa::Transition>, {closure@src/nfa.rs:103:22: 103:34}>;
    let mut _3: std::slice::Iter<'_, nfa::Transition>;
    let _4: &[nfa::Transition];
    let mut _5: &std::vec::Vec<nfa::Transition>;
    let _6: &nfa::State;
    let mut _7: &std::vec::Vec<nfa::State>;
    let mut _8: usize;
    let mut _9: &nfa::Nfa;

    bb0: {
        _9 = no_retag copy ((*_1).0: &nfa::Nfa);
        _7 = &((*_9).0: std::vec::Vec<nfa::State>);
        _8 = copy (*_2);
        _6 = <Vec<State> as std::ops::Index<usize>>::index(move _7, move _8) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _5 = &((*_6).1: std::vec::Vec<nfa::Transition>);
        _4 = <Vec<Transition> as Deref>::deref(move _5) -> [return: bb2, unwind unreachable];
    }

    bb2: {
        _3 = core::slice::<impl [Transition]>::iter(copy _4) -> [return: bb3, unwind unreachable];
    }

    bb3: {
        _0 = <std::slice::Iter<'_, Transition> as Iterator>::map::<&CharSet, {closure@src/nfa.rs:103:22: 103:34}>(move _3, const ZeroSized: {closure@src/nfa.rs:103:22: 103:34}) -> [return: bb4, unwind unreachable];
    }

    bb4: {
        return;
    }
}
"###

def outgoingLabelBody : String := r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}::{closure#0}(_1: &mut {closure@src/nfa.rs:103:22: 103:34}, _2: &Transition) -> &CharSet {
    debug transition => _2;
    let mut _0: &charset::CharSet;

    bb0: {
        _0 = &((*_2).0: charset::CharSet);
        return;
    }
}
"###

def selectUnique (source : List String) (header : String) : Option String := do
  guard ((source.filter (· == header)).length == 1)
  let (body, _) ← readBody header (source.dropWhile (· != header))
  pure body

def decodeBoundary (text : String) : Option Nat :=
  if text == boundaryBody then some 1
  else if text == boundaryBody.replace "const 1_u32" "const 0_u32" then some 0
  else none

def decode (mir : String) : Option Program := do
  let source := rows mir
  let boundary ← selectUnique source boundaryHeader
  guard (selectUnique source representativeHeader == some representativeBody)
  guard (selectUnique source anyHeader == some anyBody)
  guard (selectUnique source containsHeader == some containsBody)
  guard (selectUnique source intervalsHeader == some intervalsBody)
  let increment ← decodeBoundary boundary
  let lookup ← (SourceMatch.Artifact.select mir).bind SourceMatch.Renderer.decode
  pure ⟨increment, lookup⟩

def decodeOutgoing (mir : String) : Option OutgoingPlan := do
  let source := rows mir
  guard (selectUnique source outgoingHeader == some outgoingBody)
  guard (selectUnique source outgoingRowHeader == some outgoingRowBody)
  guard (selectUnique source outgoingLabelHeader == some outgoingLabelBody)
  pure .mapLabels

/-- The two nested IntoIterator loops, composed after reading the admitted
interval slice from each borrowed label. An overflowing upper endpoint has
no normal continuation. -/
def endpoints (increment : Nat) : List Interval → Option (List Nat)
  | [] => some []
  | interval :: rest => do
    let upper := interval.hi + increment
    if upper < 2 ^ 32 then
      let tail ← endpoints increment rest
      pure (interval.lo :: upper :: tail)
    else none

def boundaries (p : Program) (labels : List CheckedSet) : Option (List Nat) := do
  let ends ← endpoints p.upperIncrement (labels.map Subtype.val).flatten
  let pushed := 0xD800 :: 0xE000 :: ends
  pure (RustNormalization.dedupAdjacent (· == ·) (RustNfaRepresentatives.sortBoundaries pushed))

def scalar (n : Nat) : Option Scalar :=
  if valid : IsScalar n then some ⟨n, valid⟩ else none

def hasLabel (lookup : Lookup) (letter : Scalar) : List CheckedSet → Option Bool
  | [] => some false
  | label :: rest =>
    match SourceMatch.Execution.runBody lookup label.val letter with
    | .ok true => some true
    | .ok false => hasLabel lookup letter rest
    | .error _ => none

def collect (lookup : Lookup) (labels : List CheckedSet) : List Nat → Option (List Nat)
  | [] => some []
  | n :: rest =>
    match scalar n with
    | none => collect lookup labels rest
    | some letter => do
      let present ← hasLabel lookup letter labels
      let tail ← collect lookup labels rest
      pure (if present then n :: tail else tail)

def execute (p : Program) (labels : List CheckedSet) : Option (List Nat) := do
  let sorted ← boundaries p labels
  collect p.lookup labels sorted

def run (mir : String) (labels : List CheckedSet) : Option (List Nat) :=
  (decode mir).bind (execute · labels)

def collectOutgoing (plan : OutgoingPlan) (arena : Arena) : List Nat → Option (List CheckedSet)
  | [] => some []
  | id :: rest => do
    let row ← readState arena id
    let labels := match plan with | .mapLabels => row.transitions.map Transition.label
    let tail ← collectOutgoing plan arena rest
    pure (labels ++ tail)

def runOutgoing (mir : String) (nfa : Nfa) (ids : List Nat) : Option (List CheckedSet) := do
  let plan ← decodeOutgoing mir
  collectOutgoing plan nfa.states ids

theorem endpoints_exact (items : List Interval)
    (fits : ∀ item ∈ items, item.hi + 1 < 2 ^ 32) :
    endpoints 1 items = some (items.flatMap fun interval => [interval.lo, interval.hi + 1]) := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
    have firstFits := fits first (by simp)
    have restFits : ∀ item ∈ rest, item.hi + 1 < 2 ^ 32 :=
      fun item present => fits item (List.mem_cons_of_mem _ present)
    simp only [endpoints, firstFits, ite_true, ih restFits, List.flatMap_cons]
    rfl

theorem boundaries_exact (labels : List CheckedSet)
    (fits : ∀ item ∈ (labels.map Subtype.val).flatten, item.hi + 1 < 2 ^ 32) :
    boundaries canonical labels = some (RustNfaRepresentatives.sortedBoundaries labels) := by
  change (endpoints 1 (labels.map Subtype.val).flatten >>= _) = _
  rw [endpoints_exact _ fits]
  rfl

theorem contains_exact (label : CheckedSet) (letter : Scalar) :
    SourceMatch.Execution.runBody captured label.val letter =
      .ok (RustIntervals.containsRaw label.val letter.val) := by
  rw [SourceMatch.Execution.simulation]
  exact (MatchRelA1MirRefine.translated_lookup_refines label letter).1

theorem hasLabel_exact (labels : List CheckedSet) (letter : Scalar) :
    hasLabel captured letter labels =
      some (labels.any fun label => RustIntervals.containsRaw label.val letter.val) := by
  induction labels with
  | nil => rfl
  | cons first rest ih =>
    rw [hasLabel, contains_exact, List.any_cons]
    cases RustIntervals.containsRaw first.val letter.val <;> simp only [ih, Bool.false_or, Bool.true_or]

theorem collect_exact (labels : List CheckedSet) (values : List Nat) :
    collect captured labels values = some (values.filter fun n =>
      decide (IsScalar n) && labels.any (fun label => RustIntervals.containsRaw label.val n)) := by
  induction values with
  | nil => rfl
  | cons first rest ih =>
    by_cases valid : IsScalar first
    · have bit : decide (IsScalar first) = true := decide_eq_true valid
      simp [collect, scalar, valid, hasLabel_exact, ih, List.filter_cons]
      rw [bit]
      rfl
    · simp [collect, scalar, valid, ih]

theorem execute_exact (labels : List CheckedSet) (admitted : ∀ label ∈ labels, labelAdmitted label = true) :
    execute canonical labels = some (RustNfaRepresentatives.representatives labels) := by
  have fits : ∀ item ∈ (labels.map Subtype.val).flatten, item.hi + 1 < 2 ^ 32 := by
    rintro item present
    obtain ⟨intervals, inSets, inIntervals⟩ := List.mem_flatten.mp present
    obtain ⟨label, inLabels, rfl⟩ := List.mem_map.mp inSets
    exact (RustNfaRepresentatives.endpoint_fits label (admitted label inLabels) item inIntervals).2.2
  unfold execute RustNfaRepresentatives.representatives
  rw [boundaries_exact labels fits]
  exact collect_exact labels (RustNfaRepresentatives.sortedBoundaries labels)

theorem run_exact {mir : String} (decoded : decode mir = some canonical)
    (labels : List CheckedSet) (admitted : ∀ label ∈ labels, labelAdmitted label = true) :
    run mir labels = some (RustNfaRepresentatives.representatives labels) := by
  rw [run, decoded]
  exact execute_exact labels admitted

theorem outgoing_exact (plan : OutgoingPlan) (arena : Arena) (ids : List Nat) :
    collectOutgoing plan arena ids =
      (RustNfaOutgoing.selectedRows arena ids).map RustNfaOutgoing.labels := by
  cases plan
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    cases found : readState arena id with
    | none => simp [collectOutgoing, RustNfaOutgoing.selectedRows, found]
    | some row =>
      simp only [collectOutgoing, RustNfaOutgoing.selectedRows, found, ih]
      cases RustNfaOutgoing.selectedRows arena rest <;> rfl

theorem runOutgoing_exact {mir : String} (decoded : decodeOutgoing mir = some .mapLabels)
    (nfa : Nfa) (ids : List Nat) :
    runOutgoing mir nfa ids = RustNfaOutgoing.outgoing nfa ids := by
  rw [runOutgoing, decoded]
  exact outgoing_exact .mapLabels nfa.states ids

/-- The existing epsilon interpreter accounts for LIFO expansion, set-before-
push and the ascending enumeration callback. Bind both bodies to this MIR. -/
def closureAdmitted (mir : String) : Bool :=
  let source := rows mir
  [NfaPin.body1, NfaPin.body2].all fun body =>
    selectUnique source body.signature == some body.render

def runClosure (mir : String) (nfa : Nfa) (slots : Nat) (initial : Epsilon.Initial) :
    Option (List Nat) :=
  if closureAdmitted mir then (Epsilon.call nfa slots initial).result else none

theorem runClosure_exact {mir : String} (admitted : closureAdmitted mir = true)
    (nfa : Nfa) (slots : Nat) (initial : Epsilon.Initial) :
    runClosure mir nfa slots initial = RustNfaSubset.closureSubset nfa slots initial.iter := by
  simpa [runClosure, admitted, Epsilon.call] using Epsilon.execute_eq nfa slots initial.iter

namespace Controls

def left : CheckedSet :=
  ⟨[⟨0x61, 0x62⟩], by simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩

def right : CheckedSet :=
  ⟨[⟨0x63, 0x66⟩], by simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩

theorem empty_labels : execute canonical [] = some [] := by decide +kernel

theorem adjacent_labels :
    execute canonical [left, right] = some [0x61, 0x63] := by decide +kernel

theorem different_input_orders :
    execute canonical [left, right, left] = execute canonical [right, left] := by decide +kernel

theorem omitted_upper_increment_is_observable :
    execute {canonical with upperIncrement := 0} [left, right] = some [0x61, 0x62, 0x63, 0x66] :=
  by decide +kernel

theorem epsilon_cycle :
    (Epsilon.call RustNfaClosure.Controls.cycle 4 (.owned #[1, 0, 1])).result = some [0, 1, 2] := by
  decide +kernel

end Controls

end RegexRel.SourceMatch.Trust.Representatives
