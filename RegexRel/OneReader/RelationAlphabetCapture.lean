import RegexRel.OneReader.CharSets
import RegexRel.OneReader.ReportHelpers
import RegexRel.RustNfaRepresentatives

/-! Shared representative alphabet bodies from the pinned image. -/
namespace RegexRel.OneReader.RelationAlphabetCapture
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def boundariesCapture : Capture := ⟨31508, 31568,
  "fn alphabet_boundaries(_1: &[T]) -> Vec<u32> {",
  [([], "_3 = Box::<[u32; 2]>::new_uninit() -> [return: bb1, unwind unreachable];"),
   (["_31 = copy (_3.0: std::ptr::Unique<std::mem::MaybeUninit<[u32; 2]>>) as *const std::mem::MaybeUninit<[u32; 2]> (BoxDerefTransmute);", "_32 = copy _31 as *const () (PtrToPtr);", "_33 = copy _32 as usize (Transmute);", "_34 = Sub(const <std::mem::MaybeUninit<[u32; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);", "_35 = BitAnd(copy _33, copy _34);", "_36 = Eq(copy _35, const 0_usize);"], "assert(copy _36, \"misaligned pointer dereference: address must be a multiple of {} but is {}\", const <std::mem::MaybeUninit<[u32; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _33) -> [success: bb20, unwind unreachable];"),
   ([], "_4 = <&[T] as IntoIterator>::into_iter(copy _1) -> [return: bb3, unwind unreachable];"),
   (["_5 = move _4;"], "goto -> bb4;"),
   (["_7 = &mut _5;"], "_6 = <std::slice::Iter<'_, T> as Iterator>::next(copy _7) -> [return: bb5, unwind unreachable];"),
   (["_8 = discriminant(_6);"], "switchInt(move _8) -> [0: bb8, 1: bb7, otherwise: bb6];"),
   ([], "unreachable;"),
   (["_9 = copy ((_6 as Some).0: &T);"], "_12 = <T as Borrow<CharSet>>::borrow(copy _9) -> [return: bb9, unwind unreachable];"),
   (["_28 = &mut _2;"], "_27 = <Vec<u32> as DerefMut>::deref_mut(move _28) -> [return: bb17, unwind unreachable];"),
   ([], "_11 = CharSet::intervals(copy _12) -> [return: bb10, unwind unreachable];"),
   ([], "_10 = <&[Interval] as IntoIterator>::into_iter(move _11) -> [return: bb11, unwind unreachable];"),
   (["_13 = move _10;"], "goto -> bb12;"),
   (["_15 = &mut _13;"], "_14 = <std::slice::Iter<'_, Interval> as Iterator>::next(copy _15) -> [return: bb13, unwind unreachable];"),
   (["_16 = discriminant(_14);"], "switchInt(move _16) -> [0: bb4, 1: bb14, otherwise: bb6];"),
   (["_17 = copy ((_14 as Some).0: &charset::Interval);", "_19 = &mut _2;", "_20 = copy ((*_17).0: u32);"], "_18 = Vec::<u32>::push(move _19, move _20) -> [return: bb15, unwind unreachable];"),
   (["_22 = &mut _2;", "_24 = copy ((*_17).1: u32);", "_25 = AddWithOverflow(copy _24, const 1_u32);"], "assert(!move (_25.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _24, const 1_u32) -> [success: bb16, unwind unreachable];"),
   (["_23 = move (_25.0: u32);"], "_21 = Vec::<u32>::push(move _22, move _23) -> [return: bb12, unwind unreachable];"),
   ([], "_26 = core::slice::<impl [u32]>::sort_unstable(copy _27) -> [return: bb18, unwind unreachable];"),
   (["_30 = &mut _2;"], "_29 = Vec::<u32>::dedup(move _30) -> [return: bb19, unwind unreachable];"),
   (["_0 = move _2;"], "return;"),
   (["_37 = copy _31 as *const () (PtrToPtr);", "_38 = copy _37 as usize (Transmute);", "_39 = Ne(const <std::mem::MaybeUninit<[u32; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);", "_40 = Eq(copy _38, const 0_usize);", "_41 = BitAnd(copy _40, copy _39);", "_42 = Not(copy _41);"], "assert(copy _42, \"null pointer dereference occurred\") -> [success: bb21, unwind unreachable];"),
   (["(((*_31).1: std::mem::ManuallyDrop<[u32; 2]>).0: [u32; 2]) = [const 55296_u32, const 57344_u32];"], "_2 = std::boxed::box_assume_init_into_vec_unsafe::<u32, 2>(copy _3) -> [return: bb2, unwind unreachable];")]⟩
def boundariesCode : List Code :=
  [{ body := [], last := End.call { base := 3, path := [] } "Box::<[u32; 2]>::new_uninit" [] 1 },
   { body := [({ base := 31, path := [] },
               Rhs.cast
                 (Cast.boxDeref "std::mem::MaybeUninit<[u32; 2]>")
                 (Arg.at { base := 3, path := [Step.field 0] })),
              ({ base := 32, path := [] },
               Rhs.cast
                 (Cast.erasePointer)
                 (Arg.at { base := 31, path := [] })),
              ({ base := 33, path := [] },
               Rhs.cast
                 (Cast.pointerAddress)
                 (Arg.at { base := 32, path := [] })),
              ({ base := 34, path := [] },
               Rhs.wordOp
                 "Sub"
                 64
                 (Arg.alignment "std::mem::MaybeUninit<[u32; 2]>")
                 (Arg.nat 1)),
              ({ base := 35, path := [] },
               Rhs.op
                 "BitAnd"
                 [Arg.at { base := 33, path := [] },
                  Arg.at { base := 34, path := [] }]),
              ({ base := 36, path := [] },
               Rhs.op
                 "Eq"
                 [Arg.at { base := 35, path := [] }, Arg.nat 0])],
     last := End.check true (Arg.at { base := 36, path := [] }) 20 },
   { body := [],
     last := End.call
               { base := 4, path := [] }
               "<&[T] as IntoIterator>::into_iter"
               [Arg.at { base := 1, path := [] }]
               3 },
   { body := [({ base := 5, path := [] },
               Rhs.use (Arg.at { base := 4, path := [] }))],
     last := End.goto 4 },
   { body := [({ base := 7, path := [] }, Rhs.ref { base := 5, path := [] })],
     last := End.call
               { base := 6, path := [] }
               "<std::slice::Iter<'_, T> as Iterator>::next"
               [Arg.at { base := 7, path := [] }]
               5 },
   { body := [({ base := 8, path := [] }, Rhs.disc { base := 6, path := [] })],
     last := End.switch
               (Arg.at { base := 8, path := [] })
               [(0, 8), (1, 7)]
               (some 6) },
   { body := [], last := End.stop },
   { body := [({ base := 9, path := [] },
               Rhs.use
                 (Arg.at
                   { base := 6, path := [Step.variant "Some", Step.field 0] }))],
     last := End.call
               { base := 12, path := [] }
               "<T as Borrow<CharSet>>::borrow"
               [Arg.at { base := 9, path := [] }]
               9 },
   { body := [({ base := 28, path := [] }, Rhs.ref { base := 2, path := [] })],
     last := End.call
               { base := 27, path := [] }
               "<Vec<u32> as DerefMut>::deref_mut"
               [Arg.at { base := 28, path := [] }]
               17 },
   { body := [],
     last := End.call
               { base := 11, path := [] }
               "CharSet::intervals"
               [Arg.at { base := 12, path := [] }]
               10 },
   { body := [],
     last := End.call
               { base := 10, path := [] }
               "<&[Interval] as IntoIterator>::into_iter"
               [Arg.at { base := 11, path := [] }]
               11 },
   { body := [({ base := 13, path := [] },
               Rhs.use (Arg.at { base := 10, path := [] }))],
     last := End.goto 12 },
   { body := [({ base := 15, path := [] }, Rhs.ref { base := 13, path := [] })],
     last := End.call
               { base := 14, path := [] }
               "<std::slice::Iter<'_, Interval> as Iterator>::next"
               [Arg.at { base := 15, path := [] }]
               13 },
   { body := [({ base := 16, path := [] }, Rhs.disc { base := 14, path := [] })],
     last := End.switch
               (Arg.at { base := 16, path := [] })
               [(0, 4), (1, 14)]
               (some 6) },
   { body := [({ base := 17, path := [] },
               Rhs.use
                 (Arg.at
                   { base := 14, path := [Step.variant "Some", Step.field 0] })),
              ({ base := 19, path := [] }, Rhs.ref { base := 2, path := [] }),
              ({ base := 20, path := [] },
               Rhs.use
                 (Arg.at
                   { base := 17, path := [Step.deref, Step.field 0] }))],
     last := End.call
               { base := 18, path := [] }
               "Vec::<u32>::push"
               [Arg.at { base := 19, path := [] },
                Arg.at { base := 20, path := [] }]
               15 },
   { body := [({ base := 22, path := [] }, Rhs.ref { base := 2, path := [] }),
              ({ base := 24, path := [] },
               Rhs.use
                 (Arg.at
                   { base := 17, path := [Step.deref, Step.field 1] })),
              ({ base := 25, path := [] },
               Rhs.wordOp
                 "AddWithOverflow"
                 32
                 (Arg.at { base := 24, path := [] })
                 (Arg.nat 1))],
     last := End.check
               false
               (Arg.at { base := 25, path := [Step.field 1] })
               16 },
   { body := [({ base := 23, path := [] },
               Rhs.use
                 (Arg.at { base := 25, path := [Step.field 0] }))],
     last := End.call
               { base := 21, path := [] }
               "Vec::<u32>::push"
               [Arg.at { base := 22, path := [] },
                Arg.at { base := 23, path := [] }]
               12 },
   { body := [],
     last := End.call
               { base := 26, path := [] }
               "core::slice::<impl [u32]>::sort_unstable"
               [Arg.at { base := 27, path := [] }]
               18 },
   { body := [({ base := 30, path := [] }, Rhs.ref { base := 2, path := [] })],
     last := End.call
               { base := 29, path := [] }
               "Vec::<u32>::dedup"
               [Arg.at { base := 30, path := [] }]
               19 },
   { body := [({ base := 0, path := [] },
               Rhs.use (Arg.at { base := 2, path := [] }))],
     last := End.ret },
   { body := [({ base := 37, path := [] },
               Rhs.cast
                 (Cast.erasePointer)
                 (Arg.at { base := 31, path := [] })),
              ({ base := 38, path := [] },
               Rhs.cast
                 (Cast.pointerAddress)
                 (Arg.at { base := 37, path := [] })),
              ({ base := 39, path := [] },
               Rhs.op
                 "Ne"
                 [Arg.size "std::mem::MaybeUninit<[u32; 2]>", Arg.nat 0]),
              ({ base := 40, path := [] },
               Rhs.op
                 "Eq"
                 [Arg.at { base := 38, path := [] }, Arg.nat 0]),
              ({ base := 41, path := [] },
               Rhs.op
                 "BitAnd"
                 [Arg.at { base := 40, path := [] },
                  Arg.at { base := 39, path := [] }]),
              ({ base := 42, path := [] },
               Rhs.op "Not" [Arg.at { base := 41, path := [] }])],
     last := End.check true (Arg.at { base := 42, path := [] }) 21 },
   { body := [({ base := 31,
                 path := [Step.deref,
                          Step.field 1,
                          Step.field 0] },
               Rhs.make "[]" [Arg.nat 55296, Arg.nat 57344])],
     last := End.call
               { base := 2, path := [] }
               "std::boxed::box_assume_init_into_vec_unsafe::<u32, 2>"
               [Arg.at { base := 3, path := [] }]
               2 }]
#guard boundariesCode.length == 22
#guard decide (compile boundariesCapture.text = some boundariesCode)
def boundariesBody : CheckedBody := ⟨boundariesCapture,boundariesCode⟩

def representativesCapture : Capture := ⟨31687, 31696,
  "fn representative_chars(_1: &[T]) -> Vec<char> {",
  [([], "_5 = alphabet_boundaries::<T>(copy _1) -> [return: bb1, unwind unreachable];"),
   ([], "_4 = <Vec<u32> as IntoIterator>::into_iter(move _5) -> [return: bb2, unwind unreachable];"),
   ([], "_3 = <std::vec::IntoIter<u32> as Iterator>::filter_map::<char, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>(move _4, char::methods::<impl char>::from_u32) -> [return: bb3, unwind unreachable];"),
   (["_6 = {closure@src/charset.rs:316:17: 316:21} { sets: copy _1 };"], "_2 = <FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}> as Iterator>::filter::<{closure@src/charset.rs:316:17: 316:21}>(move _3, move _6) -> [return: bb4, unwind unreachable];"),
   ([], "_0 = <Filter<FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>, {closure@src/charset.rs:316:17: 316:21}> as Iterator>::collect::<Vec<char>>(move _2) -> [return: bb5, unwind unreachable];"),
   ([], "return;")]⟩
def representativesCode : List Code :=
  [{ body := [],
     last := End.call
               { base := 5, path := [] }
               "alphabet_boundaries::<T>"
               [Arg.at { base := 1, path := [] }]
               1 },
   { body := [],
     last := End.call
               { base := 4, path := [] }
               "<Vec<u32> as IntoIterator>::into_iter"
               [Arg.at { base := 5, path := [] }]
               2 },
   { body := [],
     last := End.call
               { base := 3, path := [] }
               "<std::vec::IntoIter<u32> as Iterator>::filter_map::<char, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>"
               [Arg.at { base := 4, path := [] },
                Arg.named "char::methods::<impl char>::from_u32"]
               3 },
   { body := [({ base := 6, path := [] },
               Rhs.make
                 "{closure@src/charset.rs:316:17: 316:21}"
                 [Arg.at { base := 1, path := [] }])],
     last := End.call
               { base := 2, path := [] }
               "<FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}> as Iterator>::filter::<{closure@src/charset.rs:316:17: 316:21}>"
               [Arg.at { base := 3, path := [] }, Arg.at { base := 6, path := [] }]
               4 },
   { body := [],
     last := End.call
               { base := 0, path := [] }
               "<Filter<FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>, {closure@src/charset.rs:316:17: 316:21}> as Iterator>::collect::<Vec<char>>"
               [Arg.at { base := 2, path := [] }]
               5 },
   { body := [], last := End.ret }]
#guard representativesCode.length == 6
#guard decide (compile representativesCapture.text = some representativesCode)
def representativesBody : CheckedBody := ⟨representativesCapture,representativesCode⟩

def filterCapture : Capture := ⟨31722, 31731,
  "fn representative_chars::{closure#0}(_1: &mut {closure@src/charset.rs:316:17: 316:21}, _2: &char) -> bool {",
  [(["_6 = no_retag copy ((*_1).0: &[T]);"], "_4 = core::slice::<impl [T]>::iter(copy _6) -> [return: bb1, unwind unreachable];"),
   (["_3 = &mut _4;", "_5 = {closure@src/charset.rs:316:38: 316:43} { ch: copy _2 };"], "_0 = <std::slice::Iter<'_, T> as Iterator>::any::<{closure@src/charset.rs:316:38: 316:43}>(move _3, move _5) -> [return: bb2, unwind unreachable];"),
   ([], "return;")]⟩
def filterCode : List Code :=
  [{ body := [({ base := 6, path := [] },
               Rhs.use
                 (Arg.at
                   { base := 1, path := [Step.deref, Step.field 0] }))],
     last := End.call
               { base := 4, path := [] }
               "core::slice::<impl [T]>::iter"
               [Arg.at { base := 6, path := [] }]
               1 },
   { body := [({ base := 3, path := [] }, Rhs.ref { base := 4, path := [] }),
              ({ base := 5, path := [] },
               Rhs.make
                 "{closure@src/charset.rs:316:38: 316:43}"
                 [Arg.at { base := 2, path := [] }])],
     last := End.call
               { base := 0, path := [] }
               "<std::slice::Iter<'_, T> as Iterator>::any::<{closure@src/charset.rs:316:38: 316:43}>"
               [Arg.at { base := 3, path := [] }, Arg.at { base := 5, path := [] }]
               2 },
   { body := [], last := End.ret }]
#guard filterCode.length == 3
#guard decide (compile filterCapture.text = some filterCode)
def filterBody : CheckedBody := ⟨filterCapture,filterCode⟩

def containsCapture : Capture := ⟨31747, 31755,
  "fn representative_chars::{closure#0}::{closure#0}(_1: &mut {closure@src/charset.rs:316:38: 316:43}, _2: &T) -> bool {",
  [([], "_3 = <T as Borrow<CharSet>>::borrow(copy _2) -> [return: bb1, unwind unreachable];"),
   (["_5 = no_retag copy ((*_1).0: &char);", "_4 = copy (*_5);"], "_0 = CharSet::contains(copy _3, move _4) -> [return: bb2, unwind unreachable];"),
   ([], "return;")]⟩
def containsCode : List Code :=
  [{ body := [],
     last := End.call
               { base := 3, path := [] }
               "<T as Borrow<CharSet>>::borrow"
               [Arg.at { base := 2, path := [] }]
               1 },
   { body := [({ base := 5, path := [] },
               Rhs.use
                 (Arg.at
                   { base := 1, path := [Step.deref, Step.field 0] })),
              ({ base := 4, path := [] },
               Rhs.use
                 (Arg.at { base := 5, path := [Step.deref] }))],
     last := End.call
               { base := 0, path := [] }
               "CharSet::contains"
               [Arg.at { base := 3, path := [] }, Arg.at { base := 4, path := [] }]
               2 },
   { body := [], last := End.ret }]
#guard containsCode.length == 3
#guard decide (compile containsCapture.text = some containsCode)
def containsBody : CheckedBody := ⟨containsCapture,containsCode⟩

end RegexRel.OneReader.RelationAlphabetCapture
