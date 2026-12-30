import RegexRel.OneReader.LinkedBodies
import RegexRel.RustCharsetIntersection

namespace RegexRel.OneReader.Intersection
open RustCharsetIntersection
open LinkedBodies (Capture)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
def newText : List (List String × String) := [(["_3 = Le(copy _1, copy _2);"], "switchInt(move _3) -> [0: bb1, otherwise: bb2];"),
 ([], "_4 = panic(const \"assertion failed: start <= end\") -> unwind unreachable;"),
 (["_0 = Interval { start: copy _1, end: copy _2 };"], "return;")]

def newCode: List Code := [{ body := [({ base := 3, path := [] }, Rhs.op "Le" [Arg.at { base := 1, path := [] }, Arg.at { base := 2, path := [] }])], last := End.switch (Arg.at { base := 3, path := [] }) [(0, 1)] (some 2) },
  { body := [], last := End.stop },
  { body := [({ base := 0, path := [] }, Rhs.make "Interval" [Arg.at { base := 1, path := [] }, Arg.at { base := 2, path := [] }])], last := End.ret }]
def newCapture : Capture := ⟨29140, 29147, "fn charset::<impl at src/charset.rs:10:1: 10:14>::new(_1: u32, _2: u32) -> Interval {", newText⟩

def mainText : List (List String × String) := [([], "_3 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"),
 (["_4 = const 0_usize;", "_5 = const 0_usize;"], "goto -> bb2;"),
 (["_7 = copy _4;", "_9 = &((*_1).0: std::vec::Vec<charset::Interval>);"],
  "_8 = Vec::<Interval>::len(move _9) -> [return: bb3, unwind unreachable];"),
 (["_6 = Lt(move _7, move _8);"], "switchInt(move _6) -> [0: bb18, otherwise: bb4];"),
 (["_11 = copy _5;", "_13 = &((*_2).0: std::vec::Vec<charset::Interval>);"],
  "_12 = Vec::<Interval>::len(move _13) -> [return: bb5, unwind unreachable];"),
 (["_10 = Lt(move _11, move _12);"], "switchInt(move _10) -> [0: bb18, otherwise: bb6];"),
 (["_16 = &((*_1).0: std::vec::Vec<charset::Interval>);", "_17 = copy _4;"],
  "_15 = <Vec<Interval> as std::ops::Index<usize>>::index(move _16, move _17) -> [return: bb7, unwind unreachable];"),
 (["_14 = copy (*_15);", "_20 = &((*_2).0: std::vec::Vec<charset::Interval>);", "_21 = copy _5;"],
  "_19 = <Vec<Interval> as std::ops::Index<usize>>::index(move _20, move _21) -> [return: bb8, unwind unreachable];"),
 (["_18 = copy (*_19);", "_23 = copy (_14.0: u32);", "_24 = copy (_18.0: u32);"],
  "_22 = <u32 as Ord>::max(move _23, move _24) -> [return: bb9, unwind unreachable];"),
 (["_26 = copy (_14.1: u32);", "_27 = copy (_18.1: u32);"],
  "_25 = <u32 as Ord>::min(move _26, move _27) -> [return: bb10, unwind unreachable];"),
 (["_28 = Le(copy _22, copy _25);"], "switchInt(move _28) -> [0: bb13, otherwise: bb11];"),
 (["_30 = &mut _3;"], "_31 = Interval::new(copy _22, copy _25) -> [return: bb12, unwind unreachable];"),
 ([], "_29 = Vec::<Interval>::push(move _30, move _31) -> [return: bb13, unwind unreachable];"),
 (["_33 = copy (_14.1: u32);", "_34 = copy (_18.1: u32);", "_32 = Lt(move _33, move _34);"],
  "switchInt(move _32) -> [0: bb16, otherwise: bb14];"),
 (["_35 = AddWithOverflow(copy _4, const 1_usize);"],
  "assert(!move (_35.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _4, const 1_usize) -> [success: bb15, unwind unreachable];"),
 (["_4 = move (_35.0: usize);"], "goto -> bb2;"),
 (["_36 = AddWithOverflow(copy _5, const 1_usize);"],
  "assert(!move (_36.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _5, const 1_usize) -> [success: bb17, unwind unreachable];"),
 (["_5 = move (_36.0: usize);"], "goto -> bb2;"),
 (["_37 = move _3;", "_0 = CharSet { intervals: move _37 };"], "return;")]

def mainCode: List Code := [{ body := [], last := End.call { base := 3, path := [] } "Vec::<Interval>::new" [] 1 },
  { body := [({ base := 4, path := [] }, Rhs.use (Arg.nat 0)), ({ base := 5, path := [] }, Rhs.use (Arg.nat 0))], last := End.goto 2 },
  { body := [({ base := 7, path := [] }, Rhs.use (Arg.at { base := 4, path := [] })), ({ base := 9, path := [] }, Rhs.ref { base := 1, path := [Step.deref, Step.field 0] })], last := End.call { base := 8, path := [] } "Vec::<Interval>::len" [Arg.at { base := 9, path := [] }] 3 },
  { body := [({ base := 6, path := [] }, Rhs.op "Lt" [Arg.at { base := 7, path := [] }, Arg.at { base := 8, path := [] }])], last := End.switch (Arg.at { base := 6, path := [] }) [(0, 18)] (some 4) },
  { body := [({ base := 11, path := [] }, Rhs.use (Arg.at { base := 5, path := [] })), ({ base := 13, path := [] }, Rhs.ref { base := 2, path := [Step.deref, Step.field 0] })], last := End.call { base := 12, path := [] } "Vec::<Interval>::len" [Arg.at { base := 13, path := [] }] 5 },
  { body := [({ base := 10, path := [] }, Rhs.op "Lt" [Arg.at { base := 11, path := [] }, Arg.at { base := 12, path := [] }])], last := End.switch (Arg.at { base := 10, path := [] }) [(0, 18)] (some 6) },
  { body := [({ base := 16, path := [] }, Rhs.ref { base := 1, path := [Step.deref, Step.field 0] }), ({ base := 17, path := [] }, Rhs.use (Arg.at { base := 4, path := [] }))], last := End.call { base := 15, path := [] } "<Vec<Interval> as std::ops::Index<usize>>::index" [Arg.at { base := 16, path := [] }, Arg.at { base := 17, path := [] }] 7 },
  { body := [({ base := 14, path := [] }, Rhs.use (Arg.at { base := 15, path := [Step.deref] })), ({ base := 20, path := [] }, Rhs.ref { base := 2, path := [Step.deref, Step.field 0] }), ({ base := 21, path := [] }, Rhs.use (Arg.at { base := 5, path := [] }))], last := End.call { base := 19, path := [] } "<Vec<Interval> as std::ops::Index<usize>>::index" [Arg.at { base := 20, path := [] }, Arg.at { base := 21, path := [] }] 8 },
  { body := [({ base := 18, path := [] }, Rhs.use (Arg.at { base := 19, path := [Step.deref] })), ({ base := 23, path := [] }, Rhs.use (Arg.at { base := 14, path := [Step.field 0] })), ({ base := 24, path := [] }, Rhs.use (Arg.at { base := 18, path := [Step.field 0] }))], last := End.call { base := 22, path := [] } "<u32 as Ord>::max" [Arg.at { base := 23, path := [] }, Arg.at { base := 24, path := [] }] 9 },
  { body := [({ base := 26, path := [] }, Rhs.use (Arg.at { base := 14, path := [Step.field 1] })), ({ base := 27, path := [] }, Rhs.use (Arg.at { base := 18, path := [Step.field 1] }))], last := End.call { base := 25, path := [] } "<u32 as Ord>::min" [Arg.at { base := 26, path := [] }, Arg.at { base := 27, path := [] }] 10 },
  { body := [({ base := 28, path := [] }, Rhs.op "Le" [Arg.at { base := 22, path := [] }, Arg.at { base := 25, path := [] }])], last := End.switch (Arg.at { base := 28, path := [] }) [(0, 13)] (some 11) },
  { body := [({ base := 30, path := [] }, Rhs.ref { base := 3, path := [] })], last := End.call { base := 31, path := [] } "Interval::new" [Arg.at { base := 22, path := [] }, Arg.at { base := 25, path := [] }] 12 },
  { body := [], last := End.call { base := 29, path := [] } "Vec::<Interval>::push" [Arg.at { base := 30, path := [] }, Arg.at { base := 31, path := [] }] 13 },
  { body := [({ base := 33, path := [] }, Rhs.use (Arg.at { base := 14, path := [Step.field 1] })), ({ base := 34, path := [] }, Rhs.use (Arg.at { base := 18, path := [Step.field 1] })), ({ base := 32, path := [] }, Rhs.op "Lt" [Arg.at { base := 33, path := [] }, Arg.at { base := 34, path := [] }])], last := End.switch (Arg.at { base := 32, path := [] }) [(0, 16)] (some 14) },
  { body := [({ base := 35, path := [] }, Rhs.wordOp "AddWithOverflow" 64 (Arg.at { base := 4, path := [] }) (Arg.nat 1))], last := End.check false (Arg.at { base := 35, path := [Step.field 1] }) 15 },
  { body := [({ base := 4, path := [] }, Rhs.use (Arg.at { base := 35, path := [Step.field 0] }))], last := End.goto 2 },
  { body := [({ base := 36, path := [] }, Rhs.wordOp "AddWithOverflow" 64 (Arg.at { base := 5, path := [] }) (Arg.nat 1))], last := End.check false (Arg.at { base := 36, path := [Step.field 1] }) 17 },
  { body := [({ base := 5, path := [] }, Rhs.use (Arg.at { base := 36, path := [Step.field 0] }))], last := End.goto 2 },
  { body := [({ base := 37, path := [] }, Rhs.use (Arg.at { base := 3, path := [] })), ({ base := 0, path := [] }, Rhs.make "CharSet" [Arg.at { base := 37, path := [] }])], last := End.ret }]
def mainCapture : Capture := ⟨30293, 30354, "fn charset::<impl at src/charset.rs:26:1: 26:13>::intersect(_1: &CharSet, _2: &CharSet) -> CharSet {", mainText⟩

def interval (a : Interval) : Val := .node "Interval" [.nat a.lo, .nat a.hi]
def vector (xs : List Interval) : Val := .node "slice" (xs.map interval)
def charset (xs : List Interval) : Val := .node "CharSet" [vector xs]
def construct (code : List Code) (s : Store) (lo hi : Nat) : Option Val :=
  let w : World := ⟨fun _ => 0, fun _ => none, fun _ _ _ => none⟩
  (run w code 2 0 ((s.set 1 (.nat lo)).set 2 (.nat hi))).map (· 0)

theorem construct_exact (s : Store) (lo hi : Nat) :
    construct newCode s lo hi = if lo ≤ hi then some (interval ⟨lo,hi⟩) else none := by
  by_cases h : lo ≤ hi <;>
    simp [construct, run, newCode, assignAll, Rhs.eval, Arg.eval, Store.set, load, locate,
      store, sub, put, binaryValue, binary, End.next, truth, h, interval]

def world (ctor : List Code) : World where
  tagNumber _ := 0
  const _ := none
  call name args s :=
    match name, args with
    | "Vec::<Interval>::new", [] => some (.node "slice" [],s)
    | "Vec::<Interval>::len", [.ref r [0]] => do
      let .node "CharSet" [.node "slice" xs] := s r | none
      return (.nat xs.length,s)
    | "<Vec<Interval> as std::ops::Index<usize>>::index", [.ref r [0], .nat i] => do
      let .node "CharSet" [.node "slice" xs] := s r | none
      guard (i < xs.length)
      return (.ref r [0,i],s)
    | "<u32 as Ord>::max", [.nat x, .nat y] => some (.nat (max x y),s)
    | "<u32 as Ord>::min", [.nat x, .nat y] => some (.nat (min x y),s)
    | "Interval::new", [.nat x, .nat y] => (construct ctor s x y).map (·,s)
    | "Vec::<Interval>::push", [.ref 3 [], v] => do
      let .node "slice" xs := s 3 | none
      return (.node "()" [], s.set 3 (.node "slice" (xs ++ [v])))
    | _, _ => none

def frame (s : Store) (x y : List Interval) : Store :=
  (((s.set 80 (charset x)).set 81 (charset y)).set 1 (.ref 80 [])).set 2 (.ref 81 [])

def check (img : Array String) : Bool :=
  (newCapture.check img && mainCapture.check img) &&
    (decide (compile newText = some newCode) && decide (compile mainText = some mainCode))

def runChecked (img : Array String) (s : Store) (x y : List Interval) (fuel : Nat) : Option Val := do
  guard (check img)
  let ctor ← compile newText
  let main ← compile mainText
  let t ← run (world ctor) main fuel 0 (frame s x y)
  return t 0

end RegexRel.OneReader.Intersection
