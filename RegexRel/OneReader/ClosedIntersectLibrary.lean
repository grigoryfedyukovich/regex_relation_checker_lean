import RegexRel.OneReader.IntersectionSteps

namespace RegexRel.OneReader.ClosedIntersectLibrary

def lenName := "Vec::<Interval>::len"
def indexName := "<Vec<Interval> as std::ops::Index<usize>>::index"

def readSlice (s : Store) (root : Nat) (path : List Nat) : Option (List Val) := do
  let .node "slice" fields ← sub (s root) path | none
  return fields

def call (name : String) (args : List Val) (s : Store) : Option (Val × Store) :=
  if name = lenName then
    match args with
    | [.ref root path] => (readSlice s root path).map (fun xs => (.nat xs.length,s))
    | _ => none
  else if name = indexName then
    match args with
    | [.ref root path,.nat i] => do
      let xs ← readSlice s root path
      guard (i < xs.length)
      return (.ref root (path++[i]),s)
    | _ => none
  else (Intersection.world Intersection.newCode).call name args s

/-- The installed intersection frame receives references through its own
caller. Slice operations retain the complete incoming field path. -/
def world : World := { Intersection.world Intersection.newCode with call := call }

theorem other {name : String} (len : name ≠ lenName) (index : name ≠ indexName)
    (args : List Val) (s : Store) :
    world.call name args s = (Intersection.world Intersection.newCode).call name args s := by
  simp [world,call,len,index]

theorem len {s : Store} {root : Nat} {path : List Nat} {xs : List Val}
    (read : sub (s root) path = some (.node "slice" xs)) :
    world.call lenName [.ref root path] s = some (.nat xs.length,s) := by
  simp [world,call,readSlice,read,Bind.bind,pure]

theorem index {s : Store} {root : Nat} {path : List Nat} {xs : List Val} {i : Nat}
    (read : sub (s root) path = some (.node "slice" xs)) (inside : i < xs.length) :
    world.call indexName [.ref root path,.nat i] s = some (.ref root (path++[i]),s) := by
  simp [world,call,indexName,lenName,readSlice,read,guard,inside,Bind.bind,pure]


theorem len_original (s : Store) (root : Nat) (xs : List Val)
    (held : s root = .node "CharSet" [.node "slice" xs]) :
    world.call lenName [.ref root [0]] s =
      (Intersection.world Intersection.newCode).call lenName [.ref root [0]] s := by
  have read : sub (s root) [0] = some (.node "slice" xs) := by rw [held]; rfl
  rw [len read]
  simp [lenName,Intersection.world,held,pure]

theorem index_original (s : Store) (root i : Nat) (xs : List Val)
    (held : s root = .node "CharSet" [.node "slice" xs]) :
    world.call indexName [.ref root [0],.nat i] s =
      (Intersection.world Intersection.newCode).call indexName [.ref root [0],.nat i] s := by
  simp [world,call,indexName,lenName,readSlice,held,sub,guard,Bind.bind,pure,Intersection.world]

end RegexRel.OneReader.ClosedIntersectLibrary
