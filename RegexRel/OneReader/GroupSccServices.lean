import RegexRel.OneReader.ParserGroupLowered

/-! Reusable value-library equalities for symbolic concat/alt proof steps.
The statements are reductions of the existing value service, not new
contracts; the caller supplies the actual held slice and reference. -/
namespace RegexRel.OneReader.ParserGroup

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

theorem serviceVecDeref (s : Store) (r : Nat) (p : List Nat) (xs : List Val)
    (held : readRef s (.ref r p) = some (.node "slice" xs)) :
    service fixed {} "<Vec<Expr> as Deref>::deref" [.ref r p] s = some (.ref r p,s) := by
  change (do let .node "slice" _ ← readRef s (.ref r p) | none
             return (Val.ref r p,s)) = _
  rw [held]
  rfl

theorem serviceVecDerefEntries (s : Store) (r : Nat) (p : List Nat) (xs : List Val)
    (held : readRef s (.ref r p) = some (.node "slice" xs)) :
    service fixed {} "<Vec<(usize, char)> as Deref>::deref" [.ref r p] s = some (.ref r p,s) := by
  change (do let .node "slice" _ ← readRef s (.ref r p) | none
             return (Val.ref r p,s)) = _
  rw [held]
  rfl

theorem serviceGet (s : Store) (r : Nat) (p : List Nat) (xs : List Val) (n : Nat)
    (held : readRef s (.ref r p) = some (.node "slice" xs)) :
    service fixed {} "core::slice::<impl [(usize, char)]>::get::<usize>" [.ref r p,.nat n] s =
      some (option (xs[n]?.map fun _ => .ref r (p ++ [n])),s) := by
  change (do let .node "slice" ys ← readRef s (.ref r p) | none
             return (option (ys[n]?.map fun _ => .ref r (p ++ [n])),s)) = _
  rw [held]
  rfl

theorem serviceCopiedNone (s : Store) :
    service fixed {} "std::option::Option::<&(usize, char)>::copied" [.node "None" []] s =
      some (.node "None" [],s) := rfl

theorem serviceCopiedSome (s : Store) (r v : Val)
    (held : readRef s r = some v) :
    service fixed {} "std::option::Option::<&(usize, char)>::copied" [.node "Some" [r]] s =
      some (.node "Some" [v],s) := by
  change (do let x ← readRef s r; return (option (some x),s)) = _
  rw [held]
  rfl

theorem serviceLen (s : Store) (r : Nat) (p : List Nat) (xs : List Val)
    (held : readRef s (.ref r p) = some (.node "slice" xs)) :
    service fixed {} "Vec::<Expr>::len" [.ref r p] s = some (.nat xs.length,s) := by
  change (do let .node "slice" ys ← readRef s (.ref r p) | none
             return (Val.nat ys.length,s)) = _
  rw [held]
  rfl

theorem serviceLast (s : Store) (r : Nat) (p : List Nat) (xs : List Val)
    (held : readRef s (.ref r p) = some (.node "slice" xs)) :
    service fixed {} "core::slice::<impl [Expr]>::last" [.ref r p] s =
      some (option (xs.getLast?.map fun _ => .ref r (p ++ [xs.length-1])),s) := by
  change (do let .node "slice" ys ← readRef s (.ref r p) | none
             return (option (ys.getLast?.map fun _ => .ref r (p ++ [ys.length-1])),s)) = _
  rw [held]
  rfl

theorem servicePop (s : Store) (r : Nat) (xs : List Val)
    (held : s r = .node "slice" xs) :
    service fixed {} "Vec::<Expr>::pop" [.ref r []] s =
      some (option xs.getLast?,s.set r (.node "slice" (xs.take (xs.length-1)))) := by
  change (do let .node "slice" ys ← some (s r) | none
             return (option ys.getLast?,← putRef s (.ref r []) (.node "slice" (ys.take (ys.length-1))))) = _
  rw [held]
  rfl

theorem servicePush (s : Store) (r : Nat) (xs : List Val) (kind sp : Val)
    (held : s r = .node "slice" xs) :
    service fixed {} "Vec::<Expr>::push" [.ref r [],.node "Expr" [kind,sp]] s =
      some (unit,s.set r (.node "slice" (xs ++ [.node "Expr" [kind,sp]]))) := by
  change (do let .node "slice" ys ← some (s r) | none
             return (unit,← putRef s (.ref r []) (.node "slice" (ys ++ [Val.node "Expr" [kind,sp]])))) = _
  rw [held]
  rfl

theorem serviceDropVec (s : Store) (r : Nat) (xs : List Val) (v : Val)
    (held : s r = .node "slice" xs) :
    service fixed {} "@drop" [.ref r [],v] s = some (unit,s) := by
  change (do
    match ← readRef s (.ref r []) with
    | .node "slice" _ | .node "Expr" [_,_] => return (unit,s)
    | .node "Box" [.boxPointer t _ root _] =>
      guard (t == ty && root == allocation)
      return (unit,s.set root .released)
    | _ => none) = _
  rw [show readRef s (.ref r []) = some (.node "slice" xs) by simp [readRef,sub,held]]
  rfl

theorem serviceConcatMapNone (s : Store) :
    service fixed {} "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>"
      [.node "None" [],.node "ZeroSized" []] s =
      some (.node "None" [],s) := rfl

theorem serviceAltMapNone (s : Store) :
    service fixed {} "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>"
      [.node "None" [],.node "ZeroSized" []] s =
      some (.node "None" [],s) := rfl

theorem serviceConcatMapSome (s : Store) (r kind : Val) (lo hi : Nat)
    (held : readRef s r = some (expr kind lo hi)) :
    service fixed {} "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>"
      [.node "Some" [r],.node "ZeroSized" []] s =
      some (.node "Some" [.nat hi],s) := by
  change (do let x ← optionRead fixed.concatEnd s (.node "Some" [r])
             return (x,s)) = _
  simp only [optionRead, executeReadLeaf, held]
  rfl

theorem serviceAltMapSome (s : Store) (r kind : Val) (lo hi : Nat)
    (held : readRef s r = some (expr kind lo hi)) :
    service fixed {} "std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>"
      [.node "Some" [r],.node "ZeroSized" []] s =
      some (.node "Some" [.nat hi],s) := by
  change (do let x ← optionRead fixed.altEnd s (.node "Some" [r])
             return (x,s)) = _
  simp only [optionRead, executeReadLeaf, held]
  rfl

end RegexRel.OneReader.ParserGroup
