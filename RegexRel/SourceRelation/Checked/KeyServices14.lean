module

public import RegexRel.SourceRelation.Checked.CapturedKeys14

/-! Logical HashSet insertion service. It calls the actual derived Hash
and Eq callbacks, using one initial hasher state per candidate. The
table's extensional result is independent of hash collisions and of
the chosen deterministic vector-hash service. This ordered candidate
scan is a logical service, not a native HashSet probing trace. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.KeyServices14

open CapturedKeys14 (Program Subset Pair hashUnary hashProduct eqUnary eqProduct)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

structure Service where
  hash : UInt64 → Subset → UInt64
  seed : UInt64

def scanUnary (p : Program) (s : Service) (key : Subset) (hash : UInt64) :
    List Subset → Option Bool
  | [] => some false
  | x :: xs => do
    let h ← hashUnary p s.hash s.seed x
    if h = hash then
      let equal ← eqUnary p key x
      if equal.bit then return true else scanUnary p s key hash xs
    else scanUnary p s key hash xs

def scanProduct (p : Program) (s : Service) (key : Pair) (hash : UInt64) :
    List Pair → Option Bool
  | [] => some false
  | x :: xs => do
    let h ← hashProduct p s.hash s.seed x
    if h = hash then
      let equal ← eqProduct p key x
      if equal.bit then return true else scanProduct p s key hash xs
    else scanProduct p s key hash xs

def containsUnary {rows : List String} (im : CapturedKeys14.Image rows) (s : Service)
    (key : Subset) (xs : List Subset) : Option Bool := do
  let h ← hashUnary im.program s.hash s.seed key
  scanUnary im.program s key h xs

def containsProduct {rows : List String} (im : CapturedKeys14.Image rows) (s : Service)
    (key : Pair) (xs : List Pair) : Option Bool := do
  let h ← hashProduct im.program s.hash s.seed key
  scanProduct im.program s key h xs

theorem scan_unary_exact (s : Service) (key : Subset) (xs : List Subset) :
    scanUnary CapturedKeys14.canonical s key (s.hash s.seed key) xs = some (xs.contains key) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [scanUnary,CapturedKeys14.hash_unary_exact,CapturedKeys14.eq_unary_exact,
      Bind.bind,Option.bind_some]
    by_cases same : key = x
    · subst x
      simp [List.contains_cons]
    · by_cases hash : s.hash s.seed x = s.hash s.seed key
      · simp [hash,same,ih,List.contains_cons,Ne.symm same]
      · simp [hash,same,ih,List.contains_cons,Ne.symm same]

theorem scan_product_exact (s : Service) (key : Pair) (xs : List Pair) :
    scanProduct CapturedKeys14.canonical s key (s.hash (s.hash s.seed key.1) key.2) xs = some (xs.contains key) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [scanProduct,CapturedKeys14.hash_product_exact,CapturedKeys14.eq_product_exact,
      Bind.bind,Option.bind_some]
    by_cases same : key = x
    · subst x
      simp [List.contains_cons]
    · by_cases hash : s.hash (s.hash s.seed x.1) x.2 = s.hash (s.hash s.seed key.1) key.2
      · simp [hash,same,ih,List.contains_cons,Ne.symm same]
      · simp [hash,same,ih,List.contains_cons,Ne.symm same]

theorem contains_unary_exact {rows : List String} (im : CapturedKeys14.Image rows) (s : Service)
    (key : Subset) (xs : List Subset) : containsUnary im s key xs = some (xs.contains key) := by
  rw [containsUnary,im.exactProgram,CapturedKeys14.hash_unary_exact]
  exact scan_unary_exact s key xs

theorem contains_product_exact {rows : List String} (im : CapturedKeys14.Image rows) (s : Service)
    (key : Pair) (xs : List Pair) : containsProduct im s key xs = some (xs.contains key) := by
  rw [containsProduct,im.exactProgram,CapturedKeys14.hash_product_exact]
  exact scan_product_exact s key xs

def insertUnary {rows : List String} (im : CapturedKeys14.Image rows) (s : Service)
    (key : Subset) (xs : List Subset) : Option (Bool × List Subset) := do
  let seen ← containsUnary im s key xs
  return (!seen,if seen then xs else xs ++ [key])

def insertProduct {rows : List String} (im : CapturedKeys14.Image rows) (s : Service)
    (key : Pair) (xs : List Pair) : Option (Bool × List Pair) := do
  let seen ← containsProduct im s key xs
  return (!seen,if seen then xs else xs ++ [key])

theorem insert_unary_exact {rows : List String} (im : CapturedKeys14.Image rows) (s : Service)
    (key : Subset) (xs : List Subset) :
    insertUnary im s key xs = some (!xs.contains key,if xs.contains key then xs else xs ++ [key]) := by
  rw [insertUnary,contains_unary_exact]; rfl

theorem insert_product_exact {rows : List String} (im : CapturedKeys14.Image rows) (s : Service)
    (key : Pair) (xs : List Pair) :
    insertProduct im s key xs = some (!xs.contains key,if xs.contains key then xs else xs ++ [key]) := by
  rw [insertProduct,contains_product_exact]; rfl

theorem unary_collision_invariant {rows : List String} (im : CapturedKeys14.Image rows)
    (s t : Service) (key : Subset) (xs : List Subset) :
    insertUnary im s key xs = insertUnary im t key xs := by
  rw [insert_unary_exact,insert_unary_exact]

theorem product_collision_invariant {rows : List String} (im : CapturedKeys14.Image rows)
    (s t : Service) (key : Pair) (xs : List Pair) :
    insertProduct im s key xs = insertProduct im t key xs := by
  rw [insert_product_exact,insert_product_exact]

end RegexRel.SourceRelation.Checked.KeyServices14
