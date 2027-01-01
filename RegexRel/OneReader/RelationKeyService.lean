import RegexRel.OneReader.RelationKeysClone
import RegexRel.OneReader.RelationKeysEq
import RegexRel.OneReader.RelationKeysHash

/-! Common visited-table service. The first-party derived callbacks are
executed; the logical table is the E3 abstraction, not a byte-level hash
implementation. The journal here records hash input (not allocation). -/
namespace RegexRel.OneReader.RelationKeys
open RustSearchMachine (Query Key)
open TimedWorker (vec getVec)
open RustSearchStorage (keyEq)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

def encode : (q : Query) → Key q → Val
  | .single _, a => subset a
  | .product _ _ _, (a,b) => product a b

def decode : (q : Query) → Val → Option (Key q)
  | .single _, .node "SubsetKey" [x] => getVec x
  | .product _ _ _, .node "ProductKey" [x,y] => do
      let a ← getVec x
      let b ← getVec y
      return (a,b)
  | _,_ => none

@[simp] theorem decode_encode (q : Query) (k : Key q) : decode q (encode q k) = some k := by
  cases q with
  | single g => simp [decode,encode,subset]
  | product kind a b => obtain ⟨x,y⟩ := k; simp [decode,encode,product]

def cloneId : Query → Id
  | .single _ => .singleClone
  | .product _ _ _ => .productClone
def eqId : Query → Id
  | .single _ => .singleEq
  | .product _ _ _ => .productEq
def hashId : Query → Id
  | .single _ => .singleHash
  | .product _ _ _ => .productHash

def gate (img : Array String) (q : Query) : Bool :=
  (cloneId q).body.check img && (eqId q).body.check img && (hashId q).body.check img

def clone (img : Array String) (q : Query) (v : Val) : Option Val :=
  (cloneId q).invoke img (frame v .released)

def eq (img : Array String) (q : Query) (a b : Val) : Option Bool := do
  let .bool result ← (eqId q).invoke img (frame a b) | none
  return result

def hash (img : Array String) (q : Query) (v : Val) : Option Val :=
  (hashId q).hashInputs img (frame v .released)

theorem clone_exact {img q} (ok : (cloneId q).body.check img = true) (k : Key q) :
    clone img q (encode q k) = some (encode q k) := by
  cases q with
  | single g => exact clone_subset ok k
  | product kind a b => obtain ⟨x,y⟩ := k; exact clone_product ok x y

theorem eq_exact {img q} (ok : (eqId q).body.check img = true) (a b : Key q) :
    eq img q (encode q a) (encode q b) = some (keyEq q a b) := by
  cases q with
  | single g => simp [eq,eqId,encode,eq_subset ok,keyEq]
  | product kind x y =>
    obtain ⟨a₁,a₂⟩ := a
    obtain ⟨b₁,b₂⟩ := b
    simp [eq,eqId,encode,eq_product ok,keyEq]

def hashFields : (q : Query) → Key q → List Val
  | .single _, a => [vec a]
  | .product _ _ _, (a,b) => [vec a,vec b]

theorem hash_exact {img q} (ok : (hashId q).body.check img = true) (k : Key q) :
    hash img q (encode q k) = some (.node "HashInput" (hashFields q k)) := by
  cases q with
  | single g => exact hash_subset ok k []
  | product kind a b => obtain ⟨x,y⟩ := k; exact hash_product ok x y []

def lookup (img : Array String) (q : Query) (k : Val) : List Val → Option Bool
  | [] => some false
  | a::as => do
      if ← eq img q k a then return true else lookup img q k as

theorem lookup_exact {img q} (ok : (eqId q).body.check img = true) (k : Key q) (ks : List (Key q)) :
    lookup img q (encode q k) (ks.map (encode q)) = some (ks.any (keyEq q k)) := by
  induction ks with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,lookup,eq_exact ok,List.any_cons,Option.bind_some]
    cases keyEq q k a <;> simp [ih]

/-- Hash input is invoked before the equality-based abstract membership
test. Physical hashing and collision handling are left explicitly to E3. -/
def insert (img : Array String) (q : Query) (v : Val) (ks : List Val) : Option (Bool × List Val) := do
  let _ ← hash img q v
  if ← lookup img q v ks then return (false,ks)
  else return (true,ks ++ [v])

theorem insert_exact {img q} (ok : gate img q = true) (k : Key q) (ks : List (Key q)) :
    insert img q (encode q k) (ks.map (encode q)) =
      some (if ks.any (keyEq q k) then (false,ks.map (encode q))
            else (true,(ks ++ [k]).map (encode q))) := by
  have hs := (Bool.and_eq_true_iff.mp ok).2
  have es := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  simp only [insert,hash_exact hs,lookup_exact es,Option.bind_some,List.map_append,List.map_cons,List.map_nil]
  cases ks.any (keyEq q k) <;> rfl

/-- The library-level insert effect agrees with the independent storage
model when the reserved table has room. The reserve is a proof premise,
not asserted to be a real allocator receipt. -/
theorem insert_storage {img q} (ok : gate img q = true)
    (r : RustSearchStorage.Reserve) (st : RustSearchStorage.Store q) (k : Key q)
    (room : st.visited.length < r.visited) :
    ∃ added after, RustSearchStorage.visitedInsert r st k = some (added,after) ∧
      insert img q (encode q k) (st.visited.map (encode q)) =
        some (added,after.visited.map (encode q)) := by
  rw [insert_exact ok]
  unfold RustSearchStorage.visitedInsert RustSearchStorage.visitedLookup
  split
  · exact ⟨false,st,rfl,rfl⟩
  · simp [room]

end RegexRel.OneReader.RelationKeys
