import RegexRel.OneReader.EscapeLiteralLowered
import RegexRel.OneReader.AlphabetUniverse

/-! Checked charset constructors used by parse_escape and class atoms.
Box slots here model only the pinned compiler's vec! expansions: allocation
success and layout are E3/value-memory premises, never arbitrary trusted
first-party results. The interpreter executes the casts, assertions, writes,
and into-Vec ownership transfer. -/
namespace RegexRel.OneReader.EscapeLiteral.ConstructorWorld

open EscapeLiteralCode
open RustCharsetPrimitives (u32Max)
open RustCharsetNormalize (lexOrder)
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def blank : Store := fun _ => .released
def unit : Val := .node "()" []
def inert : World := ⟨fun _ => 0,fun _ => none,fun _ _ _ => none⟩

def readRef (s : Store) : Val → Option Val
  | .ref r path => sub (s r) path
  | _ => none

def intervalFrame (a b : Nat) : Store :=
  (blank.set 1 (.nat a)).set 2 (.nat b)

def runInterval (img : Array String) (a b : Nat) : Option Val := do
  guard (intervalNewCheck img)
  let g ← intervalNewRead
  let t ← run inert g 3 0 (intervalFrame a b)
  return t 0

theorem charCast (w : World) (s : Store) (c : Char) :
    Cast.eval w s (.integer 32 false) (.char c) = some (.nat c.toNat) := by
  have boundNat : c.toNat < 4294967296 := by
    have valid := c.valid
    change c.toNat.isValidChar at valid
    unfold Nat.isValidChar at valid
    omega
  have bound : (↑c.toNat : Int) < 4294967296 := by exact_mod_cast boundNat
  change some (Val.nat ((↑c.toNat : Int) % 4294967296).toNat) = _
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) bound, Int.toNat_natCast]

theorem interval_exact {img : Array String} (ok : intervalNewCheck img = true)
    (a b : Nat) :
    runInterval img a b = if a ≤ b then some (CharSets.interval ⟨a,b⟩) else none := by
  unfold runInterval
  rw [ok,intervalNewLowered ok]
  by_cases h : a ≤ b <;>
    simp [h, guard, intervalFrame, run, intervalNewCode, assignAll, Arg.eval, Rhs.eval, End.next,
      store, load, locate, walk, sub, put, Store.set, binaryValue, binary, truth, CharSets.interval]

-- The four-element ASCII word vector requires more than the universe-only
-- normalizer's 32 steps. Execute the same captured normalizer with a separate
-- explicit budget and the same callback key body, and prove both finite inputs.
def sortKey (s : Store) (v : Val) : Option Interval := do
  let .node "" [.nat lo,.nat hi] ← Leaves.runText Leaves.Id.intervalEndpoints.capture
    Leaves.world (Leaves.refFrame s 2 v) | none
  return ⟨lo,hi⟩

theorem sortKey_exact (s : Store) (i : Interval) :
    sortKey s (CharSets.interval i) = some i := by
  simp only [sortKey, CharSets.interval, Leaves.intervalEndpoints_exact]
  cases i; rfl

def sortValues (s : Store) (values : List Val) : Option (List Val) := do
  let keyed ← values.mapM (fun value => (sortKey s value).map (·,value))
  return (keyed.mergeSort fun a b => lexOrder a.1 b.1).map Prod.snd

def normalizeCalls (name : String) (args : List Val) (s : Store) : Option (Val × Store) := do
  match name,args with
  | "<Vec<Interval> as DerefMut>::deref_mut",[r@(.ref _ _)] =>
    let .node "slice" _ ← readRef s r | none
    return (r,s)
  | "std::slice::<impl [Interval]>::sort_by_key::<(u32, u32), {closure@src/charset.rs:54:31: 54:41}>",
      [.ref root [], .node "SortKey" []] =>
    let .node "slice" items := s root | none
    let sorted ← sortValues s items
    return (unit,s.set root (.node "slice" sorted))
  | "Vec::<Interval>::len", [r] =>
    let .node "slice" items ← readRef s r | none
    return (.nat items.length,s)
  | "Vec::<Interval>::with_capacity",[.nat _] => return (CharSets.vector [],s)
  | "<Vec<Interval> as IntoIterator>::into_iter",[.node "slice" items] =>
    return (.node "OwnedIter" items,s)
  | "<std::vec::IntoIter<Interval> as Iterator>::next",[.ref root []] =>
    match s root with
    | .node "OwnedIter" [] => return (.node "None" [],s)
    | .node "OwnedIter" (i :: rest) => return (.node "Some" [i],s.set root (.node "OwnedIter" rest))
    | _ => none
  | "core::slice::<impl [Interval]>::last_mut",[r@(.ref root path)] =>
    let .node "slice" items ← readRef s r | none
    return (if items.isEmpty then .node "None" []
      else .node "Some" [.ref root (path ++ [items.length - 1])],s)
  | "core::num::<impl u32>::saturating_add",[.nat a,.nat b] => return (.nat (min u32Max (a+b)),s)
  | "<u32 as Ord>::max",[.nat a,.nat b] => return (.nat (max a b),s)
  | "Vec::<Interval>::push",[.ref root [],v] =>
    let .node "slice" items := s root | none
    return (unit,s.set root (.node "slice" (items ++ [v])))
  | "@drop",[.ref _ [], .node "OwnedIter" []] => return (unit,s)
  | _,_ => none

def normalWorld : World :=
  ⟨fun t => if t == "Some" then 1 else 0,
    fun c => if c == "ZeroSized: {closure@src/charset.rs:54:31: 54:41}" then some (.node "SortKey" []) else none,
    normalizeCalls⟩

def normalizeFrame (v : Val) : Store := blank.set 1 v

def runNormalize (img : Array String) (v : Val) : Option (Val × Val) := do
  guard (AlphabetUniverse.check img)
  let g ← compile AlphabetUniverse.normalizeCapture.text
  let t ← run normalWorld g 64 0 (normalizeFrame v)
  return (t 0,t 10)

def slot : Nat := 201
def ty (n : Nat) := "std::mem::MaybeUninit<[charset::Interval; " ++ toString n ++ "]>"
def boxName (n : Nat) := "Box::<[Interval; " ++ toString n ++ "]>::new_uninit"
def vectorName (n : Nat) := "std::boxed::box_assume_init_into_vec_unsafe::<Interval, " ++ toString n ++ ">"
def address : Nat := 4
def size (n : Nat) : Nat := 8 * n
def align : Nat := 4

def constants (n : Nat) (name : String) : Option Val :=
  if name == layoutName (ty n) "ALIGN" then some (.nat align)
  else if name == layoutName (ty n) "SIZE" then some (.nat (size n))
  else none

def backing (n : Nat) : Val :=
  .node "MaybeUninit" [.released,.node "ManuallyDrop" [.node "[]" (List.replicate n .released)]]

def boxed (n : Nat) : Val := .node "Box" [.boxPointer (ty n) address slot []]

def isInterval : Val → Bool
  | .node "Interval" [.nat _,.nat _] => true
  | _ => false

def boxWorld (img : Array String) (n : Nat) : World where
  tagNumber _ := 0
  const := constants n
  call name args s := do
    match name,args with
    | "Interval::new",[.nat a,.nat b] => return (← runInterval img a b,s)
    | "CharSet::from_u32_intervals",[v] =>
      let (out,.released) ← runNormalize img v | none
      return (out,s)
    | name,[] =>
      guard (name == boxName n)
      let .released := s slot | none
      return (boxed n,s.set slot (backing n))
    | name,[.node "Box" [.boxPointer t a r path]] =>
      guard (name == vectorName n && t == ty n && a == address && r == slot && path.isEmpty)
      let .node "[]" xs ← sub (s r) [1,0] | none
      guard (xs.length == n && xs.all isInterval)
      return (.node "slice" xs,s.set r .released)
    | _,_ => none

def oneGate (img : Array String) : Bool := intervalNewCheck img

def runSingleton (img : Array String) (c : Char) : Option Val := do
  guard (singletonCheck img && oneGate img)
  let g ← singletonRead
  let t ← run (boxWorld img 1) g 6 0 (blank.set 1 (.char c))
  let .released := t slot | none
  return t 0

def runFromInterval (img : Array String) (lo hi : Char) : Option Val := do
  guard (fromIntervalCheck img && oneGate img && AlphabetUniverse.check img)
  let g ← fromIntervalRead
  let t ← run (boxWorld img 1) g 7 0 ((blank.set 1 (.char lo)).set 2 (.char hi))
  let .released := t slot | none
  return t 0

def digitWorld (img : Array String) : World :=
  ⟨fun _=>0,fun _=>none,fun n args s =>
    match n,args with
    | "CharSet::from_interval",[.char lo,.char hi] => (runFromInterval img lo hi).map (·,s)
    | _,_ => none⟩

def runDigits (img : Array String) : Option Val := do
  guard (asciiDigitsCheck img && fromIntervalCheck img && oneGate img && AlphabetUniverse.check img)
  let g ← asciiDigitsRead
  let t ← run (digitWorld img) g 2 0 blank
  return t 0

def runWord (img : Array String) : Option Val := do
  guard (asciiWordCheck img && oneGate img && AlphabetUniverse.check img)
  let g ← asciiWordRead
  let t ← run (boxWorld img 4) g 10 0 blank
  let .released := t slot | none
  return t 0

def runSpace (img : Array String) : Option Val := do
  guard (asciiSpaceCheck img && oneGate img && AlphabetUniverse.check img)
  let g ← asciiSpaceRead
  let t ← run (boxWorld img 2) g 8 0 blank
  let .released := t slot | none
  return t 0

end RegexRel.OneReader.EscapeLiteral.ConstructorWorld
