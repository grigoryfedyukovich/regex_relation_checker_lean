import RegexRel.OneReader.MirRun

/-! E4-V for executions on the pinned routes. This is a hypothesis on
ordinary live Rust places. The domain of states, references, footprints
and actual events must come from the execution being related. Raw pointer
casts, guards, allocation, library calls and control flow have no rule here. -/
namespace RegexRel.OneReader.ValueMemory

structure Target where
  owner : Nat
  path : List Nat
  deriving DecidableEq, Repr

def read (s : Store) (p : Target) : Option Val := sub (s p.owner) p.path
def write (s : Store) (p : Target) (v : Val) : Option Store :=
  (put v (s p.owner) p.path).map (s.set p.owner)

inductive Event where
  | move (p : Target)
  | use (p : Target)
  | initialize (p : Target)
  deriving DecidableEq, Repr

/-- An overlapping read can observe a moved subobject even via its parent.
Reinitialization clears the outstanding move only for a complete replacement. -/
def covers (a b : Target) : Bool :=
  a.owner == b.owner && a.path.isPrefixOf b.path

def allowed : List Target → List Event → Bool
  | _, [] => true
  | ms, .move p :: es =>
    !ms.any (fun q => covers p q || covers q p) && allowed (p :: ms) es
  | ms, .use p :: es =>
    !ms.any (fun q => covers p q || covers q p) && allowed ms es
  | ms, .initialize p :: es => allowed (ms.filter fun q => !(covers p q)) es

/-- Events are ordered from entry. Each live token has its creation
target, independent of the current contents of the slot used to pass it. -/
structure Memory (State Ref : Type) where
  onRoute : State → Prop
  view : State → Store
  origin : Ref → Target
  live : State → Ref → Prop
  writable : State → Ref → Prop
  fetch : State → Ref → Option Val
  update : State → Ref → Val → Option State
  occupies : State → Nat → Nat → Prop
  history : State → List Event

variable {State Ref : Type}

/-- E4-V. Only the following four properties are assumed. In particular,
the post-state of a successful ordinary write must agree on the whole store. -/
structure E4V (m : Memory State Ref) : Prop where
  reads : ∀ x r, m.onRoute x → m.live x r →
    m.fetch x r = read (m.view x) (m.origin r)
  writes : ∀ x r v, m.onRoute x → m.live x r → m.writable x r →
    (m.update x r v).map m.view = write (m.view x) (m.origin r) v
  separate : ∀ x a b i, m.onRoute x → m.occupies x a i → m.occupies x b i → a = b
  noReuse : ∀ x, m.onRoute x → allowed [] (m.history x) = true

/-- Sufficient obligations for a concrete representation to replace E4-V.
Reference resolution, encoding, ownership and move tracking are separate
proofs. The representation may use discontiguous allocation segments. -/
structure Representation (m : Memory State Ref) (Address : Type) where
  resolve : State → Ref → Address
  decode : State → Address → Target
  get : State → Address → Option Val
  set : State → Address → Val → Option State
  ownerAt : State → Nat → Option Nat
  resolve_origin : ∀ x r, m.onRoute x → m.live x r →
    decode x (resolve x r) = m.origin r
  fetch_at : ∀ x r, m.onRoute x → m.live x r → m.fetch x r = get x (resolve x r)
  update_at : ∀ x r v, m.onRoute x → m.live x r → m.writable x r →
    m.update x r v = set x (resolve x r) v
  decode_get : ∀ x r, m.onRoute x → m.live x r →
    get x (resolve x r) = read (m.view x) (decode x (resolve x r))
  decode_set : ∀ x r v, m.onRoute x → m.live x r → m.writable x r →
    (set x (resolve x r) v).map m.view = write (m.view x) (decode x (resolve x r)) v
  owns : ∀ x a i, m.onRoute x → m.occupies x a i → ownerAt x i = some a
  moves : ∀ x, m.onRoute x → allowed [] (m.history x) = true

variable {m : Memory State Ref}

theorem Representation.discharge {Address : Type} (b : Representation m Address) : E4V m where
  reads x r h l := by rw [b.fetch_at x r h l,b.decode_get x r h l,b.resolve_origin x r h l]
  writes x r v h l w := by
    rw [b.update_at x r v h l w,b.decode_set x r v h l w,b.resolve_origin x r h l]
  separate x a c i h ha hc := Option.some.inj ((b.owns x a i h ha).symm.trans (b.owns x c i h hc))
  noReuse := b.moves

theorem load_ref (mem : E4V m) (x : State) (r : Ref) (slot : Nat)
    (route : m.onRoute x) (live : m.live x r)
    (bound : m.view x slot = .ref (m.origin r).owner (m.origin r).path) :
    load (m.view x) ⟨slot,[.deref]⟩ = m.fetch x r := by
  rw [mem.reads x r route live]
  simp [load,locate,walk,sub,bound,read]

theorem store_ref (mem : E4V m) (x : State) (r : Ref) (slot : Nat) (v : Val)
    (route : m.onRoute x) (live : m.live x r) (writeable : m.writable x r)
    (bound : m.view x slot = .ref (m.origin r).owner (m.origin r).path) :
    store (m.view x) ⟨slot,[.deref]⟩ v = (m.update x r v).map m.view := by
  rw [mem.writes x r v route live writeable]
  simp [store,locate,walk,sub,bound,write]

theorem write_preserves_other_owner {s t : Store} {p q : Target} {v : Val}
    (disjoint : q.owner ≠ p.owner) (ok : write s p v = some t) : read t q = read s q := by
  unfold write at ok
  cases h : put v (s p.owner) p.path with
  | none => simp [h] at ok
  | some u =>
    simp [h] at ok
    subst t
    simp [read,Store.set,disjoint]

theorem denies_moved_child (p q : Target) (covered : covers p q = true) (rest : List Event) :
    allowed [] (.move p :: .use q :: rest) = false := by simp [allowed,covered]

theorem denies_moved_parent (p q : Target) (covered : covers p q = true) (rest : List Event) :
    allowed [] (.move q :: .use p :: rest) = false := by simp [allowed,covered]

end RegexRel.OneReader.ValueMemory
