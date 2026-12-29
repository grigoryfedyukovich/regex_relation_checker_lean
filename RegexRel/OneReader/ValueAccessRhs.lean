import RegexRel.OneReader.ValueAccessTrace

/-! Execute the value-level scalar instruction semantics from actual live
place-access events. Ordinary reads/writes use E4-V; only the separately
authorized raw Box slot operations use the E3 interface. No first-party
assignment, switch or call result is a free callback here. The actual
route still has to provide bindings, E3 authorizations and call evidence. -/
namespace RegexRel.OneReader.ValueMemory
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
variable {State Ref : Type} {m : Memory State Ref}

/-- Separate E3 interface for the raw Box/vec expanded operations.
A proof of on-route permission and a failed ordinary location
resolution is required at every use. A scope gate must identify the
allowed raw sites; E4-V does not supply this permission. -/
structure BoxAccess (m : Memory State Ref) where
  permitted : State → Loc → Prop
  fetch : State → Loc → Option Val
  update : State → Loc → Val → Option State
  readExact : ∀ x p, m.onRoute x → permitted x p →
    ordinaryLocate (m.view x) p = none → fetch x p = load (m.view x) p
  writeExact : ∀ x p v, m.onRoute x → permitted x p →
    ordinaryLocate (m.view x) p = none → (update x p v).map m.view = store (m.view x) p v

inductive Read (m : Memory State Ref) (box : BoxAccess m) (x : State) (p : Loc) : Val → Prop where
  | ordinary (r : Ref) (b : PlaceBinding m x p r) (v : Val) (got : m.fetch x r = some v) : Read m box x p v
  | box (route : m.onRoute x) (permit : box.permitted x p) (raw : ordinaryLocate (m.view x) p = none)
      (v : Val) (got : box.fetch x p = some v) : Read m box x p v

inductive Write (m : Memory State Ref) (box : BoxAccess m) (x : State) (p : Loc) (v : Val) : State → Prop where
  | ordinary (r : Ref) (b : PlaceBinding m x p r) (writable : m.writable x r)
      (y : State) (updated : m.update x r v = some y) : Write m box x p v y
  | box (route : m.onRoute x) (permit : box.permitted x p) (raw : ordinaryLocate (m.view x) p = none)
      (y : State) (updated : box.update x p v = some y) : Write m box x p v y

theorem Read.project {box : BoxAccess m} {x p v} (mem : E4V m) (read : Read m box x p v) :
    load (m.view x) p = some v := by
  cases read with
  | ordinary r b v got => exact b.read_after mem got
  | box route permit raw v got => exact (box.readExact x p route permit raw).symm.trans got

theorem Write.project {box : BoxAccess m} {x p v y} (mem : E4V m) (write : Write m box x p v y) :
    store (m.view x) p v = some (m.view y) := by
  cases write with
  | ordinary r b writable y updated => exact b.write_after mem writable updated
  | box route permit raw y updated =>
    rw [←box.writeExact x p v route permit raw,updated]; rfl

/-- Literal, layout and named constant evaluations are independent of
the local store; their external meaning remains the pinned E1/E3 world. -/
theorem arg_const_independent {a : Arg} (notAt : ∀ p, a ≠ .at p) (w : World) (s t : Store) :
    a.eval w s = a.eval w t := by
  cases a <;> try rfl
  exact False.elim (notAt _ rfl)

inductive ArgTrace (m : Memory State Ref) (box : BoxAccess m) (w : World) (x : State) : Arg → Val → Prop where
  | readAt (p : Loc) (v : Val) (read : Read m box x p v) : ArgTrace m box w x (.at p) v
  | const (a : Arg) (v : Val) (notAt : ∀ p, a ≠ .at p)
      (got : a.eval w (fun _ => .released) = some v) : ArgTrace m box w x a v

theorem ArgTrace.project {box : BoxAccess m} {w x a v} (mem : E4V m)
    (trace : ArgTrace m box w x a v) : a.eval w (m.view x) = some v := by
  cases trace with
  | readAt p v access => exact access.project mem
  | const a v notAt got => rw [arg_const_independent notAt w _ (fun _ => .released)]; exact got

inductive ArgsTrace (m : Memory State Ref) (box : BoxAccess m) (w : World) (x : State) : List Arg → List Val → Prop where
  | nil : ArgsTrace m box w x [] []
  | cons {a v args vals} (head : ArgTrace m box w x a v) (tail : ArgsTrace m box w x args vals) :
      ArgsTrace m box w x (a::args) (v::vals)

theorem ArgsTrace.project {box : BoxAccess m} {w x args vals} (mem : E4V m)
    (trace : ArgsTrace m box w x args vals) : args.mapM (·.eval w (m.view x)) = some vals := by
  induction trace with
  | nil => rfl
  | cons head tail ih => simp [List.mapM_cons,head.project mem,ih]

/-- A newly produced safe reference keeps the actual creation target.
The constructor records the compiler's place-resolution evidence; a
later read of that token separately needs its liveness proof. -/
inductive ReferenceTrace (m : Memory State Ref) (box : BoxAccess m) (x : State) (p : Loc) : Nat → List Nat → Prop where
  | ordinary (owner path) (bound : ordinaryLocate (m.view x) p = some (owner,path)) :
      ReferenceTrace m box x p owner path
  | box (owner path) (route : m.onRoute x) (permit : box.permitted x p)
      (raw : ordinaryLocate (m.view x) p = none) (resolved : locate (m.view x) p = some (owner,path)) :
      ReferenceTrace m box x p owner path

theorem ReferenceTrace.project {box : BoxAccess m} {x p owner path}
    (trace : ReferenceTrace m box x p owner path) :
    locate (m.view x) p = some (owner,path) := by
  cases trace with
  | ordinary bound => exact ordinaryLocate_sound bound
  | box _ _ _ resolved => exact resolved

/-- The trace uses the shared fixed-width primitive semantics for
arithmetic/casts (E1/E3), not a hypothetical response for first-party
logic. PtrMetadata and Box casts retain their existing world guards. -/
inductive RhsTrace (m : Memory State Ref) (box : BoxAccess m) (w : World) (x : State) : Rhs → Val → Prop where
  | use {a v} (arg : ArgTrace m box w x a v) : RhsTrace m box w x (.use a) v
  | ref {p owner path} (created : ReferenceTrace m box x p owner path) : RhsTrace m box w x (.ref p) (.ref owner path)
  | disc {p tag fields} (read : Read m box x p (.node tag fields)) : RhsTrace m box w x (.disc p) (.nat (w.tagNumber tag))
  | cast {kind a val result} (arg : ArgTrace m box w x a val)
      (casted : kind.eval w (m.view x) val = some result) : RhsTrace m box w x (.cast kind a) result
  | word {name width a b l r result} (left : ArgTrace m box w x a (.nat l))
      (right : ArgTrace m box w x b (.nat r)) (computed : wordBinary name width l r = some result) :
      RhsTrace m box w x (.wordOp name width a b) result
  | binary {name a b l r result} (left : ArgTrace m box w x a l) (right : ArgTrace m box w x b r)
      (computed : binaryValue name l r = some result) : RhsTrace m box w x (.op name [a,b]) result
  | unary {name a val result} (arg : ArgTrace m box w x a val)
      (computed : unaryValue (m.view x) name val = some result) : RhsTrace m box w x (.op name [a]) result
  | make {tag args vals} (trace : ArgsTrace m box w x args vals) : RhsTrace m box w x (.make tag args) (.node tag vals)

theorem RhsTrace.project {box : BoxAccess m} {w x rhs v} (mem : E4V m)
    (trace : RhsTrace m box w x rhs v) : rhs.eval w (m.view x) = some v := by
  cases trace with
  | use arg => exact arg.project mem
  | ref created => simp [Rhs.eval,created.project]
  | disc read => simp [Rhs.eval,read.project mem]
  | cast arg casted => simp [Rhs.eval,arg.project mem,casted]
  | word left right computed => simp [Rhs.eval,left.project mem,right.project mem,computed]
  | binary left right computed => simp [Rhs.eval,left.project mem,right.project mem,computed]
  | unary arg computed => simp [Rhs.eval,arg.project mem,computed]
  | make trace => simp [Rhs.eval,trace.project mem]

inductive AssignmentTrace (m : Memory State Ref) (box : BoxAccess m) (w : World) :
    State → List (Loc × Rhs) → State → Prop where
  | nil (x : State) : AssignmentTrace m box w x [] x
  | cons {x p rhs value rest y z}
      (evaluated : RhsTrace m box w x rhs value) (stored : Write m box x p value y)
      (tail : AssignmentTrace m box w y rest z) : AssignmentTrace m box w x ((p,rhs)::rest) z

theorem AssignmentTrace.project {box : BoxAccess m} {w x statements y}
    (mem : E4V m) (trace : AssignmentTrace m box w x statements y) :
    assignAll w (m.view x) statements = some (m.view y) := by
  induction trace with
  | nil x => rfl
  | cons evaluated stored tail ih =>
    simpa [assignAll,List.foldlM_cons,evaluated.project mem,stored.project mem] using ih

end RegexRel.OneReader.ValueMemory
