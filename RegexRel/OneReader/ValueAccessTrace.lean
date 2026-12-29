import RegexRel.OneReader.ValueMemory

/-! An ordinary-reference bridge from actual place bindings to the shared
value interpreter. Raw Box pointers are expressly excluded here; they
require their own E3 projection. Creating, resolving and retaining the
binding evidence for the pinned route remains a separate obligation.
This module does not identify an arbitrary physical Rust state with a
value state merely from E4-V. -/
namespace RegexRel.OneReader.ValueMemory
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def ordinaryWalk (s : Store) (root : Nat × List Nat) (step : Step) : Option (Nat × List Nat) :=
  match step with
  | .deref =>
    match sub (s root.1) root.2 with
    | some (.ref r p) => some (r,p)
    | _ => none
  | _ => walk s root step

def ordinaryLocate (s : Store) (p : Loc) : Option (Nat × List Nat) :=
  p.path.foldlM (ordinaryWalk s) (p.base,[])

theorem ordinaryWalk_sound {s : Store} {root target : Nat × List Nat} {step : Step}
    (h : ordinaryWalk s root step = some target) : walk s root step = some target := by
  cases step
  case deref =>
    rcases root with ⟨r,p⟩
    unfold ordinaryWalk at h
    cases held : sub (s r) p with
    | none => simp [held] at h
    | some value =>
      rw [show walk s (r,p) .deref = (match sub (s r) p with
        | some (.ref r q) => some (r,q)
        | some (.rawPointer alignment address r q) =>
          if alignment > 0 && address > 0 && address % alignment == 0 && (sub (s r) q).isSome then some (r,q) else none
        | _ => none) by rfl,held]
      cases value <;> simp_all
  all_goals exact h

theorem ordinaryFold_sound {s : Store} {steps : List Step} {head target : Nat × List Nat}
    (h : steps.foldlM (ordinaryWalk s) head = some target) :
    steps.foldlM (walk s) head = some target := by
  induction steps generalizing head with
  | nil => exact h
  | cons st rest ih =>
    simp only [List.foldlM_cons,Bind.bind] at h ⊢
    cases next : ordinaryWalk s head st with
    | none => simp [next] at h
    | some root =>
      rw [ordinaryWalk_sound next]
      exact ih (by simpa [next] using h)

theorem ordinaryLocate_sound {s : Store} {loc : Loc} {target : Nat × List Nat}
    (h : ordinaryLocate s loc = some target) : locate s loc = some target :=
  ordinaryFold_sound h

theorem ordinaryWalk_raw_refused (s : Store) (root : Nat × List Nat)
    (alignment address owner : Nat) (path : List Nat)
    (raw : sub (s root.1) root.2 = some (.rawPointer alignment address owner path)) :
    ordinaryWalk s root .deref = none := by simp [ordinaryWalk,raw]

variable {State Ref : Type} {m : Memory State Ref}

/-- A binding is evidence about the *actual* created token and its
ordinary (non-raw) path, not a new memory correctness axiom. -/
structure PlaceBinding (m : Memory State Ref) (x : State) (p : Loc) (r : Ref) : Prop where
  route : m.onRoute x
  live : m.live x r
  bound : ordinaryLocate (m.view x) p = some ((m.origin r).owner,(m.origin r).path)

theorem PlaceBinding.located {x : State} {p : Loc} {r : Ref} (b : PlaceBinding m x p r) :
    locate (m.view x) p = some ((m.origin r).owner,(m.origin r).path) :=
  ordinaryLocate_sound b.bound

theorem PlaceBinding.read_project (mem : E4V m) {x : State} {p : Loc} {r : Ref}
    (b : PlaceBinding m x p r) : load (m.view x) p = m.fetch x r := by
  rw [mem.reads x r b.route b.live]
  simp [load,b.located,read]

theorem PlaceBinding.write_project (mem : E4V m) {x : State} {p : Loc} {r : Ref}
    (b : PlaceBinding m x p r) (writable : m.writable x r) (v : Val) :
    store (m.view x) p v = (m.update x r v).map m.view := by
  rw [mem.writes x r v b.route b.live writable]
  simp [store,b.located,write]

theorem PlaceBinding.read_after {x : State} {p : Loc} {r : Ref} {v : Val}
    (mem : E4V m) (b : PlaceBinding m x p r) (fetched : m.fetch x r = some v) :
    load (m.view x) p = some v :=
  (b.read_project mem).trans fetched

theorem PlaceBinding.write_after {x y : State} {p : Loc} {r : Ref} {v : Val}
    (mem : E4V m) (b : PlaceBinding m x p r) (writable : m.writable x r)
    (updated : m.update x r v = some y) :
    store (m.view x) p v = some (m.view y) := by
  rw [b.write_project mem writable,updated]
  rfl

theorem PlaceBinding.write_lift {x : State} {p : Loc} {r : Ref} {v : Val} {s : Store}
    (mem : E4V m) (b : PlaceBinding m x p r) (writable : m.writable x r)
    (stored : store (m.view x) p v = some s) :
    ∃ y, m.update x r v = some y ∧ m.view y = s := by
  rw [b.write_project mem writable] at stored
  exact Option.map_eq_some_iff.mp stored

/-- Reading and writing the actual same live reference, without
conflating it with raw-pointer casts, allocation or a library call. -/
theorem PlaceBinding.read_write {x y : State} {p q : Loc} {r u : Ref} {v z : Val}
    (mem : E4V m) (readAt : PlaceBinding m x p r) (writeAt : PlaceBinding m x q u)
    (writable : m.writable x u) (fetched : m.fetch x r = some v) (updated : m.update x u z = some y) :
    load (m.view x) p = some v ∧ store (m.view x) q z = some (m.view y) :=
  ⟨readAt.read_after mem fetched,writeAt.write_after mem writable updated⟩

end RegexRel.OneReader.ValueMemory
