module

public import RegexRel.MatchRelD1MirInternRefinement
public import RegexRel.MatchRelD1MirConstructDecode
public import RegexRel.MatchRelD2MirRegLeavesRefinement

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open MatchRelD1MirIntern (Store Callees Laws Rep)
open RustResidualAlgebra (Reg)
open MatchRelD1MirConstruct (kindTag)
open MatchRelD2MirRegLeaves (capturedNullable)

structure Image where
  brzozowskiId : Nat
  antimirovId : Nat
  emptyKind : Nat
  requireAll : Bool

inductive Worker where
  | brzozowski
  | antimirov
  deriving DecidableEq

def Image.id (image : Image) : Worker → Nat
  | .brzozowski => image.brzozowskiId
  | .antimirov => image.antimirovId

/-- The common constructor initializes the map, inserts one cloned key,
and installs the owned initial key in a singleton vector. Its signature
does not consult the configured capacity. -/
def newStore {K M : Type} (image : Image) (worker : Worker) (calls : Callees K M)
    (fresh : M) (singleton : K → List K) (start : K) : Store K M :=
  ⟨calls.insert fresh (calls.cloneKey start) (image.id worker),singleton start⟩

theorem initialized_fields {K M : Type} [DecidableEq K] (image : Image) (worker : Worker)
    (calls : Callees K M) (laws : Laws calls)
    (fresh : M) (absent : ∀ key, calls.get fresh key = none)
    (singleton : K → List K) (single : ∀ key, singleton key = [key]) (start : K) :
    let out := newStore image worker calls fresh singleton start
    out.states = [start] ∧
      ∀ query, calls.get out.ids query = if query = start then some (image.id worker) else none := by
  dsimp only [newStore]
  refine ⟨single start,?_⟩
  intro query
  rw [laws.inserted,laws.cloned,absent]

def initLinear (image : Image) (r : Reg) : List Reg :=
  if kindTag r = image.emptyKind then [] else [r]

def linearDead (form : List Reg) : Bool :=
  form.isEmpty

def linearNullable (image : Image) (form : List Reg) : Bool :=
  if image.requireAll then form.all capturedNullable else form.any capturedNullable

theorem linear_dead_iff (form : List Reg) : linearDead form = true ↔ form = [] := by
  cases form <;> simp [linearDead]

end RegexRel.MatchRelD1MirInit
