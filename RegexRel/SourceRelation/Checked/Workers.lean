module

public import RegexRel.SourceRelation.Checked.Inventory
public import RegexRel.SourceRelation.Checked.Unary
public import RegexRel.SourceRelation.Checked.Product
public import RegexRel.SourceRelation.Checked.Expansion
public import RegexRel.SourceRelation.Checked.Loop
public import RegexRel.SourceRelation.Checked.Consequences

/-! A prepared execution consumes the programs obtained from the same MIR
image. Admission checks their supported layouts before the first poll.
The driver and the older source loop occur on the comparison side only.
A failed decode is distinct from a terminal report with a resource stop. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked

open RustSearchMachine RustSearchStorage RustSearchInit
open RustNfaArena (Nfa)
open RustSearchExpand (ObservationSupply)
open RustSearchDriver (Report)

structure Image where
  unary : Unary.Program
  product : Product.Program
  edges : Expansion.Program
  deriving DecidableEq

def supported : Image := ⟨Unary.canonical, Product.canonical, Expansion.canonical⟩

def readPrograms (mir : String) : Option Image := do
  let unary ← Unary.decode mir
  let product ← Product.decode mir
  let edges ← Expansion.decode mir
  return ⟨unary, product, edges⟩

def decode (mir : String) : Option Image := do
  if Inventory.check mir then
    let image ← readPrograms mir
    if image = supported then some image else none
  else none

theorem decode_iff {mir : String} {image : Image} :
    decode mir = some image ↔
      Inventory.check mir = true ∧ readPrograms mir = some image ∧ image = supported := by
  unfold decode
  cases Inventory.check mir with
  | false => simp
  | true =>
    cases readPrograms mir with
    | none => simp
    | some candidate =>
      by_cases ok : candidate = supported
      · subst candidate
        simp
        exact fun h => h.symm
      · simp [ok]
        intro equal
        exact fun also => ok (equal.trans also)

theorem rejects_body_change {mir : String} {body : Inventory.Body}
    (inScope : body ∈ Inventory.bodies)
    (changed : body.select (SourceMatch.Artifact.rows mir) ≠ some body.text) :
    decode mir = none := by
  simp [decode, Inventory.rejects_missing_or_changed_body inScope changed]

def readSeed (image : Image) : {q : Query} → Profile q → Option (State q)
  | .single _, profile => Unary.seed image.unary profile
  | .product _ _ _, profile => Product.seed image.product profile

def readHead (image : Image) (deadline : Nat) (clock : ObservationSupply) :
    {q : Query} → ReadHead q
  | .single _ => Unary.head image.unary deadline clock
  | .product _ _ _ => Product.head image.product deadline clock

def execute (image : Image) {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) : Option (Report query) :=
  (readSeed image profile).bind
    (loop (readHead image deadline clock)
      (fun id => Expansion.expandAt image.edges profile cap id deadline clock) (max 1 cap))

def run (mir : String) {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) : Option (Report query) :=
  (decode mir).bind fun image => execute image profile cap deadline clock

theorem seed_supported {q : Query} (profile : Profile q) :
    readSeed supported profile = seedSpec profile := by
  cases q with
  | single => exact Unary.seed_exact profile
  | product => exact Product.seed_exact profile

theorem head_supported {q : Query} (deadline : Nat) (clock : ObservationSupply)
    (fuel : Nat) (before : State q) :
    readHead supported deadline clock fuel before = headSpec deadline clock fuel before := by
  cases q with
  | single => exact Unary.head_exact deadline clock fuel before
  | product => exact Product.head_exact deadline clock fuel before

theorem execute_supported {q : Query} (profile : Profile q) (cap deadline : Nat)
    (clock : ObservationSupply) :
    execute supported profile cap deadline clock = Search.run profile cap deadline clock :=
  seeded_simulation profile cap deadline clock _ _ _ (seed_supported profile)
    (head_supported deadline clock) (fun id state =>
      Expansion.expandAt_exact profile cap id deadline clock state)

theorem execute_exact {mir : String} {image : Image} (admitted : decode mir = some image)
    {q : Query} (profile : Profile q) (cap deadline : Nat) (clock : ObservationSupply) :
    execute image profile cap deadline clock = Search.run profile cap deadline clock :=
  (decode_iff.mp admitted).2.2.symm ▸ execute_supported profile cap deadline clock

theorem run_exact {mir : String} {image : Image} (admitted : decode mir = some image)
    {q : Query} (profile : Profile q) (cap deadline : Nat) (clock : ObservationSupply) :
    run mir profile cap deadline clock = Search.run profile cap deadline clock := by
  rw [run, admitted]
  exact execute_exact admitted profile cap deadline clock

theorem rejected {mir : String} (bad : decode mir = none)
    {q : Query} (profile : Profile q) (cap deadline : Nat) (clock : ObservationSupply) :
    run mir profile cap deadline clock = none := by
  simp [run, bad]

theorem worker_refines {mir : String} {image : Image} (admitted : decode mir = some image)
    (q : Query) : Worker.Refines (query := q) (execute image) :=
  fun profile cap deadline clock _ => execute_exact admitted profile cap deadline clock

/-- A successful image admission and a positive cap give full report
equality with the typed finite driver. No assumption supplies a verdict. -/
theorem single_search_refines {mir : String} {image : Image} (admitted : decode mir = some image)
    {graph : Nfa} (profile : Profile (.single graph)) (cap deadline : Nat)
    (clock : ObservationSupply) (positive : 0 < cap) :
    run mir profile cap deadline clock = RustSearchDriver.run profile cap deadline clock :=
  (run_exact admitted profile cap deadline clock).trans
    (Search.run_exact profile cap deadline clock positive)

theorem product_search_refines {mir : String} {image : Image} (admitted : decode mir = some image)
    {kind : ProductQuery} {left right : Nfa} (profile : Profile (.product kind left right))
    (cap deadline : Nat) (clock : ObservationSupply) (positive : 0 < cap) :
    run mir profile cap deadline clock = RustSearchDriver.run profile cap deadline clock :=
  (run_exact admitted profile cap deadline clock).trans
    (Search.run_exact profile cap deadline clock positive)

end RegexRel.SourceRelation.Checked
