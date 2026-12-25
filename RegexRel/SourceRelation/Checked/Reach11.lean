module

public import RegexRel.SourceRelation.Checked.ReachChecks11

/-! Closed MIR call graphs for the default forward library relation wrappers
and the canonical CLI relation dispatch adapter. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Reach11

open SourceMatch
open SourceMatch.Trust
open Reach (Target)

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

inductive Command where
  | empty | overlap | includes | equivalent
  deriving DecidableEq, Repr

def Command.publicEntry : Command → Nat
  | .empty => 11157
  | .overlap | .includes | .equivalent => 10687

def Command.cliCallBlock : Command → Nat
  | .empty => 74
  | .overlap => 78
  | .includes => 80
  | .equivalent => 82

def Command.analyzer : Command → Nat
  | .empty => 74374
  | .overlap | .includes | .equivalent => 73830

def roots (viaCLI : Bool) : List Nat :=
  if viaCLI then [26049] else [11157, 10687]

def groups (viaCLI : Bool) : List (List Row) :=
  if viaCLI then cliGroups else publicGroups

def rows (viaCLI : Bool) : List Row :=
  (groups viaCLI).flatten

def route (viaCLI : Bool) : List Nat :=
  (rows viaCLI).map Row.first

def libraryNames (viaCLI : Bool) : List String :=
  if viaCLI then cliNames else publicNames

def library (viaCLI : Bool) : List Target :=
  (libraryNames viaCLI).map .operation

def callees (viaCLI : Bool) (roots : List Nat) : List Target :=
  roots.flatMap fun first => (bodyAt viaCLI first).toList.flatMap (bodyTargets viaCLI)

def permitted (viaCLI : Bool) : Target → Bool
  | .body first => (route viaCLI).contains first
  | .operation name => (libraryNames viaCLI).contains name
  | .unresolved _ => false

/-- Signatures in the selected relation projections beyond the Match list. -/
def additions (viaCLI : Bool) : List String :=
  (libraryNames viaCLI).filter (fun name => !Reach.libraryNames.contains name)

/-- The union of operation names covered by the Match and relation graphs. -/
def e3Signatures : List String :=
  (Reach.libraryNames ++ libraryNames false ++ libraryNames true).eraseDups

theorem mem_e3Signatures (name : String) :
    name ∈ e3Signatures ↔
      name ∈ Reach.libraryNames ∨ name ∈ libraryNames false ∨ name ∈ libraryNames true := by
  simp only [e3Signatures, List.mem_eraseDups, List.mem_append, or_assoc]

abbrev Reaches (viaCLI : Bool) := Reached (roots viaCLI) (bodyAt viaCLI) (bodyTargets viaCLI)

private theorem rows_valid (viaCLI : Bool) :
    ∀ row ∈ rows viaCLI, validRow viaCLI row = true := by
  have checked : (groups viaCLI).all (fun group => group.all (validRow viaCLI)) = true := by
    cases viaCLI
    · exact public_checked
    · exact cli_checked
  intro row mem
  obtain ⟨group, groupMem, rowMem⟩ := List.mem_flatten.mp mem
  exact List.all_eq_true.mp (List.all_eq_true.mp checked group groupMem) row rowMem

private theorem root_listed (viaCLI : Bool) :
    (roots viaCLI).all (route viaCLI).contains = true := by
  cases viaCLI <;> decide +kernel

private def knownTarget (viaCLI : Bool) : Target → Bool
  | .body first => (route viaCLI).contains first
  | .operation _ => true
  | .unresolved _ => false

private theorem table_closed (viaCLI : Bool) :
    (rows viaCLI).all (fun row => row.targets.all (knownTarget viaCLI)) = true := by
  cases viaCLI <;> decide +kernel

private theorem tree_valid (viaCLI : Bool) :
    checkTree (roots viaCLI) [] (rows viaCLI) = true := by
  cases viaCLI <;> decide +kernel

private theorem names_exact (viaCLI : Bool) :
    ((rows viaCLI).flatMap Row.operations).eraseDups = libraryNames viaCLI := by
  cases viaCLI <;> decide +kernel

private theorem operation_mem {row : Row} {name : String} :
    name ∈ row.operations ↔ Target.operation name ∈ row.targets := by
  unfold Row.operations
  constructor
  · intro mem
    obtain ⟨target, inside, same⟩ := List.mem_filterMap.mp mem
    cases target <;> simp_all
  · intro mem
    exact List.mem_filterMap.mpr ⟨.operation name, mem, rfl⟩

theorem permitted_iff (viaCLI : Bool) (target : Target) :
    permitted viaCLI target = true ↔
      (∃ first ∈ route viaCLI, target = .body first) ∨ target ∈ library viaCLI := by
  cases target <;> simp [permitted, library]

theorem body_exists {viaCLI : Bool} {first : Nat} (inside : first ∈ route viaCLI) :
    ∃ body, bodyAt viaCLI first = some body := by
  obtain ⟨row, mem, same⟩ := List.mem_map.mp inside
  obtain ⟨body, lookup, _⟩ := checkRow_sound (rows_valid viaCLI row mem)
  exact ⟨body, same ▸ lookup⟩

/-- Every actual edge from the fixed first-party inventory is classified by
the kernel-checked table. In particular an unresolved edge cannot occur. -/
theorem reach_closed (viaCLI : Bool) {target : Target}
    (seen : target ∈ callees viaCLI (route viaCLI)) :
    (∃ first ∈ route viaCLI, target = .body first) ∨ target ∈ library viaCLI := by
  obtain ⟨first, inside, targets⟩ := List.mem_flatMap.mp seen
  obtain ⟨row, mem, same⟩ := List.mem_map.mp inside
  subst first
  obtain ⟨body, lookup, exactTargets⟩ := checkRow_sound (rows_valid viaCLI row mem)
  have edge : target ∈ bodyTargets viaCLI body := by
    simpa [lookup] using targets
  have listed := (exactTargets target).mp edge
  have rowClosed := List.all_eq_true.mp (table_closed viaCLI) row mem
  have known := List.all_eq_true.mp rowClosed target listed
  cases target with
  | body next =>
    exact .inl ⟨next, List.contains_iff_mem.mp known, rfl⟩
  | operation name =>
    apply Or.inr
    apply List.mem_map.mpr
    refine ⟨name, ?_, rfl⟩
    rw [← names_exact viaCLI, List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨row, mem, operation_mem.mpr listed⟩
  | unresolved name =>
    simp [knownTarget] at known

theorem reached_in_route {viaCLI : Bool} {first : Nat} (h : Reaches viaCLI first) :
    first ∈ route viaCLI := by
  induction h with
  | entry root =>
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (root_listed viaCLI) _ root)
  | @call first next body _ lookup edge prior =>
    have seen : .body next ∈ callees viaCLI (route viaCLI) :=
      List.mem_flatMap.mpr ⟨first, prior, by simpa [lookup] using edge⟩
    rcases reach_closed viaCLI seen with project | external
    · obtain ⟨_, found, same⟩ := project
      cases same
      exact found
    · obtain ⟨_, _, impossible⟩ := List.mem_map.mp external
      contradiction

/-- Every listed body has a chain of actual edges from an entry. -/
theorem route_exact (viaCLI : Bool) (first : Nat) :
    first ∈ route viaCLI ↔ Reaches viaCLI first := by
  refine ⟨?_, reached_in_route⟩
  intro inside
  obtain ⟨row, mem, same⟩ := List.mem_map.mp inside
  have reached := checkTree_sound
    (bodyAt := bodyAt viaCLI) (bodyTargets := bodyTargets viaCLI)
    (prior := []) (route := rows viaCLI)
    (by simpa only [List.append_nil, validRow] using rows_valid viaCLI)
    (by simp) (tree_valid viaCLI) row mem
  exact same ▸ reached

/-- The E3 signature set is precisely the operations extracted from reached
bodies in this projection. Both inclusions are kernel checked. -/
theorem library_exact (viaCLI : Bool) (name : String) :
    name ∈ libraryNames viaCLI ↔
      ∃ first body, Reaches viaCLI first ∧ bodyAt viaCLI first = some body ∧
        .operation name ∈ bodyTargets viaCLI body := by
  constructor
  · intro listed
    have observed : name ∈ (rows viaCLI).flatMap Row.operations := by
      rw [← names_exact viaCLI, List.mem_eraseDups] at listed
      exact listed
    obtain ⟨row, mem, operation⟩ := List.mem_flatMap.mp observed
    obtain ⟨body, lookup, exactTargets⟩ := checkRow_sound (rows_valid viaCLI row mem)
    exact ⟨row.first, body,
      (route_exact viaCLI row.first).mp (List.mem_map.mpr ⟨row, mem, rfl⟩),
      lookup, (exactTargets _).mpr (operation_mem.mp operation)⟩
  · rintro ⟨first, body, reached, lookup, target⟩
    have seen : .operation name ∈ callees viaCLI (route viaCLI) :=
      List.mem_flatMap.mpr ⟨first, reached_in_route reached, by simpa [lookup] using target⟩
    rcases reach_closed viaCLI seen with project | external
    · obtain ⟨_, _, impossible⟩ := project
      contradiction
    · obtain ⟨_, found, same⟩ := List.mem_map.mp external
      cases same
      exact found

theorem public_entry (command : Command) : Reaches false command.publicEntry :=
  .entry (by cases command <;> decide +kernel)

theorem cli_entry : Reaches true 26049 :=
  .entry (by decide +kernel)

theorem cli_call_site (command : Command) :
    (bodyAt true 26049).any (fun body =>
      body.blocks[command.cliCallBlock]?.any (fun block =>
        (blockTargets (direct true 26049) reference block).contains
          (.body command.analyzer))) = true := by
  cases command <;> decide +kernel

theorem cli_analyzer (command : Command) : Reaches true command.analyzer := by
  have target : (bodyAt true 26049).any
      (fun body => (bodyTargets true body).contains (.body command.analyzer)) = true := by
    cases command <;> decide +kernel
  cases found : bodyAt true 26049 with
  | none => simp [found] at target
  | some body =>
    rw [found] at target
    exact .call cli_entry found (List.contains_iff_mem.mp target)

theorem Image.reached_body {mir cli : String} (image : Image mir cli)
    {viaCLI : Bool} {first : Nat} (reached : Reaches viaCLI first) :
    ∃ body, bodyAt viaCLI first = some body ∧
      PublicPin.Bound body (Artifact.rows (capture viaCLI first mir cli)) := by
  obtain ⟨body, lookup⟩ := body_exists (reached_in_route reached)
  exact ⟨body, lookup, image.body_bound lookup⟩

theorem Image.call_covered {mir cli : String} (image : Image mir cli)
    {viaCLI : Bool} {first : Nat} {body : Body} {target : Target}
    (reached : Reaches viaCLI first) (lookup : bodyAt viaCLI first = some body)
    (edge : target ∈ bodyTargets viaCLI body) :
    (∃ next callee, target = .body next ∧ bodyAt viaCLI next = some callee ∧
      PublicPin.Bound callee (Artifact.rows (capture viaCLI next mir cli))) ∨
      target ∈ library viaCLI := by
  have seen : target ∈ callees viaCLI (route viaCLI) :=
    List.mem_flatMap.mpr ⟨first, reached_in_route reached, by simpa [lookup] using edge⟩
  rcases reach_closed viaCLI seen with ⟨next, _, rfl⟩ | operation
  · obtain ⟨callee, found, bound⟩ := image.reached_body (.call reached lookup edge)
    exact .inl ⟨next, callee, rfl, found, bound⟩
  · exact .inr operation

end RegexRel.SourceRelation.Checked.Reach11
