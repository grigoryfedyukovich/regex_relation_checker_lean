module

public import RegexRel.RustAstAdapter

@[expose] public section

/-!
# Source-tree abstraction and language reconstruction

The lookup is performed on the current source node before descending into its
children. N-ary child lists and repeat bounds are retained until subsequent
binary lowering. This is a different algorithm from matching all subtrees of
an already-lowered binary expression: lowering can introduce synthetic matches.

The dictionary is represented by stable finite identifiers and a total target
assignment. A successful lookup needs only semantic equality with its target;
structural-key equality is a sufficient implementation of that contract.
Targets may denote empty, nullable, overlapping, or otherwise arbitrary regex
languages. Reconstruction and positive relation transport need no code-word
uniqueness or nonemptiness premise.

The physical-scalar transport composes this source traversal with the existing
guarded encoding theorem. It assumes valid interval representations through
the source AST type and does not certify a Rust parser, Debug formatter, mutable
container, compiler, or machine execution trace.
-/

namespace RegexRel.RustSourceAbstraction

open RustAstAdapter PublicAst

variable {n : Nat}

/-- Lookup returns a stable marker for a semantically equal source expression. -/
def LookupSound (target : Fin n → Expr) (lookup : Expr → Option (Fin n)) : Prop :=
  ∀ r marker, lookup r = some marker → (target marker).denote = r.denote

/-- Replace a whole source node before traversing its children. Anchors erase
to epsilon, as in the source NFA constructor after parser validation. -/
def abstract (lookup : Expr → Option (Fin n)) : Expr → PublicAst (Sum Atom (Fin n))
  | .empty s =>
      match lookup (.empty s) with
      | some marker => .atom (.inr marker)
      | none => .empty
  | .literal value s =>
      match lookup (.literal value s) with
      | some marker => .atom (.inr marker)
      | none => .atom (.inl (.literal value))
  | .charSet set s =>
      match lookup (.charSet set s) with
      | some marker => .atom (.inr marker)
      | none => .atom (.inl (.charSet set))
  | .concat parts s =>
      match lookup (.concat parts s) with
      | some marker => .atom (.inr marker)
      | none => .concat (parts.map (abstract lookup))
  | .alt branches s =>
      match lookup (.alt branches s) with
      | some marker => .atom (.inr marker)
      | none => .alt (branches.map (abstract lookup))
  | .repeat body lo hi s =>
      match lookup (.repeat body lo hi s) with
      | some marker => .atom (.inr marker)
      | none => .repeat (abstract lookup body) lo hi
  | .anchorStart s =>
      match lookup (.anchorStart s) with
      | some marker => .atom (.inr marker)
      | none => .empty
  | .anchorEnd s =>
      match lookup (.anchorEnd s) with
      | some marker => .atom (.inr marker)
      | none => .empty

/-- Uniform root-first equation, independent of the input constructor. -/
theorem abstract_eq (lookup : Expr → Option (Fin n)) (r : Expr) :
    abstract lookup r =
      match lookup r with
      | some marker => .atom (.inr marker)
      | none =>
          match r with
          | .empty _ | .anchorStart _ | .anchorEnd _ => .empty
          | .literal value _ => .atom (.inl (.literal value))
          | .charSet set _ => .atom (.inl (.charSet set))
          | .concat parts _ => .concat (parts.map (abstract lookup))
          | .alt branches _ => .alt (branches.map (abstract lookup))
          | .repeat body lo hi _ => .repeat (abstract lookup body) lo hi := by
  cases r <;> rw [abstract]

theorem abstract_of_found (lookup : Expr → Option (Fin n)) (r : Expr)
    {marker : Fin n} (h : lookup r = some marker) :
    abstract lookup r = .atom (.inr marker) := by
  rw [abstract_eq, h]

/-- Binary lowering is deliberately subsequent to the source replacement. -/
def lowered (lookup : Expr → Option (Fin n)) (r : Expr) : Regex (Sum Atom (Fin n)) :=
  PublicAst.normalize (abstract lookup r)

/-- Literal scalars expand to themselves; each marker expands to its complete
source target language, including the possible empty language. -/
def assignment (target : Fin n → Expr) : Sum Scalar (Fin n) → Language Scalar :=
  Abstraction.taggedAssignment (fun marker => (target marker).denote)

theorem substitute_unionLanguages {α β : Type*} (f : α → Language β)
    (languages : List (Language α)) :
    Abstraction.substitute f (unionLanguages languages) =
      unionLanguages (languages.map (Abstraction.substitute f)) := by
  induction languages with
  | nil => simp only [unionLanguages, List.map_nil, Abstraction.substitute_zero]
  | cons first rest ih =>
      simp only [unionLanguages, List.map_cons, Abstraction.substitute_add, ih]

theorem substitute_concatLanguages {α β : Type*} (f : α → Language β)
    (languages : List (Language α)) :
    Abstraction.substitute f (concatLanguages languages) =
      concatLanguages (languages.map (Abstraction.substitute f)) := by
  induction languages with
  | nil => simp only [concatLanguages, List.map_nil, Abstraction.substitute_one]
  | cons first rest ih =>
      simp only [concatLanguages, List.map_cons, Abstraction.substitute_mul, ih]

theorem marker_atom_denote (marker : Fin n) :
    PublicAst.denote (CegarAbstraction.taggedTest Atom.test)
      (.atom (.inr marker) : PublicAst (Sum Atom (Fin n))) =
      ({[Sum.inr marker]} : Language (Sum Scalar (Fin n))) := by
  simpa only [PublicAst.denote, Regex.denote] using
    CegarAbstraction.marker_atom_denote Atom.test marker

theorem marker_atom_substitute (target : Fin n → Expr) (marker : Fin n) :
    Abstraction.substitute (assignment target)
      (PublicAst.denote (CegarAbstraction.taggedTest Atom.test)
        (.atom (.inr marker) : PublicAst (Sum Atom (Fin n)))) =
      (target marker).denote := by
  rw [marker_atom_denote, Abstraction.substitute_singleton]
  simp [Abstraction.wordImage, assignment, Abstraction.taggedAssignment]

theorem literal_atom_substitute (target : Fin n → Expr) (atom : Atom) :
    Abstraction.substitute (assignment target)
      (PublicAst.denote (CegarAbstraction.taggedTest Atom.test)
        (.atom (.inl atom) : PublicAst (Sum Atom (Fin n)))) =
      PublicAst.denote Atom.test (.atom atom) := by
  simp only [PublicAst.denote]
  ext word
  constructor
  · rintro ⟨abstractWord, ⟨a, ha, rfl⟩, hw⟩
    cases a with
    | inl a =>
        have heq : word = [a] := by
          change word ∈ ({[a]} : Language Scalar)
          simpa [Abstraction.wordImage, assignment, Abstraction.taggedAssignment] using hw
        exact ⟨a, ha, heq⟩
    | inr marker => simp [CegarAbstraction.taggedTest] at ha
  · rintro ⟨a, ha, rfl⟩
    refine ⟨[.inl a], ⟨.inl a, ha, rfl⟩, ?_⟩
    simpa [Abstraction.wordImage, assignment, Abstraction.taggedAssignment]
      using (show [a] ∈ ({[a]} : Language Scalar) from rfl)

theorem found_reconstructs (target : Fin n → Expr) (lookup : Expr → Option (Fin n))
    (hsound : LookupSound target lookup) (r : Expr) {marker : Fin n}
    (h : lookup r = some marker) :
    Abstraction.substitute (assignment target)
      (PublicAst.denote (CegarAbstraction.taggedTest Atom.test) (abstract lookup r)) =
      r.denote := by
  rw [abstract_of_found lookup r h, marker_atom_substitute]
  exact hsound r marker h

/-- Source occurrence replacement reconstructs the original language. This
does not identify its abstract language with that of a binary subtree matcher. -/
theorem abstract_denote (target : Fin n → Expr) (lookup : Expr → Option (Fin n))
    (hsound : LookupSound target lookup) (r : Expr) :
    Abstraction.substitute (assignment target)
      (PublicAst.denote (CegarAbstraction.taggedTest Atom.test) (abstract lookup r)) =
      r.denote := by
  induction r using Expr.rec
      (motive_2 := fun rs =>
        rs.map (fun r => Abstraction.substitute (assignment target)
          (PublicAst.denote (CegarAbstraction.taggedTest Atom.test) (abstract lookup r))) =
          rs.map Expr.denote) with
  | empty s =>
      cases h : lookup (.empty s) with
      | some marker => exact found_reconstructs target lookup hsound _ h
      | none => simp only [abstract, h, PublicAst.denote, Abstraction.substitute_one, Expr.denote]
  | literal value s =>
      cases h : lookup (.literal value s) with
      | some marker => exact found_reconstructs target lookup hsound _ h
      | none =>
          rw [abstract, h, literal_atom_substitute]
          simpa only [Expr.erase] using Expr.erase_test_denote (.literal value s)
  | charSet set s =>
      cases h : lookup (.charSet set s) with
      | some marker => exact found_reconstructs target lookup hsound _ h
      | none =>
          rw [abstract, h, literal_atom_substitute]
          simpa only [Expr.erase] using Expr.erase_test_denote (.charSet set s)
  | concat parts s ih =>
      cases h : lookup (.concat parts s) with
      | some marker => exact found_reconstructs target lookup hsound _ h
      | none =>
          simpa only [abstract, h, PublicAst.denote, Expr.denote,
            substitute_concatLanguages, List.map_map, Function.comp_def]
            using congrArg concatLanguages ih
  | alt branches s ih =>
      cases h : lookup (.alt branches s) with
      | some marker => exact found_reconstructs target lookup hsound _ h
      | none =>
          simpa only [abstract, h, PublicAst.denote, Expr.denote,
            substitute_unionLanguages, List.map_map, Function.comp_def]
            using congrArg unionLanguages ih
  | «repeat» body lo hi s ih =>
      cases h : lookup (.repeat body lo hi s) with
      | some marker => exact found_reconstructs target lookup hsound _ h
      | none =>
          rw [abstract, h]
          cases hi <;> simp only [PublicAst.denote, Expr.denote,
            Abstraction.substitute_mul, Abstraction.substitute_pow,
            Abstraction.substitute_star, Abstraction.substitute_add,
            Abstraction.substitute_one, ih]
  | anchorStart s =>
      cases h : lookup (.anchorStart s) with
      | some marker => exact found_reconstructs target lookup hsound _ h
      | none => simp only [abstract, h, PublicAst.denote, Abstraction.substitute_one, Expr.denote]
  | anchorEnd s =>
      cases h : lookup (.anchorEnd s) with
      | some marker => exact found_reconstructs target lookup hsound _ h
      | none => simp only [abstract, h, PublicAst.denote, Abstraction.substitute_one, Expr.denote]
  | nil => rfl
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

theorem lowered_denote (target : Fin n → Expr) (lookup : Expr → Option (Fin n))
    (hsound : LookupSound target lookup) (r : Expr) :
    Abstraction.substitute (assignment target)
      ((lowered lookup r).denote (CegarAbstraction.taggedTest Atom.test)) = r.denote := by
  rw [lowered, PublicAst.normalize_correct]
  exact abstract_denote target lookup hsound r

theorem included (target : Fin n → Expr) (lookup : Expr → Option (Fin n))
    (hsound : LookupSound target lookup) (left right : Expr)
    (h : PublicAst.denote (CegarAbstraction.taggedTest Atom.test) (abstract lookup left) ≤
      PublicAst.denote (CegarAbstraction.taggedTest Atom.test) (abstract lookup right)) :
    left.denote ≤ right.denote := by
  rw [← abstract_denote target lookup hsound left,
    ← abstract_denote target lookup hsound right]
  exact Abstraction.substitute_mono (assignment target) h

theorem equivalent (target : Fin n → Expr) (lookup : Expr → Option (Fin n))
    (hsound : LookupSound target lookup) (left right : Expr)
    (h : PublicAst.denote (CegarAbstraction.taggedTest Atom.test) (abstract lookup left) =
      PublicAst.denote (CegarAbstraction.taggedTest Atom.test) (abstract lookup right)) :
    left.denote = right.denote := by
  exact le_antisymm (included target lookup hsound left right h.le)
    (included target lookup hsound right left h.ge)

theorem lowered_included (target : Fin n → Expr) (lookup : Expr → Option (Fin n))
    (hsound : LookupSound target lookup) (left right : Expr)
    (h : (lowered lookup left).denote (CegarAbstraction.taggedTest Atom.test) ≤
      (lowered lookup right).denote (CegarAbstraction.taggedTest Atom.test)) :
    left.denote ≤ right.denote := by
  apply included target lookup hsound left right
  simpa only [lowered, PublicAst.normalize_correct] using h

theorem lowered_equivalent (target : Fin n → Expr) (lookup : Expr → Option (Fin n))
    (hsound : LookupSound target lookup) (left right : Expr)
    (h : (lowered lookup left).denote (CegarAbstraction.taggedTest Atom.test) =
      (lowered lookup right).denote (CegarAbstraction.taggedTest Atom.test)) :
    left.denote = right.denote := by
  exact le_antisymm (lowered_included target lookup hsound left right h.le)
    (lowered_included target lookup hsound right left h.ge)

theorem normalized_abstract_denote (target : Fin n → Expr)
    (lookup : Expr → Option (Fin n)) (hsound : LookupSound target lookup)
    (le : Expr → Expr → Bool) (r : Expr) :
    Abstraction.substitute (assignment target)
      (PublicAst.denote (CegarAbstraction.taggedTest Atom.test)
        (abstract lookup (Expr.normalize le r))) = r.denote := by
  rw [abstract_denote target lookup hsound, Expr.normalize_correct]

/-! ## Original literal support and the physical scalar bridge -/

/-- Whole-node replacement only removes original atom occurrences. -/
theorem inl_atoms_abstract_subset (lookup : Expr → Option (Fin n)) (r : Expr) :
    ∀ atom, Sum.inl atom ∈ CegarFreshness.publicAtoms (abstract lookup r) →
      atom ∈ r.atoms := by
  refine Expr.rec
    (motive_1 := fun r => ∀ atom,
      Sum.inl atom ∈ CegarFreshness.publicAtoms (abstract lookup r) → atom ∈ r.atoms)
    (motive_2 := fun rs => ∀ atom,
      Sum.inl atom ∈ (rs.map (abstract lookup)).flatMap CegarFreshness.publicAtoms →
        atom ∈ rs.flatMap Expr.atoms)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r
  · intro s
    cases h : lookup (.empty s) <;>
      simp [abstract, h, CegarFreshness.publicAtoms]
  · intro value s
    cases h : lookup (.literal value s) <;>
      simp [abstract, h, CegarFreshness.publicAtoms, Expr.atoms, Expr.erase]
  · intro set s
    cases h : lookup (.charSet set s) <;>
      simp [abstract, h, CegarFreshness.publicAtoms, Expr.atoms, Expr.erase]
  · intro parts s ih
    cases h : lookup (.concat parts s) with
    | some marker => simp [abstract, h, CegarFreshness.publicAtoms]
    | none =>
        simp only [abstract, h, CegarFreshness.publicAtoms, Expr.atoms, Expr.erase,
          List.flatMap_map, Function.comp_def]
        change ∀ atom : Atom,
          Sum.inl atom ∈ parts.flatMap
            (fun r => CegarFreshness.publicAtoms (abstract lookup r)) →
          atom ∈ parts.flatMap Expr.atoms
        simpa only [List.flatMap_map, Function.comp_def] using ih
  · intro branches s ih
    cases h : lookup (.alt branches s) with
    | some marker => simp [abstract, h, CegarFreshness.publicAtoms]
    | none =>
        simp only [abstract, h, CegarFreshness.publicAtoms, Expr.atoms, Expr.erase,
          List.flatMap_map, Function.comp_def]
        change ∀ atom : Atom,
          Sum.inl atom ∈ branches.flatMap
            (fun r => CegarFreshness.publicAtoms (abstract lookup r)) →
          atom ∈ branches.flatMap Expr.atoms
        simpa only [List.flatMap_map, Function.comp_def] using ih
  · intro body lo hi s ih
    cases h : lookup (.repeat body lo hi s) with
    | some marker => simp [abstract, h, CegarFreshness.publicAtoms]
    | none =>
        simpa only [abstract, h, CegarFreshness.publicAtoms, Expr.atoms, Expr.erase] using ih
  · intro s
    cases h : lookup (.anchorStart s) <;>
      simp [abstract, h, CegarFreshness.publicAtoms]
  · intro s
    cases h : lookup (.anchorEnd s) <;>
      simp [abstract, h, CegarFreshness.publicAtoms]
  · simp only [List.map_nil, List.flatMap_nil, List.not_mem_nil, false_implies,
      implies_true]
  · intro r rs ihr ihs atom ha
    simp only [List.map_cons, List.flatMap_cons] at ha ⊢
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ (ihr atom ha)
    · exact List.mem_append_right _ (ihs atom ha)

theorem literalAtoms_lowered_subset (lookup : Expr → Option (Fin n)) (r : Expr) :
    ∀ atom ∈ CegarFreshness.literalAtoms (lowered lookup r), atom ∈ r.atoms := by
  intro atom ha
  have hm := (CegarFreshness.inl_mem_atoms_iff (lowered lookup r) atom).mpr ha
  exact inl_atoms_abstract_subset lookup r atom
    (CegarFreshness.atoms_public_normalize_subset (abstract lookup r) (.inl atom) hm)

/-- The semantic form of the executable guard, over the original source tree. -/
def SourceFresh (code : Fin n → Scalar) (r : Expr) : Prop :=
  ∀ atom ∈ r.atoms, ∀ marker, Atom.test atom (code marker) = false

theorem sourceFresh_of_guard (pool : List (Regex Atom))
    (code : CegarAbstraction.Marker pool → Scalar) (r : Expr)
    (h : Expr.fresh pool code r = true) : SourceFresh code r := by
  intro atom ha marker
  rw [Atom.test_eq_spec]
  exact (Expr.fresh_iff pool code r).mp h atom ha marker

theorem sourceFresh_normalize (code : Fin n → Scalar) (le : Expr → Expr → Bool)
    (r : Expr) (h : SourceFresh code r) : SourceFresh code (Expr.normalize le r) := by
  intro atom ha marker
  rcases Expr.normalize_atoms_subset le r atom ha with heq | hm
  · subst atom
    rfl
  · exact h atom hm marker

theorem lowered_fresh (lookup : Expr → Option (Fin n)) (code : Fin n → Scalar)
    (r : Expr) (h : SourceFresh code r) :
    CegarEncoding.Fresh Atom.test code (lowered lookup r) := by
  intro atom ha marker
  exact h atom (literalAtoms_lowered_subset lookup r atom ha) marker

/-- A positive physical-scalar inclusion result for the actual source
replacement traversal implies concrete inclusion. -/
theorem scalar_included (target : Fin n → Expr) (lookup : Expr → Option (Fin n))
    (hsound : LookupSound target lookup) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (left right : Expr)
    (hleft : SourceFresh code left) (hright : SourceFresh code right)
    (h : (lowered lookup left).denote (CegarEncoding.scalarTest Atom.test code) ≤
      (lowered lookup right).denote (CegarEncoding.scalarTest Atom.test code)) :
    left.denote ≤ right.denote := by
  apply lowered_included target lookup hsound left right
  exact (CegarEncoding.scalar_included_iff Atom.test code hinj _ _
    (lowered_fresh lookup code left hleft)
    (lowered_fresh lookup code right hright)).mp h

theorem scalar_equivalent (target : Fin n → Expr) (lookup : Expr → Option (Fin n))
    (hsound : LookupSound target lookup) (code : Fin n → Scalar)
    (hinj : Function.Injective code) (left right : Expr)
    (hleft : SourceFresh code left) (hright : SourceFresh code right)
    (h : (lowered lookup left).denote (CegarEncoding.scalarTest Atom.test code) =
      (lowered lookup right).denote (CegarEncoding.scalarTest Atom.test code)) :
    left.denote = right.denote := by
  exact le_antisymm (scalar_included target lookup hsound code hinj left right hleft hright h.le)
    (scalar_included target lookup hsound code hinj right left hright hleft h.ge)

theorem normalized_scalar_included (target : Fin n → Expr)
    (lookup : Expr → Option (Fin n)) (hsound : LookupSound target lookup)
    (code : Fin n → Scalar) (hinj : Function.Injective code)
    (le : Expr → Expr → Bool) (left right : Expr)
    (hleft : SourceFresh code left) (hright : SourceFresh code right)
    (h : (lowered lookup (Expr.normalize le left)).denote
        (CegarEncoding.scalarTest Atom.test code) ≤
      (lowered lookup (Expr.normalize le right)).denote
        (CegarEncoding.scalarTest Atom.test code)) :
    left.denote ≤ right.denote := by
  have result := scalar_included target lookup hsound code hinj
    (Expr.normalize le left) (Expr.normalize le right)
    (sourceFresh_normalize code le left hleft) (sourceFresh_normalize code le right hright) h
  simpa only [Expr.normalize_correct] using result

theorem normalized_scalar_equivalent (target : Fin n → Expr)
    (lookup : Expr → Option (Fin n)) (hsound : LookupSound target lookup)
    (code : Fin n → Scalar) (hinj : Function.Injective code)
    (le : Expr → Expr → Bool) (left right : Expr)
    (hleft : SourceFresh code left) (hright : SourceFresh code right)
    (h : (lowered lookup (Expr.normalize le left)).denote
        (CegarEncoding.scalarTest Atom.test code) =
      (lowered lookup (Expr.normalize le right)).denote
        (CegarEncoding.scalarTest Atom.test code)) :
    left.denote = right.denote := by
  exact le_antisymm
    (normalized_scalar_included target lookup hsound code hinj le left right hleft hright h.le)
    (normalized_scalar_included target lookup hsound code hinj le right left hright hleft h.ge)

end RegexRel.RustSourceAbstraction
