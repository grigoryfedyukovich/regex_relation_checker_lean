module

public import RegexRel.CegarFreshness
public import RegexRel.CegarAgreement
public import RegexRel.Alphabet

@[expose] public section

/-!
# Fresh scalar encoding of CEGAR abstractions

The executable abstraction uses disjoint literal/marker tags, while the Rust
backend stores both as ordinary scalar characters. This module supplies the
missing representation theorem. Encoding always maps the tagged language to
the scalar language. Reflection needs injective marker codes and the recursive
freshness guard: under those conditions decoding is an inverse on accepted
words, even though encoding is not injective on the entire tagged alphabet.

The guard is checked on the original trees. The support lemmas of
`CegarFreshness` make it sufficient after normalization and in every refinement
round. Marker expansion languages may overlap, be nullable, or be empty.
These are symbol-encoding theorems; they do not assert unique parsing of an
expanded concrete word, compiled Rust trace equivalence, or a verified parser.
-/

namespace RegexRel.CegarEncoding

open CegarAbstraction CegarFreshness

universe u v
variable {C : Type u} {α : Type v} {n : Nat}

/-- Literal scalars are unchanged; a marker becomes its allocated scalar. -/
def encode (code : Fin n → α) : Sum α (Fin n) → α
  | .inl a => a
  | .inr marker => code marker

/-- Finite executable inverse lookup in stable marker order. -/
def findCode [DecidableEq α] (code : Fin n → α) (a : α) : Option (Fin n) :=
  (List.finRange n).find? (fun marker => decide (code marker = a))

/-- Allocated values decode as markers; every other value remains a literal. -/
def decode [DecidableEq α] (code : Fin n → α) (a : α) : Sum α (Fin n) :=
  match findCode code a with
  | some marker => .inr marker
  | none => .inl a

theorem findCode_some [DecidableEq α] (code : Fin n → α) (a : α)
    {marker : Fin n} (h : findCode code a = some marker) : code marker = a := by
  have hm := List.find?_some (p := fun m : Fin n => decide (code m = a)) h
  exact of_decide_eq_true hm

theorem findCode_none_iff [DecidableEq α] (code : Fin n → α) (a : α) :
    findCode code a = none ↔ ∀ marker, code marker ≠ a := by
  simp [findCode, List.find?_eq_none]

theorem findCode_code [DecidableEq α] (code : Fin n → α)
    (hinj : Function.Injective code) (marker : Fin n) :
    findCode code (code marker) = some marker := by
  cases h : findCode code (code marker) with
  | none => exact False.elim ((findCode_none_iff code _).mp h marker rfl)
  | some other =>
      have heq : other = marker := hinj (findCode_some code _ h)
      exact congrArg some heq

theorem decode_code [DecidableEq α] (code : Fin n → α)
    (hinj : Function.Injective code) (marker : Fin n) :
    decode code (code marker) = .inr marker := by
  simp only [decode, findCode_code code hinj]

theorem decode_fresh [DecidableEq α] (code : Fin n → α) (a : α)
    (hfresh : ∀ marker, code marker ≠ a) : decode code a = .inl a := by
  simp only [decode, (findCode_none_iff code a).mpr hfresh]

/-- Decoding followed by encoding is total, without a freshness assumption. -/
theorem encode_decode [DecidableEq α] (code : Fin n → α) (a : α) :
    encode code (decode code a) = a := by
  cases h : findCode code a with
  | none => simp [decode, h, encode]
  | some marker =>
      simpa only [decode, h, encode] using findCode_some code a h

/-- The representation collision exists even with injective marker allocation. -/
theorem encode_literal_marker_collision (code : Fin n → α) (marker : Fin n) :
    encode code (.inl (code marker)) = encode code (.inr marker) := rfl

theorem encode_not_injective (code : Fin n → α) (marker : Fin n) :
    ¬ Function.Injective (encode code) := by
  intro h
  have impossible := h (encode_literal_marker_collision code marker)
  cases impossible

/-- Physical atom semantics: original classes retain their exact tests, and a
marker is a singleton scalar class. No configured-alphabet clipping is added. -/
def scalarTest [DecidableEq α] (test : C → α → Bool) (code : Fin n → α) :
    Sum C (Fin n) → α → Bool
  | .inl c, a => test c a
  | .inr marker, a => decide (code marker = a)

/-- Freshness is needed only for literal classes that occur in this tree. -/
def Fresh (test : C → α → Bool) (code : Fin n → α)
    (r : Regex (Sum C (Fin n))) : Prop :=
  ∀ c ∈ literalAtoms r, ∀ marker, test c (code marker) = false

theorem fresh_alt (test : C → α → Bool) (code : Fin n → α)
    (left right : Regex (Sum C (Fin n))) :
    Fresh test code (.alt left right) ↔ Fresh test code left ∧ Fresh test code right := by
  simp [Fresh, literalAtoms, List.mem_append, or_imp, forall_and]

theorem fresh_concat (test : C → α → Bool) (code : Fin n → α)
    (left right : Regex (Sum C (Fin n))) :
    Fresh test code (.concat left right) ↔ Fresh test code left ∧ Fresh test code right := by
  simp [Fresh, literalAtoms, List.mem_append, or_imp, forall_and]

/-- Forward encoding of a regex language needs no guard and no injectivity. -/
theorem encode_denote [DecidableEq α] (test : C → α → Bool) (code : Fin n → α)
    (r : Regex (Sum C (Fin n))) :
    Language.map (encode code) (r.denote (taggedTest test)) =
      r.denote (scalarTest test code) := by
  induction r with
  | zero => simp
  | eps => simp
  | atom c =>
      cases c with
      | inl c =>
          ext word
          change (∃ tagged, (∃ a, taggedTest test (.inl c) a = true ∧ tagged = [a]) ∧
            List.map (encode code) tagged = word) ↔
            ∃ a, test c a = true ∧ word = [a]
          constructor
          · rintro ⟨tagged, ⟨a, ha, rfl⟩, rfl⟩
            cases a with
            | inl a => exact ⟨a, ha, rfl⟩
            | inr marker => simp [taggedTest] at ha
          · rintro ⟨a, ha, rfl⟩
            exact ⟨[.inl a], ⟨.inl a, ha, rfl⟩, rfl⟩
      | inr marker =>
          rw [marker_atom_denote]
          ext word
          change (∃ tagged, tagged = [Sum.inr marker] ∧
            List.map (encode code) tagged = word) ↔
            ∃ a, decide (code marker = a) = true ∧ word = [a]
          simp [encode, eq_comm]
  | alt left right ihl ihr =>
      simp only [Regex.denote_alt, map_add, ihl, ihr]
  | concat left right ihl ihr =>
      simp only [Regex.denote_concat, map_mul, ihl, ihr]
  | star body ih =>
      simp only [Regex.denote_star, Language.map_kstar, ih]

/-- A fresh class accepts no scalar that the decoder would classify as a marker. -/
theorem decode_accepted_literal [DecidableEq α] (test : C → α → Bool)
    (code : Fin n → α) (c : C) (hfresh : ∀ marker, test c (code marker) = false)
    (a : α) (ha : test c a = true) : decode code a = .inl a := by
  apply decode_fresh
  intro marker heq
  have bad := hfresh marker
  rw [heq, ha] at bad
  cases bad

/-- Freshness and allocation injectivity make decoding exact at the language
level, including arbitrary concatenation and Kleene-star nesting. -/
theorem decode_denote [DecidableEq α] (test : C → α → Bool) (code : Fin n → α)
    (hinj : Function.Injective code) (r : Regex (Sum C (Fin n)))
    (hfresh : Fresh test code r) :
    Language.map (decode code) (r.denote (scalarTest test code)) =
      r.denote (taggedTest test) := by
  induction r with
  | zero => simp
  | eps => simp
  | atom c =>
      cases c with
      | inl c =>
          have hc : ∀ marker, test c (code marker) = false := by
            exact hfresh c (by simp [literalAtoms])
          ext word
          change (∃ scalar, (∃ a, test c a = true ∧ scalar = [a]) ∧
            List.map (decode code) scalar = word) ↔
            ∃ a, taggedTest test (.inl c) a = true ∧ word = [a]
          constructor
          · rintro ⟨scalar, ⟨a, ha, rfl⟩, rfl⟩
            rw [List.map_singleton, decode_accepted_literal test code c hc a ha]
            exact ⟨.inl a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            cases a with
            | inl a =>
                exact ⟨[a], ⟨a, ha, rfl⟩,
                  by simp only [List.map_singleton,
                    decode_accepted_literal test code c hc a ha]⟩
            | inr marker => simp [taggedTest] at ha
      | inr marker =>
          rw [marker_atom_denote]
          ext word
          change (∃ scalar, (∃ a, decide (code marker = a) = true ∧ scalar = [a]) ∧
            List.map (decode code) scalar = word) ↔ word = [.inr marker]
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨scalar, ⟨a, rfl, rfl⟩, rfl⟩
            simp only [List.map_singleton, decode_code code hinj]
          · rintro rfl
            exact ⟨[code marker], ⟨code marker, rfl, rfl⟩,
              by simp only [List.map_singleton, decode_code code hinj]⟩
  | alt left right ihl ihr =>
      obtain ⟨hl, hr⟩ := (fresh_alt test code left right).mp hfresh
      simp only [Regex.denote_alt, map_add, ihl hl, ihr hr]
  | concat left right ihl ihr =>
      obtain ⟨hl, hr⟩ := (fresh_concat test code left right).mp hfresh
      simp only [Regex.denote_concat, map_mul, ihl hl, ihr hr]
  | star body ih =>
      simp only [Regex.denote_star, Language.map_kstar, ih hfresh]

/-- The stronger word-level inverse is restricted to accepted tagged words.
Unrestricted literals at marker codepoints would violate this statement. -/
theorem decode_encode_word [DecidableEq α] (test : C → α → Bool)
    (code : Fin n → α) (hinj : Function.Injective code)
    (r : Regex (Sum C (Fin n))) (hfresh : Fresh test code r)
    (word : List (Sum α (Fin n))) (hword : word ∈ r.denote (taggedTest test)) :
    (word.map (encode code)).map (decode code) = word := by
  induction r generalizing word with
  | zero => exact False.elim hword
  | eps =>
      have hw : word = [] := (Language.mem_one word).mp hword
      simp [hw]
  | atom c =>
      obtain ⟨a, ha, rfl⟩ := hword
      cases c with
      | inl c =>
          cases a with
          | inl a =>
              have hc : ∀ marker, test c (code marker) = false :=
                hfresh c (by simp [literalAtoms])
              simp only [List.map_singleton, encode,
                decode_accepted_literal test code c hc a ha]
          | inr marker => simp [taggedTest] at ha
      | inr marker =>
          cases a with
          | inl a => simp [taggedTest] at ha
          | inr other =>
              simp only [List.map_singleton, encode, decode_code code hinj]
  | alt left right ihl ihr =>
      obtain ⟨hl, hr⟩ := (fresh_alt test code left right).mp hfresh
      exact ((Language.mem_add _ _ _).mp hword).elim (ihl hl word) (ihr hr word)
  | concat left right ihl ihr =>
      obtain ⟨hl, hr⟩ := (fresh_concat test code left right).mp hfresh
      obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hword
      simp only [List.map_append, ihl hl x hx, ihr hr y hy]
  | star body ih =>
      obtain ⟨chunks, rfl, hchunks⟩ := Language.mem_kstar.mp hword
      clear hword
      induction chunks with
      | nil => rfl
      | cons chunk chunks ihchunks =>
          have hc := ih hfresh chunk (hchunks chunk (by simp))
          have hs := ihchunks (fun x hx => hchunks x (by simp [hx]))
          simpa only [List.flatten_cons, List.map_append, hc, hs]

theorem encode_injective_on_accepted [DecidableEq α] (test : C → α → Bool)
    (code : Fin n → α) (hinj : Function.Injective code)
    (left right : Regex (Sum C (Fin n)))
    (hleft : Fresh test code left) (hright : Fresh test code right)
    {x y : List (Sum α (Fin n))}
    (hx : x ∈ left.denote (taggedTest test))
    (hy : y ∈ right.denote (taggedTest test))
    (hsame : x.map (encode code) = y.map (encode code)) : x = y := by
  have h := congrArg (List.map (decode code)) hsame
  simpa only [decode_encode_word test code hinj left hleft x hx,
    decode_encode_word test code hinj right hright y hy] using h

/-- Scalar inclusion reflects exactly to tagged inclusion under the guard. -/
theorem scalar_included_iff [DecidableEq α] (test : C → α → Bool)
    (code : Fin n → α) (hinj : Function.Injective code)
    (left right : Regex (Sum C (Fin n)))
    (hleft : Fresh test code left) (hright : Fresh test code right) :
    left.denote (scalarTest test code) ≤ right.denote (scalarTest test code) ↔
      left.denote (taggedTest test) ≤ right.denote (taggedTest test) := by
  constructor
  · intro h
    rw [← decode_denote test code hinj left hleft,
      ← decode_denote test code hinj right hright]
    exact Set.image_mono h
  · intro h
    rw [← encode_denote test code left, ← encode_denote test code right]
    exact Set.image_mono h

theorem scalar_equivalent_iff [DecidableEq α] (test : C → α → Bool)
    (code : Fin n → α) (hinj : Function.Injective code)
    (left right : Regex (Sum C (Fin n)))
    (hleft : Fresh test code left) (hright : Fresh test code right) :
    left.denote (scalarTest test code) = right.denote (scalarTest test code) ↔
      left.denote (taggedTest test) = right.denote (taggedTest test) := by
  simp only [le_antisymm_iff,
    scalar_included_iff test code hinj left right hleft hright,
    scalar_included_iff test code hinj right left hright hleft]

/-- A positive scalar inclusion result implies the original concrete relation
for any pool and every refinement state. -/
theorem abstract_scalar_included [DecidableEq C] [DecidableEq α]
    (pool : List (Regex C)) (active : Finset (Marker pool))
    (test : C → α → Bool) (code : Marker pool → α)
    (hinj : Function.Injective code) (left right : Regex C)
    (hleft : freshGuard pool test code left = true)
    (hright : freshGuard pool test code right = true)
    (h : (abstract pool active left).denote (scalarTest test code) ≤
      (abstract pool active right).denote (scalarTest test code)) :
    left.denote test ≤ right.denote test := by
  apply abstract_included pool active test left right
  exact (scalar_included_iff test code hinj _ _
    (freshGuard_abstract_literals pool test code left hleft active)
    (freshGuard_abstract_literals pool test code right hright active)).mp h

theorem abstract_scalar_equivalent [DecidableEq C] [DecidableEq α]
    (pool : List (Regex C)) (active : Finset (Marker pool))
    (test : C → α → Bool) (code : Marker pool → α)
    (hinj : Function.Injective code) (left right : Regex C)
    (hleft : freshGuard pool test code left = true)
    (hright : freshGuard pool test code right = true)
    (h : (abstract pool active left).denote (scalarTest test code) =
      (abstract pool active right).denote (scalarTest test code)) :
    left.denote test = right.denote test := by
  apply abstract_equivalent pool active test left right
  exact (scalar_equivalent_iff test code hinj _ _
    (freshGuard_abstract_literals pool test code left hleft active)
    (freshGuard_abstract_literals pool test code right hright active)).mp h

/-- The guard may be checked before public-AST normalization, as in Fix02. -/
theorem public_scalar_included [DecidableEq C] [DecidableEq α]
    (pool : List (Regex C)) (active : Finset (Marker pool))
    (test : C → α → Bool) (code : Marker pool → α)
    (hinj : Function.Injective code) (left right : PublicAst C)
    (hleft : publicFreshGuard pool test code left = true)
    (hright : publicFreshGuard pool test code right = true)
    (h : (abstract pool active (PublicAst.normalize left)).denote (scalarTest test code) ≤
      (abstract pool active (PublicAst.normalize right)).denote (scalarTest test code)) :
    PublicAst.denote test left ≤ PublicAst.denote test right := by
  rw [← PublicAst.normalize_correct test left, ← PublicAst.normalize_correct test right]
  apply abstract_included pool active test _ _
  exact (scalar_included_iff test code hinj _ _
    (publicFreshGuard_abstract_literals pool test code left hleft active)
    (publicFreshGuard_abstract_literals pool test code right hright active)).mp h

theorem public_scalar_equivalent [DecidableEq C] [DecidableEq α]
    (pool : List (Regex C)) (active : Finset (Marker pool))
    (test : C → α → Bool) (code : Marker pool → α)
    (hinj : Function.Injective code) (left right : PublicAst C)
    (hleft : publicFreshGuard pool test code left = true)
    (hright : publicFreshGuard pool test code right = true)
    (h : (abstract pool active (PublicAst.normalize left)).denote (scalarTest test code) =
      (abstract pool active (PublicAst.normalize right)).denote (scalarTest test code)) :
    PublicAst.denote test left = PublicAst.denote test right := by
  apply le_antisymm
  · exact public_scalar_included pool active test code hinj left right hleft hright h.le
  · exact public_scalar_included pool active test code hinj right left hright hleft h.ge

/-- The finite dictionary uses the already checked allocation policy. -/
def allocatedCode (n : Nat) (marker : Fin n) : Nat :=
  CegarAgreement.markerBase + marker.val

theorem allocatedCode_injective (n : Nat) : Function.Injective (allocatedCode n) := by
  intro first second heq
  apply Fin.ext
  exact Nat.add_left_cancel heq

theorem allocatedCode_checked (n : Nat) (hcapacity : n ≤ CegarAgreement.markerCapacity)
    (marker : Fin n) :
    CegarAgreement.markerCode marker.val = some (allocatedCode n marker) := by
  have hlt : marker.val < CegarAgreement.markerCapacity := lt_of_lt_of_le marker.isLt hcapacity
  simp [CegarAgreement.markerCode, hlt, allocatedCode]

theorem allocatedCode_isScalar (n : Nat) (hcapacity : n ≤ CegarAgreement.markerCapacity)
    (marker : Fin n) : IsScalar (allocatedCode n marker) := by
  have h := CegarAgreement.markerCode_some _ _ (allocatedCode_checked n hcapacity marker)
  exact ⟨h.2.2.2, Or.inr (by omega)⟩

/-- Every allocated value is a genuine Unicode scalar, above the surrogate gap. -/
def allocatedScalar (n : Nat) (hcapacity : n ≤ CegarAgreement.markerCapacity)
    (marker : Fin n) : Scalar :=
  ⟨allocatedCode n marker, allocatedCode_isScalar n hcapacity marker⟩

theorem allocatedScalar_injective (n : Nat) (hcapacity : n ≤ CegarAgreement.markerCapacity) :
    Function.Injective (allocatedScalar n hcapacity) := by
  intro first second heq
  exact allocatedCode_injective n (congrArg Subtype.val heq)

theorem allocatedScalar_outside_ascii (n : Nat) (hcapacity : n ≤ CegarAgreement.markerCapacity)
    (marker : Fin n) : Alphabet.ascii.admits (allocatedScalar n hcapacity marker) = false := by
  have h := CegarAgreement.markerCode_some _ _ (allocatedCode_checked n hcapacity marker)
  simp only [Alphabet.admits, allocatedScalar]
  apply decide_eq_false_iff_not.mpr
  omega

/-- The final scalar specialization discharges marker injectivity and validity;
the original runtime guard remains explicit and executable. -/
theorem allocated_public_equivalent [DecidableEq C]
    (pool : List (Regex C)) (active : Finset (Marker pool))
    (test : C → Scalar → Bool) (hcapacity : pool.length ≤ CegarAgreement.markerCapacity)
    (left right : PublicAst C)
    (hleft : publicFreshGuard pool test (allocatedScalar pool.length hcapacity) left = true)
    (hright : publicFreshGuard pool test (allocatedScalar pool.length hcapacity) right = true)
    (h : (abstract pool active (PublicAst.normalize left)).denote
        (scalarTest test (allocatedScalar pool.length hcapacity)) =
      (abstract pool active (PublicAst.normalize right)).denote
        (scalarTest test (allocatedScalar pool.length hcapacity))) :
    PublicAst.denote test left = PublicAst.denote test right :=
  public_scalar_equivalent pool active test (allocatedScalar pool.length hcapacity)
    (allocatedScalar_injective pool.length hcapacity) left right hleft hright h

theorem allocated_public_included [DecidableEq C]
    (pool : List (Regex C)) (active : Finset (Marker pool))
    (test : C → Scalar → Bool) (hcapacity : pool.length ≤ CegarAgreement.markerCapacity)
    (left right : PublicAst C)
    (hleft : publicFreshGuard pool test (allocatedScalar pool.length hcapacity) left = true)
    (hright : publicFreshGuard pool test (allocatedScalar pool.length hcapacity) right = true)
    (h : (abstract pool active (PublicAst.normalize left)).denote
        (scalarTest test (allocatedScalar pool.length hcapacity)) ≤
      (abstract pool active (PublicAst.normalize right)).denote
        (scalarTest test (allocatedScalar pool.length hcapacity))) :
    PublicAst.denote test left ≤ PublicAst.denote test right :=
  public_scalar_included pool active test (allocatedScalar pool.length hcapacity)
    (allocatedScalar_injective pool.length hcapacity) left right hleft hright h

/-! ## Executable scalar searches in the proved CEGAR scheduler -/

open CegarLoop

/-- Only a counterexample hint is decoded. A negative abstract result still
cannot escape the scheduler as a concrete negative answer. -/
def decodeResult [DecidableEq α] (code : Fin n → α) :
    BoundedSearch.Result α → BoundedSearch.Result (Sum α (Fin n))
  | .found word => .found (word.map (decode code))
  | .exhausted => .exhausted
  | .unknown => .unknown

theorem decodeResult_exhausted_iff [DecidableEq α] (code : Fin n → α)
    (result : BoundedSearch.Result α) :
    decodeResult code result = .exhausted ↔ result = .exhausted := by
  cases result <;> simp [decodeResult]

def scalarProbe [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (pool : List (Regex C)) (code : Marker pool → α) (budgets : Nat → Option Bounds)
    (active : Finset (Marker pool)) (index : Nat) :
    Option (BoundedSearch.Result (Sum α (Marker pool))) :=
  (budgets index).map fun bounds => decodeResult code
    (boundedAttempt relation (scalarTest test code)
      (abstract pool active left) (abstract pool active right) bounds)

theorem scalarProbe_positive [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : Regex C)
    (pool : List (Regex C)) (code : Marker pool → α) (hinj : Function.Injective code)
    (hleft : freshGuard pool test code left = true)
    (hright : freshGuard pool test code right = true)
    (budgets : Nat → Option Bounds) (active : Finset (Marker pool)) (index : Nat)
    (h : scalarProbe relation test left right pool code budgets active index = some .exhausted) :
    Holds relation (left.denote test) (right.denote test) := by
  cases hb : budgets index with
  | none => simp [scalarProbe, hb] at h
  | some bounds =>
      have checked : boundedAttempt relation (scalarTest test code)
          (abstract pool active left) (abstract pool active right) bounds = .exhausted := by
        apply (decodeResult_exhausted_iff code _).mp
        simpa [scalarProbe, hb] using h
      have ha := boundedAttempt_exhausted relation (scalarTest test code)
        (abstract pool active left) (abstract pool active right) bounds checked
      cases relation with
      | equivalent =>
          exact abstract_scalar_equivalent pool active test code hinj left right hleft hright ha
      | included =>
          exact abstract_scalar_included pool active test code hinj left right hleft hright ha

/-- The source-facing wrapper checks original public trees. A rejected alphabet
gate, initially empty pool, or collision routes directly to concrete analysis.
The Boolean gate abstracts the configured-alphabet policy; time remains the
shared cooperative budget supplier from the earlier loop model. -/
def mayAbstract (pool : List (Regex C)) (test : C → α → Bool)
    (code : Marker pool → α) (left right : PublicAst C) (allowMarkers : Bool) : Bool :=
  allowMarkers && !pool.isEmpty &&
    publicFreshGuard pool test code left && publicFreshGuard pool test code right

theorem mayAbstract_guards (pool : List (Regex C)) (test : C → α → Bool)
    (code : Marker pool → α) (left right : PublicAst C) (allowMarkers : Bool)
    (h : mayAbstract pool test code left right allowMarkers = true) :
    publicFreshGuard pool test code left = true ∧
      publicFreshGuard pool test code right = true := by
  simp only [mayAbstract, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

def runScalarBounded [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : PublicAst C)
    (pool : List (Regex C)) (code : Marker pool → α) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds) : Report α :=
  let l := PublicAst.normalize left
  let r := PublicAst.normalize right
  if mayAbstract pool test code left right allowMarkers then
    loop pool (scalarProbe relation test l r pool code budgets)
      (boundedConcrete relation test l r budgets) maxRefinements Finset.univ 0
  else fallback (boundedConcrete relation test l r budgets) 0

theorem runScalarBounded_sound [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : PublicAst C)
    (pool : List (Regex C)) (code : Marker pool → α) (hinj : Function.Injective code)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    (runScalarBounded relation test left right pool code allowMarkers
      maxRefinements budgets).answer.Sound relation
        (PublicAst.denote test left) (PublicAst.denote test right) := by
  rw [← PublicAst.normalize_correct test left, ← PublicAst.normalize_correct test right]
  unfold runScalarBounded
  split
  next h =>
    obtain ⟨hl, hr⟩ := mayAbstract_guards pool test code left right allowMarkers h
    apply loop_sound
    · exact scalarProbe_positive relation test _ _ pool code hinj
        (publicFreshGuard_normalize pool test code left hl)
        (publicFreshGuard_normalize pool test code right hr) budgets
    · exact boundedConcrete_sound relation test _ _ budgets
  next h =>
    exact fallback_sound relation _ _ _
      (boundedConcrete_sound relation test _ _ budgets) 0

theorem runScalarBounded_rejected [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : PublicAst C)
    (pool : List (Regex C)) (code : Marker pool → α) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (h : mayAbstract pool test code left right allowMarkers = false) :
    runScalarBounded relation test left right pool code allowMarkers maxRefinements budgets =
      fallback (boundedConcrete relation test (PublicAst.normalize left)
        (PublicAst.normalize right) budgets) 0 := by
  simp only [runScalarBounded, h, Bool.false_eq_true, ↓reduceIte]

theorem runScalarBounded_bounds [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : PublicAst C)
    (pool : List (Regex C)) (code : Marker pool → α) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    (runScalarBounded relation test left right pool code allowMarkers
      maxRefinements budgets).abstractCalls ≤ maxRefinements + 1 ∧
    (runScalarBounded relation test left right pool code allowMarkers
      maxRefinements budgets).refinements ≤ min maxRefinements pool.length ∧
    (runScalarBounded relation test left right pool code allowMarkers
      maxRefinements budgets).concreteCalls ≤ 1 := by
  unfold runScalarBounded
  split
  next h =>
    obtain ⟨ha, hr, hp, hc⟩ := loop_bounds pool
      (scalarProbe relation test (PublicAst.normalize left) (PublicAst.normalize right)
        pool code budgets)
      (boundedConcrete relation test (PublicAst.normalize left) (PublicAst.normalize right)
        budgets) maxRefinements Finset.univ 0
    exact ⟨ha, le_min hr (by simpa using hp), hc⟩
  next h =>
    cases hc : boundedConcrete relation test (PublicAst.normalize left)
        (PublicAst.normalize right) budgets 0 <;> simp [fallback, hc]

/-- Negative answers still originate exclusively from concrete search. This
fact does not need code injectivity: even an arbitrary hint can only refine. -/
theorem runScalarBounded_negative_origin [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : PublicAst C)
    (pool : List (Regex C)) (code : Marker pool → α) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds) (witness : Option (List α))
    (h : (runScalarBounded relation test left right pool code allowMarkers
      maxRefinements budgets).answer = .no witness) :
    ∃ index, boundedConcrete relation test (PublicAst.normalize left)
      (PublicAst.normalize right) budgets index = some (.no witness) := by
  unfold runScalarBounded at h
  split at h
  next accepted =>
    exact loop_negative_origin pool
      (scalarProbe relation test (PublicAst.normalize left) (PublicAst.normalize right)
        pool code budgets)
      (boundedConcrete relation test (PublicAst.normalize left) (PublicAst.normalize right)
        budgets) maxRefinements Finset.univ 0 witness h
  next rejected =>
    cases hc : boundedConcrete relation test (PublicAst.normalize left)
        (PublicAst.normalize right) budgets 0 with
    | none => simp [fallback, hc] at h
    | some answer =>
        have heq : answer = .no witness := by simpa [fallback, hc] using h
        exact ⟨0, heq ▸ hc⟩

/-- Every returned scalar-loop negative has a minimum-symbol-length concrete
counterexample, including negatives reached by a rejected entry guard. -/
theorem runScalarBounded_no_shortest [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : PublicAst C)
    (pool : List (Regex C)) (code : Marker pool → α) (allowMarkers : Bool)
    (maxRefinements : Nat) (budgets : Nat → Option Bounds) (witness : Option (List α))
    (h : (runScalarBounded relation test left right pool code allowMarkers
      maxRefinements budgets).answer = .no witness) :
    ∃ word, witness = some word ∧
      BadWord relation (PublicAst.denote test left) (PublicAst.denote test right) word ∧
      ∀ other, BadWord relation (PublicAst.denote test left) (PublicAst.denote test right) other →
        word.length ≤ other.length := by
  obtain ⟨index, horigin⟩ := runScalarBounded_negative_origin relation test left right
    pool code allowMarkers maxRefinements budgets witness h
  cases hb : budgets index with
  | none => simp [boundedConcrete, hb] at horigin
  | some bounds =>
      have heq : fromBounded (boundedAttempt relation test (PublicAst.normalize left)
          (PublicAst.normalize right) bounds) = .no witness := by
        simpa [boundedConcrete, hb] using horigin
      cases ha : boundedAttempt relation test (PublicAst.normalize left)
          (PublicAst.normalize right) bounds with
      | exhausted => simp [ha, fromBounded] at heq
      | unknown => simp [ha, fromBounded] at heq
      | found word =>
          have hw : witness = some word := by simpa [ha, fromBounded, eq_comm] using heq
          refine ⟨word, hw, ?_⟩
          simpa only [PublicAst.normalize_correct] using
            boundedAttempt_found relation test (PublicAst.normalize left)
              (PublicAst.normalize right) bounds word ha

/-- Definitive scalar-loop answers agree with the total finite Antimirov
decision and hence, by the existing agreement theorems, with Thompson. -/
theorem runScalarBounded_agreement [DecidableEq C] [Fintype α] [LinearOrder α]
    (relation : Relation) (test : C → α → Bool) (left right : PublicAst C)
    (pool : List (Regex C)) (code : Marker pool → α) (hinj : Function.Injective code)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (hdef : (runScalarBounded relation test left right pool code allowMarkers
      maxRefinements budgets).answer.verdict ≠ .unknown) :
    (runScalarBounded relation test left right pool code allowMarkers
      maxRefinements budgets).answer.verdict =
      (CegarAgreement.totalAnswer relation test (PublicAst.normalize left)
        (PublicAst.normalize right)).verdict := by
  have hs := runScalarBounded_sound relation test left right pool code hinj
    allowMarkers maxRefinements budgets
  rw [← PublicAst.normalize_correct test left, ← PublicAst.normalize_correct test right] at hs
  exact Policies.definitive_agreement (Answer.sound_verdict relation _ _ _ hs)
    (Answer.sound_verdict relation _ _ _
      (CegarAgreement.totalAnswer_sound relation test _ _)) hdef
    (CegarAgreement.totalAnswer_definitive relation test _ _)

end RegexRel.CegarEncoding
