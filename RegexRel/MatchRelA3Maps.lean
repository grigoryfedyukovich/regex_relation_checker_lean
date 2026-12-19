module

public import RegexRel.MatchRelD1Hash
public import RegexRel.RustLinearForm

@[expose] public section

namespace RegexRel.MatchRelA3Maps

open RustResidualAlgebra RustResidualCache

/-- Cached-hash rejection followed by exact kind equality, as in Reg::eq. -/
def regEq (x y : Reg × UInt64) : Bool := decide (x.2 = y.2) && x.1.same y.1

theorem reg_eq_exact (hash : Reg → UInt64) (x y : Reg × UInt64)
    (xHash : x.2 = hash x.1) (yHash : y.2 = hash y.1) :
    regEq x y = true ↔ x.1 = y.1 := by
  simp only [regEq, Bool.and_eq_true, decide_eq_true_eq, Reg.same_iff]
  exact ⟨And.right, fun same => ⟨xHash.trans ((congrArg hash same).trans yHash.symm), same⟩⟩

/-- A shadowed row is invisible through get. The row model describes
pointwise map access only. -/
theorem map_insert_get {K V : Type} [DecidableEq K] (hash : K → UInt64)
    (rows : List (Entry K V)) (key query : K) (value : V) :
    lookup hash query (⟨hash key, key, value⟩ :: rows) =
      if query = key then some value else lookup hash query rows := by
  by_cases same : query = key
  · subst query
    simp [lookup]
  · simp [lookup, same, Ne.symm same]

theorem memo_lookup_exact {K V : Type} [DecidableEq K] (hash : K → UInt64) (run : K → V)
    (rows : List (Entry K V)) (valid : Valid hash run rows) (key : K) :
    lookup hash key rows = if key ∈ rows.map Entry.key then some (run key) else none := by
  induction rows with
  | nil => simp [lookup]
  | cons row rows ih =>
      have rowValid := valid row List.mem_cons_self
      have tailValid : Valid hash run rows := fun e he => valid e (List.mem_cons_of_mem _ he)
      by_cases same : row.key = key
      · simp [lookup, same, rowValid.1, rowValid.2]
      · simpa only [lookup, List.map_cons, List.mem_cons, Ne.symm same, false_or,
          ite_eq_right (fun both : row.bucket = hash key ∧ row.key = key => same both.2)]
          using ih tailValid

theorem memo_lookup_order_independent {K V : Type} [DecidableEq K] (hash : K → UInt64)
    (run : K → V) (a b : List (Entry K V)) (validA : Valid hash run a) (validB : Valid hash run b)
    (keys : ∀ k, k ∈ a.map Entry.key ↔ k ∈ b.map Entry.key) (key : K) :
    lookup hash key a = lookup hash key b := by
  rw [memo_lookup_exact hash run a validA, memo_lookup_exact hash run b validB]
  simp only [keys key]

/-- Once the set and iterator retain the intended members, their enumeration
order cannot affect the resulting structural linear form. -/
theorem normalize_set_order_independent (a b : List Reg) (members : ∀ key, key ∈ a ↔ key ∈ b) :
    RustLinearForm.canonical a = RustLinearForm.canonical b := by
  apply RustLinearForm.form_unique _ _ (RustLinearForm.canonical_form _) (RustLinearForm.canonical_form _)
  ext key
  rw [List.mem_toFinset, List.mem_toFinset, RustLinearForm.mem_canonical, RustLinearForm.mem_canonical,
    members key]

end RegexRel.MatchRelA3Maps
