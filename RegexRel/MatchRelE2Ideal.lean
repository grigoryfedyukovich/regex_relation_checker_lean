module

public import RegexRel.RustResidualMatch

@[expose] public section
namespace RegexRel.MatchRelE2

open RustResidualMatch

variable {K : Type}

/-- The resource-independent scan attempts the current scalar before testing
whether its successor is structurally dead. -/
def attempted (m : Model K) : K → List Scalar → List Scalar
  | _, [] => []
  | k, c :: cs =>
    let q := m.step k c
    c :: if m.dead q then [] else attempted m q cs

def idealKeys (m : Model K) (k : K) (word : List Scalar) : List K :=
  prefixes m k (attempted m k word)

theorem attempted_cons (m : Model K) (k : K) (c : Scalar) (cs : List Scalar) :
    idealKeys m k (c :: cs) =
      k :: if m.dead (m.step k c) then [m.step k c] else idealKeys m (m.step k c) cs := by
  simp only [idealKeys, attempted, prefixes]
  split <;> rfl

theorem initial_key_counted [DecidableEq K] (m : Model K) (k : K) (word : List Scalar) :
    k ∈ (idealKeys m k word).toFinset ∧ 1 ≤ (idealKeys m k word).toFinset.card :=
  let present := List.mem_toFinset.mpr (prefixes_seed m k (attempted m k word))
  ⟨present, Finset.card_pos.mpr ⟨k,present⟩⟩

theorem attempted_prefix (m : Model K) (k : K) (word : List Scalar) :
    attempted m k word <+: word := by
  induction word generalizing k with
  | nil => exact List.prefix_rfl
  | cons c cs ih =>
    simp only [attempted, List.prefix_cons_inj]
    split
    · exact List.nil_prefix
    · exact ih _

theorem attempted_bound (m : Model K) (k : K) (word : List Scalar) :
    (attempted m k word).length ≤ word.length ∧
      (idealKeys m k word).length = (attempted m k word).length + 1 :=
  ⟨(attempted_prefix m k word).length_le, prefixes_length ..⟩

/-- No successor on this prefix has triggered the structural dead test.
The initial key is intentionally outside the test. -/
def Live (m : Model K) : K → List Scalar → Prop
  | _, [] => True
  | k, c :: cs => m.dead (m.step k c) = false ∧ Live m (m.step k c) cs

theorem first_dead_prefix (m : Model K) (k : K) (prior : List Scalar) (c : Scalar)
    (suffix : List Scalar) (live : Live m k prior)
    (dead : m.dead (m.step (prior.foldl m.step k) c) = true) :
    attempted m k (prior ++ c :: suffix) = prior ++ [c] ∧
      idealKeys m k (prior ++ c :: suffix) = prefixes m k (prior ++ [c]) := by
  suffices h : attempted m k (prior ++ c :: suffix) = prior ++ [c] from
    ⟨h, congrArg (prefixes m k) h⟩
  induction prior generalizing k with
  | nil =>
    change m.dead (m.step k c) = true at dead
    simp [attempted, dead]
  | cons a as ih =>
    obtain ⟨now, later⟩ := live
    simp only [List.cons_append, attempted, now, Bool.false_eq_true, ite_false]
    exact congrArg (List.cons a) (ih _ later dead)

end RegexRel.MatchRelE2
