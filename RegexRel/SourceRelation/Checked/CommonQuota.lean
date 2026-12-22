module

public import RegexRel.SourceRelation.Checked.PublicationFamily

/-! Infer the complete set of possible common regular-file limits from
two process images. Either observation can be shorter, and distinct
panic threads are permitted. The receiver reads no supplied quota. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Coupled

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input projection)
open StreamCapture (Port)
open InterruptedProcess (Native observe)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open StreamRecord (healthy header)
open StreamEmission (full full_iff healthy_shape)

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384


inductive Range where
  | exact (n : Nat)
  | atLeast (n : Nat)
  deriving DecidableEq, Repr

def Range.admits : Range → Nat → Prop
  | .exact n, k => k = n
  | .atLeast n, k => n ≤ k

def Range.first : Range → Nat
  | .exact n | .atLeast n => n

theorem Range.least (r : Range) :
    r.admits r.first ∧ ∀ k, r.admits k → r.first ≤ k := by
  cases r <;> simp [admits, first]

/-- An independent thread may be observed precisely on a strict write failure. -/
def Written (src dst : Native) (k : Nat) : Prop :=
  (src.out.size ≤ k ∧ dst = src) ∨
  (k < src.out.size ∧ ∃ t, 0 < t ∧ t < 2^64 ∧ dst = StreamEmission.signal src.out k t)

def agrees (src dst : Native) (k : Nat) : Bool :=
  if k < src.out.size then
    match StreamCapture.recover dst with
    | some (.stdout _) => decide (dst.out = src.out.extract 0 k)
    | _ => false
  else decide (dst = src)

theorem agrees_iff (u v : Native) (k : Nat) :
    agrees u v k = true ↔ Written u v k := by
  unfold Written agrees
  by_cases short : k < u.out.size
  · rw [ite_eq_left short]
    simp only [Nat.not_le.mpr short, false_and, false_or, short, true_and]
    constructor
    · intro ok
      cases e : StreamCapture.recover v with
      | none => simp [e] at ok
      | some port =>
        cases port with
        | stderr => simp [e] at ok
        | stdout t =>
          obtain ⟨status,pos,lt,err⟩ := (StreamCapture.stdout_iff ..).mp e
          have out : v.out = u.out.extract 0 k := by simpa [e] using ok
          exact ⟨t,pos,lt,by simp [StreamEmission.signal,← status,← out,← err]⟩
    · rintro ⟨t,pos,lt,rfl⟩
      have good := (StreamEmission.generated_signal pos lt short).1
      simp [good,StreamEmission.signal] at *
  · simp [short,Nat.le_of_not_gt short]

def infer (x y : Native) : Range :=
  let k := max x.out.size y.out.size
  if x.status = -6 ∨ y.status = -6 then .exact k else .atLeast k

theorem Written.size {u v : Native} {k : Nat} (h : Written u v k) :
    v.out.size = min k u.out.size := by
  rcases h with ⟨le,rfl⟩ | ⟨lt,t,hp,hb,rfl⟩
  · exact (Nat.min_eq_right le).symm
  · simp [StreamEmission.signal]

theorem Written.status {u v : Native} {k : Nat} (h : Written u v k) (ok : 0 ≤ u.status) :
    (v.status = -6 ↔ k < u.out.size) ∧ (v.status ≠ -6 → v = u) := by
  rcases h with ⟨le,rfl⟩ | ⟨lt,t,hp,hb,rfl⟩
  · exact ⟨by omega,fun _ => rfl⟩
  · simp [lt, StreamEmission.signal]

theorem Written.hook {u v : Native} {k : Nat} (h : Written u v k) (ok : 0 ≤ u.status)
    (cut : v.status = -6) :
    ∃ t, StreamCapture.recover v = some (.stdout t) ∧
      v = StreamEmission.signal u.out k t ∧ v.out.size = k := by
  rcases h with ⟨_,rfl⟩ | ⟨lt,t,hp,hb,rfl⟩
  · omega
  · obtain ⟨hook,s,_⟩ := StreamEmission.generated_signal hp hb lt
    exact ⟨t,hook,rfl,s⟩

theorem inferred {u v x y : Native} {k : Nat} (hu : 0 ≤ u.status) (hv : 0 ≤ v.status)
    (l : Written u x k) (r : Written v y k) :
    infer x y = (if k < max u.out.size v.out.size then .exact k
      else .atLeast (max u.out.size v.out.size)) := by
  simp only [infer, l.size, r.size, (l.status hu).1, (r.status hv).1, lt_max_iff]
  split <;> congr 1 <;> omega

theorem equivalence_class {u v x y : Native} {k : Nat} (hu : 0 ≤ u.status) (hv : 0 ≤ v.status)
    (l : Written u x k) (r : Written v y k) (j : Nat) :
    Written u x j ∧ Written v y j ↔ (infer x y).admits j := by
  constructor
  · rintro ⟨a,b⟩
    rw [inferred hu hv a b]
    split <;> simp [Range.admits]; omega
  · rw [inferred hu hv l r]
    split
    · rintro (h : j = k)
      exact h.symm ▸ And.intro l r
    · intro ge
      change max u.out.size v.out.size ≤ j at ge
      exact ⟨.inl ⟨by omega,(l.status hu).2 (fun e => by have := (l.status hu).1.mp e; omega)⟩,
        .inl ⟨by omega,(r.status hv).2 (fun e => by have := (r.status hv).1.mp e; omega)⟩⟩

/-- Evaluate only at the least candidate, even when both writes completed. -/
def solve (u v x y : Native) : Option Range :=
  let q := infer x y
  if agrees u x q.first = true ∧ agrees v y q.first = true then some q else none

theorem solve_iff {u v x y : Native} {q : Range} (hu : 0 ≤ u.status) (hv : 0 ≤ v.status) :
    solve u v x y = some q ↔ q = infer x y ∧
      ∀ k, (Written u x k ∧ Written v y k ↔ q.admits k) := by
  unfold solve
  dsimp only
  split
  · next h =>
    simp only [agrees_iff] at h
    constructor
    · intro eq
      cases eq
      exact ⟨rfl,equivalence_class hu hv h.1 h.2⟩
    · rintro ⟨rfl,_⟩
      rfl
  · next h =>
    simp only [agrees_iff] at h
    refine ⟨fun e => (nomatch e),?_⟩
    rintro ⟨rfl,eq⟩
    exact (h ((eq _).mpr (Range.least _).1)).elim

theorem solve_none {u v x y : Native} (hu : 0 ≤ u.status) (hv : 0 ≤ v.status) :
    solve u v x y = none ↔ ¬ ∃ k, Written u x k ∧ Written v y k := by
  constructor
  · rintro no ⟨k,l,r⟩
    have ok := (solve_iff (x := x) (y := y) hu hv).mpr
      ⟨rfl,equivalence_class hu hv l r⟩
    rw [no] at ok
    contradiction
  · intro no
    cases ok : solve u v x y with
    | none => rfl
    | some q =>
      exact (no ⟨q.first,((solve_iff hu hv).mp ok).2 _ |>.mpr q.least.1⟩).elim

end RegexRel.SourceRelation.Checked.Coupled
