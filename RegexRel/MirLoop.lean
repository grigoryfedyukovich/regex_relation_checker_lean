module

public import RegexRel.MirLimit

@[expose] public section
namespace RegexRel.MirLoop

open MirTrace MirLocals MirEntry MirDeadline MirLimit
open SliceBackend (Table snapshot intern execute backend)
open RustNfaMatch (Key Report finish expired atLimit)
open RustPublicParsedMatch (sourceWord)

/-- The two indices track committed input and distinct registered subsets.
A charged but refused transition contributes to neither index. -/
inductive Shape : Nat → Nat → Report → List Nat → Prop where
  | done (i : Nat) (cur : Key) (t : Table) (b : Bool) :
      Shape i t.size (finish (snapshot cur t i) b) (normal b)
  | late (i : Nat) (cur : Key) (t : Table) :
      Shape i t.size (expired (snapshot cur t i)) timeoutTrace
  | limit (i : Nat) (cur : Key) (t : Table) (k : Key) :
      Shape i t.size (atLimit (snapshot cur t i) k) limitTrace
  | next {i n : Nat} {r : Report} {xs : List Nat} (known : Bool)
      (tail : Shape (i+1) (n + if known then 0 else 1) r xs) :
      Shape i n r (advanceTrace known ++ xs)

def expected (c : Context) (r : Report) := answer c r (c.subject.length - r.polls)

theorem simulate {c : Context} {w : List Scalar} {cur : Key} {t : Table} {i : Nat} {r : Report}
    (size : i + w.length = c.subject.length) (fits : c.subject.length ≤ maxWord)
    (ran : execute SliceReplay.original c.debug c.g c.slots c.cap c.deadline (ms c)
      w cur t i = some r) (scratch : Key) :
    ∃ xs, run (machine c) xs (head w cur t i scratch) = some (halt (expected c r)) ∧
      Shape i t.size r xs := by
  induction w generalizing cur t i scratch with
  | nil =>
    rw [execute] at ran
    obtain ⟨b,got,rfl⟩ := Option.map_eq_some_iff.mp ran
    refine ⟨normal b,?_,.done i cur t b⟩
    have rest : c.subject.length - (finish (snapshot cur t i) b).polls = 0 := by
      change c.subject.length - i = 0
      simp only [List.length_nil,Nat.add_zero] at size
      omega
    rw [expected,rest]
    exact final_run got t i scratch
  | cons a w ih =>
    have len : i+1 + w.length = c.subject.length := by rw [List.length_cons] at size; omega
    have left : c.subject.length - (i+1) = w.length := by omega
    have space : i < maxWord := by omega
    rw [execute] at ran
    by_cases late : c.deadline ≤ ms c i
    · rw [ite_eq_left late] at ran
      cases ran
      refine ⟨timeoutTrace,?_,.late i cur t⟩
      have rest : c.subject.length - (expired (snapshot cur t i)).polls = w.length := left
      rw [expected,rest]
      exact MirDeadline.timeout late a w cur t scratch
    rw [ite_eq_right late] at ran
    obtain ⟨k,moved,stepResult⟩ := Option.bind_eq_some_iff.mp ran
    have early := Nat.lt_of_not_le late
    by_cases refuse : (!t.contains k && decide (c.cap ≤ t.size)) = true
    · rw [ite_eq_left refuse] at stepResult
      cases stepResult
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at refuse
      refine ⟨limitTrace,?_,.limit i cur t k⟩
      have rest : c.subject.length - (atLimit (snapshot cur t i) k).polls = w.length := left
      rw [expected,rest]
      exact refusal early space moved refuse.1 refuse.2 w scratch
    rw [ite_eq_right refuse] at stepResult
    obtain ⟨xs,path,shape⟩ := ih len stepResult []
    rw [growth] at shape
    exact ⟨_,join (advance early space moved refuse w scratch) path,.next (t.contains k) shape⟩

theorem complete {c : Context} {r : Report}
    (fits : c.subject.length ≤ maxWord)
    (ran : backend SliceReplay.original c.debug c.g c.slots c.cap c.deadline (ms c)
      c.subject = some r) :
    ∃ xs, Ends (machine c) boot (initTrace ++ xs) (halt (expected c r)) ∧ Shape 0 1 r xs := by
  rw [backend] at ran
  obtain ⟨start,got,tail⟩ := Option.bind_eq_some_iff.mp ran
  have len : 0 + (sourceWord c.subject).length = c.subject.length := by
    rw [Nat.zero_add,MatchSubjectIdentity.source_length]
  obtain ⟨xs,path,shape⟩ := simulate len fits tail start
  have one : (intern ∅ start).size = 1 := by
    rw [growth]
    simp
  rw [one] at shape
  exact ⟨xs,⟨join (begin_run got) path,rfl⟩,shape⟩

end RegexRel.MirLoop
