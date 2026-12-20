module

public import RegexRel.SourceMatch.ResidualMemo

/-!
A refinement to individual writes. The journal covers the state vector,
the two public maps, and every private memo insertion inside a recursive
call. Each legal write grows exactly one collection by one occupied row.
The fresh-state branch needs the pushed vector element to justify its
ID binding, then that binding to justify publication of the edge.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Residual

open MatchRelD1MirInit
open RustResidualMatch (Model)
open RustResidualCache (Entry lookup)
open RustPublicParsedMatch (sourceWord)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MirAntimirov (Config)
open MatchSource (Samples)
open ResidualWrites (Adds)

structure Tables (K J V : Type) where
  states : List K
  ids : Rows K
  transitions : Rows EdgeKey
  memo : Memo J V

variable {K J V : Type}

def tables (s : State K) (a : Memo J V) : Tables K J V :=
  ⟨s.store.states,s.store.ids,s.outer,a⟩

def Tables.count (t : Tables K J V) : Nat :=
  t.states.length + t.ids.size + t.transitions.size + t.memo.length

variable [DecidableEq J]

inductive Write (inner : Key K) (outer : Key EdgeKey) (hash : J → UInt64) (cap : Nat)
    (t : Tables K J V) : Tables K J V → Prop where
  | cache {key : J} {value : V} (absent : lookup hash key t.memo = none) :
      Write inner outer hash cap t {t with memo := ⟨hash key,key,value⟩ :: t.memo}
  | push {key : K} (absent : inner.get t.ids key = none) (room : t.states.length < cap) :
      Write inner outer hash cap t {t with states := t.states ++ [key]}
  | bind {key : K} {id : Nat} (absent : inner.get t.ids key = none)
      (pushed : t.states[id]? = some key) :
      Write inner outer hash cap t {t with ids := inner.put t.ids key id}
  | publish {pair : EdgeKey} {key : K} {id : Nat} (miss : outer.get t.transitions pair = none)
      (bound : inner.get t.ids key = some id) :
      Write inner outer hash cap t {t with transitions := outer.put t.transitions pair id}

inductive Journal (inner : Key K) (outer : Key EdgeKey) (hash : J → UInt64) (cap : Nat)
    (t : Tables K J V) : Tables K J V → Prop where
  | nil : Journal inner outer hash cap t t
  | add {u v} (prior : Journal inner outer hash cap t u)
      (step : Write inner outer hash cap u v) : Journal inner outer hash cap t v

variable {inner : Key K} {outer : Key EdgeKey} {hash : J → UInt64} {cap : Nat}
  {t u v : Tables K J V} {s r : State K} {a b : Memo J V}

theorem Write.count (step : Write inner outer hash cap t u) : u.count = t.count + 1 := by
  cases step <;> simp only [Tables.count,Key.size_put,List.length_cons,List.length_append,
    List.length_nil] <;> omega

theorem Journal.trans (left : Journal inner outer hash cap t u) (right : Journal inner outer hash cap u v) :
    Journal inner outer hash cap t v := by
  induction right with
  | nil => exact left
  | add _ step ih => exact .add ih step

theorem Journal.monotone (run : Journal inner outer hash cap t u) : t.count ≤ u.count := by
  induction run with
  | nil => exact Nat.le_refl _
  | add _ step ih => rw [step.count]; exact Nat.le.step ih

theorem Journal.at_count (run : Journal inner outer hash cap t u)
    (n : Nat) (start : t.count ≤ n) (stop : n ≤ u.count) :
    ∃ x, Journal inner outer hash cap t x ∧ x.count = n ∧ Journal inner outer hash cap x u := by
  induction run with
  | nil => exact ⟨_,.nil,Nat.le_antisymm start stop,.nil⟩
  | @add prev next _ step ih =>
    by_cases last : n = next.count
    · exact ⟨_,.add ‹_› step,last.symm,.nil⟩
    · rw [step.count] at stop last
      obtain ⟨x,pre,eq,post⟩ := ih (by omega)
      exact ⟨x,pre,eq,.add post step⟩

theorem journal_memo {allowed : J → Prop} (added : Adds hash allowed a b) (s : State K) :
    Journal inner outer hash cap (tables s a) (tables s b) := by
  induction added with
  | nil => exact .nil
  | put _ _ miss ih => exact .add ih (.cache miss)

variable [DecidableEq K] {m : Model K} {ops : PrivateMemo m (Memo J V)} {rule : Rule ops}
  {letter : J → Scalar}

theorem Action.journal {move : Move K (Memo J V)} {c : Scalar}
    (act : Action inner outer ops cap s a c move) (ok : Safe inner outer rule cap s a)
    (writes : Writes rule letter) :
    Journal inner outer rule.hash cap (tables s a) (tables move.after move.memo) := by
  have cached := journal_memo (cap := cap) (inner := inner) (outer := outer)
    (act.writes ok writes) s
  cases act with
  | hit => exact .nil
  | refuse => exact cached
  | share miss _ _ shared => exact cached.add (.publish miss shared)
  | @fresh key next updated miss found solved absent room =>
    let fields := tables s updated
    let pushed := {fields with states := fields.states ++ [next]}
    let bound := {pushed with ids := inner.put pushed.ids next fields.states.length}
    have push : Write inner outer rule.hash cap fields pushed := .push absent room
    have bind : Write inner outer rule.hash cap pushed bound :=
      .bind absent (by simp [pushed])
    have ready : inner.get bound.ids next = some fields.states.length := by
      simp [bound,Key.put_get]
    exact ((cached.add push).add bind).add (.publish miss ready)

theorem History.journal {word : List Scalar} (h : History inner outer ops cap s a word r b)
    (ok : Safe inner outer rule cap s a) (writes : Writes rule letter) :
    Journal inner outer rule.hash cap (tables s a) (tables r b) := by
  induction h with
  | nil => exact .nil
  | cons step _ ih => exact (step.journal ok writes).trans (ih (step.safe ok))

theorem Certificate.write_peak {worker : Worker} {start : K} {input : String} {cfg : Config}
    {samples : Samples} {bound : Nat} {out : Result K (Memo J V)}
    (cert : Certificate worker inner outer rule start input cfg samples bound out)
    (writes : Writes rule letter) (n : Nat) :
    (∃ x : Tables K J V,
      Journal inner outer rule.hash cfg.cap (Residual.tables (seed worker inner start) []) x ∧
      x.count = n ∧ Journal inner outer rule.hash cfg.cap x (Residual.tables out.live out.memo)) ↔
    2 ≤ n ∧ n ≤ occupancy out.live out.memo := by
  have init : (Residual.tables (seed worker inner start) ([] : Memo J V)).count = 2 := by
    rw [seed_eq]
    rfl
  constructor
  · rintro ⟨x,first,rfl,last⟩
    rw [← init]
    exact ⟨first.monotone,last.monotone⟩
  · rintro ⟨lo,hi⟩
    exact (cert.history.journal cert.initial writes).at_count n (init.symm ▸ lo) hi

end RegexRel.SourceMatch.Residual
