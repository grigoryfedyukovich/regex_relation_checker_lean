module

public import RegexRel.RegDispatch

@[expose] public section
namespace RegexRel.RegExecution

open RegDispatch RegPrefix
open MirLocals (Context maxWord Raw ms)
open RustNfaMatch (Key Report finish expired atLimit)
open SliceBackend (Table view snapshot card_view intern intern_eq)
open RustPublicParsedMatch (sourceWord)

def normal (c : Context) (seen : Finset Key) (i : Nat) (b : Bool) : Raw :=
  ⟨.decided b,if b then some c.subject else none,if b then some "in_language" else none,
    seen.card,i,ms c i,i+1,0⟩

/-- Reconstruct the live inputs for the next charged iteration from its
predecessor's exit registers. The iterator and poll stay at the outer level. -/
def walk (p : RegInstr.Code) (c : Context) :
    List Scalar → Key → Finset Key → Nat → Option Raw
  | [], cur, seen, i =>
    (SliceReplay.original.finalTest c.debug c.g cur).map (normal c seen i)
  | a :: w, cur, seen, i =>
    if c.deadline ≤ ms c i then
      some ⟨.timeout,none,none,seen.card,i,ms c (i+1),i+2,w.length⟩
    else do
      let action ← body p (seed c cur seen i a)
      match action with
      | .next key t count => walk p c w key t count
      | .refusal rejected visited gen elapsed =>
        some ⟨.stateLimit rejected,none,none,visited,gen,elapsed,i+2,w.length⟩

def execute (p : RegInstr.Code) (c : Context) : Option Raw := do
  let start ← SliceReplay.original.initial c.g c.slots
  walk p c (sourceWord c.subject) start {start} 0

theorem blocked_iff (c : Context) (k : Key) (t : Table) :
    blocked c (view t) k ↔ (!t.contains k && decide (c.cap ≤ t.size)) = true := by
  simp only [blocked,SliceBackend.mem_view,card_view,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,Std.HashSet.contains_eq_false_iff_not_mem]

theorem simulate {c : Context} {w : List Scalar} {cur : Key} {t : Table} {i : Nat} {r : Report}
    (size : i + w.length = c.subject.length) (fits : c.subject.length ≤ maxWord)
    (ran : SliceBackend.execute SliceReplay.original c.debug c.g c.slots c.cap c.deadline (ms c)
      w cur t i = some r) :
    walk RegSyntax.code c w cur (view t) i = some (MirLoop.expected c r) := by
  induction w generalizing cur t i with
  | nil =>
    rw [SliceBackend.execute] at ran
    obtain ⟨b,got,rfl⟩ := Option.map_eq_some_iff.mp ran
    have noneLeft : c.subject.length - (finish (snapshot cur t i) b).polls = 0 := by
      change c.subject.length - i = 0
      simp only [List.length_nil,Nat.add_zero] at size
      omega
    rw [walk,got,Option.map_some,MirLoop.expected,noneLeft]
    cases b <;> rfl
  | cons a w ih =>
    have len : i+1+w.length = c.subject.length := by rw [List.length_cons] at size; omega
    have left : c.subject.length - (i+1) = w.length := by omega
    have space : i < maxWord := by omega
    rw [SliceBackend.execute] at ran
    rw [walk]
    by_cases late : c.deadline ≤ ms c i
    · rw [ite_eq_left late] at ran ⊢
      cases ran
      have h : c.subject.length - (expired (snapshot cur t i)).polls = w.length := left
      rw [MirLoop.expected,h]
      rfl
    rw [ite_eq_right late] at ran ⊢
    obtain ⟨k,moved,next⟩ := Option.bind_eq_some_iff.mp ran
    have op := result c cur (view t) i a k space moved
    by_cases full : (!t.contains k && decide (c.cap ≤ t.size)) = true
    · rw [ite_eq_left full] at next
      cases next
      rw [ite_eq_left ((blocked_iff c k t).mpr full)] at op
      have h : c.subject.length - (atLimit (snapshot cur t i) k).polls = w.length := left
      simp only [op,Option.bind_eq_bind,Option.bind_some,MirLoop.expected,h]
      rfl
    rw [ite_eq_right full] at next
    rw [ite_eq_right (mt (blocked_iff c k t).mp full)] at op
    have tail := ih len next
    rw [intern_eq] at tail
    simp only [op,Option.bind_eq_bind,Option.bind_some]
    exact tail

theorem complete {c : Context} {r : Report} (fits : c.subject.length ≤ maxWord)
    (ran : SliceBackend.backend SliceReplay.original c.debug c.g c.slots c.cap c.deadline
      (ms c) c.subject = some r) :
    execute RegSyntax.code c = some (MirLoop.expected c r) := by
  rw [SliceBackend.backend] at ran
  obtain ⟨start,got,tail⟩ := Option.bind_eq_some_iff.mp ran
  have size : 0 + (sourceWord c.subject).length = c.subject.length := by
    rw [Nat.zero_add, MatchSubjectIdentity.source_length]
  have sim := simulate size fits tail
  have first : view (intern ∅ start) = {start} :=
    congrArg RustNfaMatch.Position.seen (SliceBackend.initial_eq start)
  rw [first] at sim
  simp only [execute,got,Option.bind_eq_bind,Option.bind_some,sim]

end RegexRel.RegExecution
