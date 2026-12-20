module

public import RegexRel.SourceMatch.EdgesPath

/-!
# Acceptance and the enabled debug assertion

The closure distinguishes the two index assertions. The width-two windows
iterator discharges both, even for the last pair of the slice. The outer
method distinguishes an unsorted-subset panic from failure of a search
read, and counts the actual closure calls made before short-circuiting.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Edges

open RustNfaArena (Nfa)
open RustNfaSubset (Canonical)
open MatchRelA4AcceptArrays (search search_eq word_window)
open MatchRelA4NfaBoundary (adjacentAll Order)

inductive AcceptFault where
  | firstIndex | secondIndex | unsorted | searchRead
  deriving DecidableEq, Repr

/-- is_accepting::{closure#0}, bb0-bb2. The assertions use the metadata
of the same borrowed window for both checked accesses. -/
def window (xs : Array Nat) : Except AcceptFault Bool :=
  if a : 0 < xs.size then
    let first := xs[0]
    if b : 1 < xs.size then .ok (decide (first < xs[1]))
    else .error .secondIndex
  else .error .firstIndex

theorem window_bounds (xs : Array Nat) :
    (window xs = .error .firstIndex ↔ xs.size = 0) ∧
    (window xs = .error .secondIndex ↔ xs.size = 1) := by
  unfold window
  split
  · split <;> simp [-Array.size_eq_zero_iff] <;> omega
  · simp_all

theorem window_two (a b : Nat) :
    window #[a,b] = .ok (decide (a < b)) ∧ Path 5 0 [1,2] :=
  ⟨rfl,by exact ⟨by decide,by decide,rfl⟩⟩

/-- The suffix advances by one. Adjacent windows overlap in their second
and first ID. No later window is borrowed after a failed test. -/
def windows : List Nat → Except AcceptFault (Nat × Bool)
  | a :: b :: rest => do
    let pass ← window #[a,b]
    if pass then
      let (reads, ok) ← windows (b :: rest)
      return (reads+1, ok)
    else return (1, false)
  | _ => .ok (0, true)

theorem windows_exact (ids : List Nat) :
    ∃ n ok, windows ids = .ok (n,ok) ∧ n ≤ ids.length - 1 ∧
      (ok = true → n = ids.length - 1) ∧
      adjacentAll Order.lt.windowTest ids = some ok := by
  induction ids with
  | nil => exact ⟨0,true,rfl,by decide,fun _ => rfl,rfl⟩
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨0,true,rfl,by simp,fun _ => rfl,rfl⟩
    | cons b tail =>
      obtain ⟨n,ok,ran,le,exactCount,linked⟩ := ih
      by_cases pass : a < b
      · refine ⟨n+1,ok,?_,?_,?_,?_⟩
        · rw [windows, (window_two a b).1]
          simp [pass,ran,bind,Except.bind]; rfl
        · simpa using le
        · intro yes
          simp [exactCount yes]
        · simp [adjacentAll, Order.windowTest, pass, linked]
      · exact ⟨1,false, by rw [windows, (window_two a b).1]; simp [pass,bind,Except.bind]; rfl,
          by simp, by simp, by simp [adjacentAll, Order.windowTest, pass]⟩


/-- bb2 branches to panic_fmt on the negative result. Thus panic is
distinguished from a perfectly normal unsuccessful search. -/
def acceptCall (g : Nfa) (ids : List Nat) : Except AcceptFault (Nat × Bool) := do
  let (tested, ordered) ← windows ids
  if ordered then
    match search ids.toArray g.accept with
    | none => .error .searchRead
    | some (.ok _) => .ok (tested,true)
    | some (.error _) => .ok (tested,false)
  else .error .unsorted

def accept (g : Nfa) (ids : List Nat) : Option Bool :=
  (acceptCall g ids).toOption.map Prod.snd

theorem windows_accepted (ids : List Nat) :
    windows ids = .ok (ids.length-1,true) ↔ ids.Pairwise (· < ·) := by
  obtain ⟨n,ok,ran,_,exactCount,linked⟩ := windows_exact ids
  rw [← MatchRelA4AcceptArrays.adjacent_true_iff, linked, ran]
  cases ok <;> simp_all

theorem unsorted_panic (g : Nfa) (ids : List Nat) (bad : ¬ ids.Pairwise (· < ·)) :
    acceptCall g ids = .error .unsorted ∧ Path 4 0 [1,2,3,4] := by
  obtain ⟨n,ok,ran,_,_,linked⟩ := windows_exact ids
  have rejected : ok = false := by
    cases ok
    · rfl
    · exact (bad ((MatchRelA4AcceptArrays.adjacent_true_iff ids).mp linked)).elim
  subst ok
  rw [acceptCall, ran]
  exact ⟨rfl,by exact ⟨by decide,by decide,by decide,by decide,rfl⟩⟩

theorem sorted_search (g : Nfa) (ids : List Nat) (ordered : ids.Pairwise (· < ·)) :
    accept g ids = RustNfaSubset.accepting g ids := by
  rw [accept, acceptCall, (windows_accepted ids).mpr ordered, search_eq, List.toList_toArray,
    RustNfaSubset.accepting]
  cases RustNfaSubset.checkedSearch ids g.accept with
  | none => rfl
  | some answer => cases answer <;> rfl

theorem accept_eq (g : Nfa) (ids : List Nat) (canonical : Canonical g.states.length ids) :
    accept g ids = RustNfaSubset.accepting g ids :=
  sorted_search g ids canonical.1

theorem accept_exact (g : Nfa) (ids : List Nat) (canonical : Canonical g.states.length ids) :
    acceptCall g ids = .ok (ids.length-1,decide (g.accept ∈ ids)) ∧
      Path 4 0 [1,2,5,6,7] := by
  have bit := (accept_eq g ids canonical).trans (RustNfaSubset.isAccepting_correct g ids canonical)
  refine ⟨?_,⟨by decide,by decide,by decide,by decide,by decide,rfl⟩⟩
  unfold accept at bit
  rw [acceptCall, (windows_accepted ids).mpr canonical.1] at bit ⊢
  cases h : search ids.toArray g.accept with
  | none => simp [h, bind, Except.bind, Except.toOption] at bit
  | some answer =>
    cases answer <;> simp [h, bind, Except.bind, Except.toOption] at bit ⊢ <;> exact bit


theorem window_words (g : Nfa) (ids : List Nat) (canonical : Canonical g.states.length ids)
    (machine : g.states.length < 2^64) (k a b : Nat) (first : ids[k]? = some a)
    (second : ids[k+1]? = some b) :
    k+1 < 2^64 ∧ window #[a,b] = .ok (decide (a.toUInt64 < b.toUInt64)) := by
  have lo := (canonical.2 a (List.mem_of_getElem? first)).trans machine
  have hi := (canonical.2 b (List.mem_of_getElem? second)).trans machine
  have len := MatchRelA4ArrayReach.vector_fits (canonical.1.imp Nat.ne_of_lt) canonical.2
  refine ⟨((List.getElem?_eq_some_iff.mp second).1.trans_le len).trans machine, ?_⟩
  rw [(window_two a b).1]
  congr 1
  apply decide_eq_decide.mpr
  rw [UInt64.lt_iff_toNat_lt, show a.toUInt64.toNat = a from Nat.mod_eq_of_lt lo,
    show b.toUInt64.toNat = b from Nat.mod_eq_of_lt hi]

/-- The actual binary-search result has a representable position in either
case. The last insertion boundary may be one past the slice. -/
theorem search_word (g : Nfa) (ids : List Nat) (canonical : Canonical g.states.length ids)
    (machine : g.states.length < 2^64) :
    ∃ result, search ids.toArray g.accept = some result ∧
      match result with
      | .ok i => ids[i]? = some g.accept ∧ i.toUInt64.toNat = i
      | .error i => i ≤ ids.length ∧ i.toUInt64.toNat = i := by
  have len := MatchRelA4ArrayReach.vector_fits (canonical.1.imp Nat.ne_of_lt) canonical.2
  obtain ⟨result,found,range⟩ := MatchRelA4AcceptArrays.search_sorted ids.toArray g.accept
    (by rw [List.toList_toArray]; exact canonical.1.imp Nat.le_of_lt)
  refine ⟨result,found,?_⟩
  cases result with
  | ok i =>
    have hit : ids[i]? = some g.accept := by simpa only [List.getElem?_toArray] using range
    have pos := (List.getElem?_eq_some_iff.mp hit).1
    exact ⟨hit,Nat.mod_eq_of_lt (by omega)⟩
  | error i =>
    have position : i ≤ ids.length := by simpa only [List.size_toArray] using range.1
    exact ⟨position,Nat.mod_eq_of_lt (by omega)⟩

end RegexRel.SourceMatch.Edges
