module

public import RegexRel.SourceMatch.Trust.NativeParserLoan14

/-! Iterate the receiver operation to its first empty return. Only the memory
returned by a successful bump is available to the next iteration. Fuel counts
bump calls, including the terminal peek. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCursorRun14
open NativeLoan14
open MirCursor14 (Cursor)
open RustParserStream (Entry)

def drain (address : Nat) (parent : Pointer) : Nat → Memory (Cursor cfg) →
    Option (List Entry × Memory (Cursor cfg))
  | 0, _ => none
  | n+1, m => do
    let r ← NativeParserLoan14.bump m address parent
    match r.item with
    | none => return ([],r.memory)
    | some x =>
      let (xs,out) ← drain address parent n r.memory
      return (x::xs,out)

def finish (a : Allocation (Cursor cfg)) (s : Cursor cfg) : Allocation (Cursor cfg) :=
  {a with nextLoan := a.nextLoan + (s.entries.length - s.pos) + 1,
          payload := some {s with pos := max s.pos s.entries.length}}

theorem updated_receiver {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {a : Allocation (Cursor cfg)} (live : locateLoan m address parent = some a)
    (n : Nat) (s : Cursor cfg) :
    let b := {a with nextLoan := n, payload := some s}
    locateLoan (store m address (some b)) address parent = some b := by
  obtain ⟨_,eq,top⟩ := locateLoan_sound live
  unfold place at eq
  simp [locateLoan,locate,place,eq,top]

theorem drain_exact {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {a : Allocation (Cursor cfg)} {s : Cursor cfg} (fuel : Nat)
    (live : locateLoan m address parent = some a) (init : a.payload = some s)
    (exclusive : parent.loan.kind = .exclusive) (size : s.entries.length < 2^64) :
    drain address parent fuel m =
      if s.entries.length - s.pos < fuel then
        some (s.entries.drop s.pos,store m address (some (finish a s)))
      else none := by
  induction fuel generalizing m a s with
  | zero => simp [drain]
  | succ n ih =>
    rw [drain,NativeParserLoan14.bump_exact live init exclusive]
    by_cases lt : s.pos < s.entries.length
    · have inc : s.pos+1 < 2^64 := by omega
      let t := {s with pos := s.pos+1}
      let b := {a with nextLoan := a.nextLoan+1, payload := some t}
      have recStep := ih (updated_receiver live (a.nextLoan+1) t) (s := t) rfl size
      have fin : finish b t = finish a s := by
        have counter : a.nextLoan+1+(s.entries.length-(s.pos+1))+1 = a.nextLoan+(s.entries.length-s.pos)+1 := by omega
        simp only [finish,b,t,counter,max_eq_right lt.le,max_eq_right (show s.pos+1 ≤ s.entries.length by omega)]
      have cond : s.entries.length - s.pos < n+1 ↔ t.entries.length - t.pos < n := by
        dsimp [t]; omega
      rw [List.getElem?_eq_getElem lt,List.drop_eq_getElem_cons lt]
      simp only [inc, ↓reduceIte, cond]

      change (do
        let (xs,out) ← drain address parent n (store m address (some b))
        pure (s.entries[s.pos]::xs,out)) = _
      rw [recStep]
      split <;> simp [store_overwrite,t]
      exact congrArg (fun z => store m address (some z)) fin
    · have le := Nat.le_of_not_gt lt
      rw [List.getElem?_eq_none_iff.mpr le,List.drop_eq_nil_of_le le]
      simp [finish,Nat.sub_eq_zero_of_le le,max_eq_left le,← init]

theorem captured_drain (image : MirCursorAdmission14.Image rows)
    {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {a : Allocation (Cursor cfg)} {s : Cursor cfg}
    (live : locateLoan m address parent = some a) (init : a.payload = some s)
    (exclusive : parent.loan.kind = .exclusive) (size : s.entries.length < 2^64) :
    let k := s.entries.length - s.pos
    let out := store m address (some (finish a s))
    MirCursorAdmission14.BoundTemplate rows MirCursorAdmission14.bump ∧
    MirCursorAdmission14.BoundTemplate rows MirCursorAdmission14.peek ∧
    drain address parent k m = none ∧
    drain address parent (k+1) m = some (s.entries.drop s.pos,out) ∧
    locateLoan out address parent = some (finish a s) ∧
    PreservesElsewhere m out address := by
  obtain ⟨h1,h2,_⟩ := NativeParserLoan14.bound_bump_refines image live init exclusive
  refine ⟨h1,h2,?_,?_,updated_receiver live _ _,?_⟩
  · simp [drain_exact _ live init exclusive size]
  · simp [drain_exact _ live init exclusive size]
  · intro j ne
    exact store_elsewhere _ _ _ _ ne

end RegexRel.SourceMatch.Trust.NativeCursorRun14
