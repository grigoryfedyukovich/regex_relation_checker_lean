import RegexRel.OneReader.RelocateParserE3
import RegexRel.OneReader.RelocateFuel
import RegexRel.OneReader.RelocateSccRun

/-! Real cursor calls in both routes. These particular operations do not
read the configuration or require the borrowed cell to be separated.
The depth allowance includes peek below bump and current_offset. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedRegistry ClosedStack RustParserStream
open ParserGroup (Id fixed Owner SccCursorFacts execute)
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

structure GroupReady (m : Setup) : Prop where
  image : groupGate m.pin m.img = true
  library : groupLibraryGate m.pin m.img = true
  fuel : 1 ≤ m.fuel
  service : ∀ id, id ≠ .atom → GroupE3 m.services id

variable {m : Setup} {input : String} {b depth pos : Nat}

def Writes (call : Call) (n : String) (input : String) (pos stop : Nat) (v : Val) : Prop :=
  ∀ S c at_ d way, sub (S c) at_ = some (Owner input pos (.ref d way)) →
    ∃ Y, put (Owner input stop (.ref d way)) (S c) at_ = some Y ∧
      call n [.ref c at_] S = some (v,S.set c Y)

theorem Writes.read {call : Call} {n : String} {v : Val}
    (h : Writes call n input pos pos v)
    (S : Store) (c : Nat) (at_ : List Nat) (d : Nat) (way : List Nat)
    (held : sub (S c) at_ = some (Owner input pos (.ref d way))) :
    call n [.ref c at_] S = some (v,S) := by
  obtain ⟨Y,hY,done⟩ := h S c at_ d way held
  have eq := Option.some.inj (hY.symm.trans (put_same held))
  have same : S.set c Y = S := by
    subst Y
    funext i
    simp [Store.set]
    intro e
    rw [e]
  rw [same] at done
  exact done

theorem GroupReady.install (h : GroupReady m) (live : Bool)
    {parent : String} (caller : Ordinary parent) (d : Nat) (id : Id)
    {stop : Nat} {v : Val} (fuel : b ≤ m.fuel)
    (exec : ∀ k, 200 < k →
      Installed (parserWorld live m d id) k (fixed.main id) b input pos stop v) :
    Writes ((engine live m).eval (d+1) (.direct parent)).call (parserName id) input pos stop v := by
  obtain ⟨k,room,pick⟩ := eval_parser_on live h.image caller id
  intro S c at_ cfg way held
  obtain ⟨Y,update,done⟩ := exec k room (m.fuel-b) S c at_ cfg way held
  rw [Nat.add_sub_of_le fuel] at done
  exact ⟨Y,update,(pick d _ _).trans done⟩

theorem GroupReady.peek (h : GroupReady m) (live : Bool)
    {parent : String} (caller : Ordinary parent) (d : Nat)
    (fuel : b ≤ m.fuel) (inside : pos ≤ input.toList.length)
    (cursor : SccCursorFacts input token depth b) :
    PeekOn ((engine live m).eval (d+1+1) (.direct parent)).call input pos := by
  have services := group_services live d h.library h.fuel (h.service .peek (by decide))
  have got := h.install live caller (d+1) .peek fuel
    (fun _ room => peek_installed room services (cursor.1 pos inside).1)
  exact got.read

theorem GroupReady.offset (h : GroupReady m) (live : Bool)
    {parent : String} (caller : Ordinary parent) (d : Nat)
    (fuel : b ≤ m.fuel) (inside : pos ≤ input.toList.length)
    (cursor : SccCursorFacts input token depth b) :
    Writes ((engine live m).eval (d+1+1+1) (.direct parent)).call
      (parserName .offset) input pos pos (.nat (currentOffset input pos)) := by
  have services := group_services live (d+1) h.library h.fuel (h.service .offset (by decide))
  have peek := h.peek live (parser_ordinary .offset) d fuel inside cursor
  exact h.install live caller (d+1+1) .offset fuel fun _ room =>
    offset_installed room services peek (cursor.2 pos inside)

theorem GroupReady.bump (h : GroupReady m) (live : Bool)
    {parent : String} (caller : Ordinary parent) (d : Nat)
    (fuel : b ≤ m.fuel) (inside : pos ≤ input.toList.length)
    (cursor : SccCursorFacts input token depth b) :
    Writes ((engine live m).eval (d+1+1+1) (.direct parent)).call
      (parserName .bump) input pos (bump input pos).2 (Cursor.result (bump input pos).1) := by
  have services := group_services live (d+1) h.library h.fuel (h.service .bump (by decide))
  have peek := h.peek live (parser_ordinary .bump) d fuel inside cursor
  exact h.install live caller (d+1+1) .bump fuel fun _ room =>
    bump_installed room services peek ((cursor.1 pos inside).2)

#print axioms GroupReady.bump
end RegexRel.OneReader.Relocate
