module

public import RegexRel.SliceBundle
public import RegexRel.MatchPolledLoop

@[expose] public section
namespace RegexRel.SliceBackend

open RustNfaArena RustNfaMatch
open RustSearchExpand (ObservationSupply)
open RustPublicParsedMatch (sourceWord)
open SliceReplay (Code original)

abbrev Table := Std.HashSet Key

def view (t : Table) : Finset Key := t.toList.toFinset

theorem mem_view (t : Table) (key : Key) : key ∈ view t ↔ key ∈ t := by
  rw [view, List.mem_toFinset, Std.HashSet.mem_toList]

theorem card_view (t : Table) : (view t).card = t.size := by
  have nd : t.toList.Nodup := by
    apply Std.HashSet.distinct_toList.imp
    intro a b h eq
    subst b
    simp at h
  rw [view, List.toFinset_card_of_nodup nd, Std.HashSet.length_toList]

def intern (t : Table) (key : Key) :=
  if t.contains key then t else t.insert key

theorem intern_eq (t : Table) (key : Key) :
    view (intern t key) = insert key (view t) := by
  unfold intern
  split
  · rename_i known
    exact (Finset.insert_eq_of_mem ((mem_view _ _).mpr (Std.HashSet.contains_iff_mem.mp known))).symm
  · ext i
    simp only [mem_view, Std.HashSet.mem_insert, beq_iff_eq, Finset.mem_insert]
    rw [eq_comm (a := key) (b := i)]

def snapshot (cur : Key) (t : Table) (k : Nat) : Position := ⟨cur,view t,k⟩

theorem initial_eq (cur : Key) : snapshot cur (intern ∅ cur) 0 = initial cur := by
  have empty : view ∅ = ∅ := by ext x; simp [mem_view]
  simp [snapshot, initial, intern_eq, empty]

def execute (p : Code) (debug : Bool) (g : Nfa) (slots cap d : Nat) (clock : ObservationSupply) :
    List Scalar → Key → Table → Nat → Option Report
  | [], cur, t, k => (p.finalTest debug g cur).map (finish (snapshot cur t k))
  | c :: cs, cur, t, k =>
    if d ≤ clock k then some (expired (snapshot cur t k))
    else do
      let next ← p.move g slots cur c
      if !t.contains next && decide (cap ≤ t.size) then
        some (atLimit (snapshot cur t k) next)
      else execute p debug g slots cap d clock cs next (intern t next) (k+1)

def backend (p : Code) (debug : Bool) (g : Nfa) (slots cap d : Nat)
    (clock : ObservationSupply) (s : String) : Option Report := do
  let start ← p.initial g slots
  execute p debug g slots cap d clock (sourceWord s) start (intern ∅ start) 0

theorem loop_eq {resources g slots} (wf : NfaWF resources g) (room : g.states.length ≤ slots)
    (debug : Bool) (cap d : Nat) (clock : ObservationSupply) (w : List Scalar)
    (cur : Key) (t : Table) (k : Nat) (sorted : RustNfaSubset.Canonical g.states.length cur) :
    execute original debug g slots cap d clock w cur t k =
      loop g slots cap d clock w (snapshot cur t k) := by
  induction w generalizing cur t k with
  | nil => rw [execute, loop, SliceReplay.final_eq debug sorted]; rfl
  | cons c cs ih =>
    obtain ⟨next,moved,ok,_⟩ := RustNfaStep.step_semantic wf slots room cur c sorted
    have adv : snapshot next (intern t next) (k+1) = advance (snapshot cur t k) next := by
      simp [snapshot, advance, intern_eq]
    rw [execute, loop, SliceReplay.move_eq, MatchClosureStep.move_eq]
    change _ = if d ≤ clock k then _ else
      (RustNfaStep.step g slots cur c).bind (fun next =>
        if next ∉ view t ∧ cap ≤ (view t).card then some (atLimit (snapshot cur t k) next)
        else loop g slots cap d clock cs (advance (snapshot cur t k) next))
    simp only [moved, Option.bind_eq_bind, Option.bind_some, Bool.and_eq_true,
      Bool.not_eq_true', Std.HashSet.contains_eq_false_iff_not_mem, decide_eq_true_eq,
      mem_view, card_view, ih next (intern t next) (k+1) ok, adv]

theorem refines {resources g slots} (wf : NfaWF resources g) (room : g.states.length ≤ slots)
    (debug : Bool) (cap d : Nat) (clock : ObservationSupply) (s : String) :
    backend original debug g slots cap d clock s = MatchPolledLoop.backend g slots cap d clock s := by
  obtain ⟨start,first,sorted,_⟩ := RustNfaStep.start_semantic wf slots room
  rw [backend, SliceReplay.initial_eq, MatchClosureStep.close_eq, MatchPolledLoop.backend_eq, run]
  unfold RustNfaStep.startSubset at first ⊢
  simp only [first, Option.bind_eq_bind, Option.bind_some]
  rw [loop_eq wf room debug cap d clock _ _ _ _ sorted, initial_eq]

end RegexRel.SliceBackend
