module

public import RegexRel.RegRefusal

@[expose] public section
namespace RegexRel.RegDispatch

open RegFile RegInstr RegPrefix RegLookup RegCommit RegRefusal
open RustNfaMatch (Key)
open MirLocals (Context maxWord ms)

def blocks (p : Code) : Nat → Point → Option Point
  | 0, z => some z
  | n+1, (pc,s) =>
    if pc = 9 ∨ pc = 47 then some (pc,s)
    else (tick p pc s).bind (blocks p n)

inductive Outcome where
  | next (cur : Key) (seen : Finset Key) (generated : Nat)
  | refusal (rejected : Key) (visited generated elapsed : Nat)

def readout (candidate : Key) (z : Point) : Option Outcome := do
  match z.1 with
  | 9 =>
    let .key k ← z.2 7 | none
    let .keys t ← z.2 8 | none
    let .word n ← z.2 13 | none
    return .next k t n
  | 47 =>
    let .report visited n elapsed ← z.2 0 | none
    return .refusal candidate visited n elapsed
  | _ => none

/-- Observe the candidate at the end of bb22 for the proof trace.
The subsequent eight-block budget covers either exit, including early reentry. -/
def body (p : Code) (s : Store) : Option Outcome := do
  let z ← blocks p 3 (20,s)
  let .key k ← z.2 37 | none
  let endPoint ← blocks p 8 z
  readout k endPoint

theorem hop {i j : Nat} {s t : Store}
    (h : tickAt i s = some (j,t)) (live : ¬ (i = 9 ∨ i = 47)) (n : Nat) :
    blocks RegSyntax.code (n+1) (i,s) = blocks RegSyntax.code n (j,t) := by
  rw [blocks,ite_eq_right live]
  unfold tickAt at h
  rw [h,Option.bind_some]

variable (c : Context) (cur : Key) (seen : Finset Key) (i : Nat) (a : Scalar) (k : Key)

theorem call_path (room : i < maxWord)
    (got : SliceReplay.original.move c.g c.slots cur a = some k) :
    blocks RegSyntax.code 3 (20,seed c cur seen i a) = some (23,input c cur seen i a k) := by
  have first := check_add (s := seed c cur seen i a) rfl room
  rw [hop first (by decide) 2, hop (reference c cur seen i a).1 (by decide) 1,
    hop ((step_iff c cur seen i a k).mpr got) (by decide) 0]
  rfl

theorem commit_path (n : Nat) :
    let s := before c cur seen i a k
    blocks RegSyntax.code (n+2) (33,s) = some (9,committed s k) := by
  intro s
  have h := both c cur seen i a k
  rw [hop (move_drop k h.1 h.2.1).1 (by decide) (n+1),
    hop (replace_key k s).1 (by decide) n]
  cases n <;> rfl

abbrev blocked := k ∉ seen ∧ c.cap ≤ seen.card

theorem branch_path :
    blocks RegSyntax.code 8 (23,input c cur seen i a k) =
      if blocked c seen k then some (47,stopped c cur seen i a k)
      else some (9,committed (before c cur seen i a k) k) := by
  have branch := choose c cur seen i a k
  rw [hop (RegLookup.contains c cur seen i a k).1 (by decide) 7]
  by_cases known : k ∈ seen
  · rw [ite_eq_left known] at branch
    rw [hop branch (by decide) 6,ite_eq_right (show ¬ blocked c seen k from fun h => h.1 known)]
    have eq : after c cur seen i a k = before c cur seen i a k := (ite_eq_left known).symm
    rw [eq]
    exact commit_path c cur seen i a k 4
  rw [ite_eq_right known] at branch
  rw [hop branch (by decide) 6, hop (RegLookup.length c cur seen i a k).1 (by decide) 5]
  have cmp := compare_cap c cur seen i a k
  by_cases full : c.cap ≤ seen.card
  · rw [ite_eq_left full] at cmp
    rw [ite_eq_left (show blocked c seen k from ⟨known,full⟩),hop cmp (by decide) 4,
        hop (length_read c cur seen i a k).1 (by decide) 3,
        hop (timing c cur seen i a k).1 (by decide) 2,
        hop (timing c cur seen i a k).2.1 (by decide) 1,
        hop (RegRefusal.finish c cur seen i a k).1 (by decide) 0]
    rfl
  rw [ite_eq_right full] at cmp
  rw [ite_eq_right (show ¬ blocked c seen k from fun h => full h.2),
      hop cmp (by decide) 4,hop (clone_key c cur seen i a k).1 (by decide) 3,
      hop (insert_key c cur seen i a k).1 (by decide) 2]
  have eq : inserted (checked c cur seen i a k) seen k = before c cur seen i a k :=
    (ite_eq_right known).symm
  rw [eq]
  exact commit_path c cur seen i a k 0

theorem result (room : i < maxWord)
    (got : SliceReplay.original.move c.g c.slots cur a = some k) :
    body RegSyntax.code (seed c cur seen i a) =
      some (if blocked c seen k then .refusal k seen.card (i+1) (ms c (i+1))
            else .next k (insert k seen) (i+1)) := by
  have first := call_path c cur seen i a k room got
  have candidate : input c cur seen i a k 37 = some (.key k) := rfl
  simp only [body,Option.bind_eq_bind,first,Option.bind_some,candidate,branch_path]
  by_cases h : blocked c seen k
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    have ⟨_,_,u,v,w,_⟩ := both c cur seen i a k
    simp only [Option.bind_some,readout,u,v,w,Option.bind_eq_bind,Option.pure_def]

end RegexRel.RegDispatch
