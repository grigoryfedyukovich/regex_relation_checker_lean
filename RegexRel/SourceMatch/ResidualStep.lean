module

public import RegexRel.SourceMatch.ResidualMap

/-!
The four disjoint return branches of the captured transition. The caller
charges one generated symbol before dispatch. A refusal therefore retains
the increment and the resolved memo, even though neither public map grows.
-/
@[expose] public section
namespace RegexRel.SourceMatch.Residual

open MatchRelD1MirInit
open MatchRelD1MirIntern (Control pinnedControl Slot)
open RustResidualMatch (Model)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MirAntimirov (Config Fault)

abbrev State (K : Type) := TwoMaps K (Rows K) (Rows EdgeKey)
abbrev Move (K T : Type) := TwoMove K (Rows K) (Rows EdgeKey) T
abbrev Result (K T : Type) := TwoResult K (Rows K) (Rows EdgeKey) T

variable {K T : Type} {m : Model K}

def charge (s : State K) : State K := {s with generated := s.generated + 1}

def addEdge (outer : Key EdgeKey) (s : State K) (c : Scalar) (id : Nat) : State K :=
  {charge s with current := id, outer := outer.put s.outer (s.current,c) id}

def installFresh (inner : Key K) (outer : Key EdgeKey) (s : State K) (c : Scalar) (next : K) : State K :=
  let id := s.store.states.length
  let states := s.store.states ++ [next]
  let ids := inner.put s.store.ids next id
  addEdge outer {s with store := ⟨ids,states⟩} c id

inductive Action (inner : Key K) (outer : Key EdgeKey) (ops : PrivateMemo m T) (cap : Nat)
    (s : State K) (memo : T) (c : Scalar) : Move K T → Prop where
  | hit {id : Nat}
      (cached : outer.get s.outer (s.current,c) = some id) :
      Action inner outer ops cap s memo c ⟨true,{charge s with current := id},memo⟩
  | share {key next : K} {updated : T} {id : Nat}
      (miss : outer.get s.outer (s.current,c) = none)
      (found : s.store.states[s.current]? = some key)
      (resolved : ops.resolve memo key c = (next,updated))
      (shared : inner.get s.store.ids next = some id) :
      Action inner outer ops cap s memo c ⟨true,addEdge outer s c id,updated⟩
  | refuse {key next : K} {updated : T}
      (miss : outer.get s.outer (s.current,c) = none)
      (found : s.store.states[s.current]? = some key)
      (resolved : ops.resolve memo key c = (next,updated))
      (fresh : inner.get s.store.ids next = none)
      (full : cap ≤ s.store.states.length) :
      Action inner outer ops cap s memo c ⟨false,charge s,updated⟩
  | fresh {key next : K} {updated : T}
      (miss : outer.get s.outer (s.current,c) = none)
      (found : s.store.states[s.current]? = some key)
      (resolved : ops.resolve memo key c = (next,updated))
      (absent : inner.get s.store.ids next = none)
      (room : s.store.states.length < cap) :
      Action inner outer ops cap s memo c ⟨true,installFresh inner outer s c next,updated⟩

theorem action_iff (worker : Worker) (inner : Key K) (outer : Key EdgeKey)
    (ops : PrivateMemo m T) (cap : Nat) (s : State K) (memo : T) (c : Scalar) (move : Move K T) :
    advanceTwoMaps worker inner.operations outer.operations ops cap (charge s) c memo = .ok move ↔
      Action inner outer ops cap s memo c move := by
  constructor
  · intro h
    simp only [advanceTwoMaps,Worker.intern_control_exact,Control.run,pinnedControl,Slot.pick,
      Key.operations,charge,↓reduceIte,id_eq,Array.toList_push
      ] at h
    cases e : outer.get s.outer (s.current,c) with
    | some id =>
      rw [e] at h
      cases h
      exact .hit e
    | none =>
      rw [e] at h
      cases a : s.store.states[s.current]? with
      | none => rw [a] at h; cases h
      | some key =>
        simp only [a] at h
        generalize r : ops.resolve memo key c = pair at h
        obtain ⟨next,updated⟩ := pair
        cases b : inner.get s.store.ids next with
        | some id =>
          simp only [r,b] at h
          cases h
          exact .share e a r b
        | none =>
          by_cases full : cap ≤ s.store.states.length
          · simp only [r,b,decide_eq_true_eq,full,ite_true] at h
            cases h
            exact .refuse e a r b full
          · simp only [r,b,decide_eq_true_eq,full,ite_false] at h
            cases h
            exact .fresh e a r b (Nat.lt_of_not_ge full)
  · intro act
    cases act with
    | hit e => exact outer_hit_skips_memo_and_intern _ _ _ _ _ _ _ _ _ e
    | share e a r b =>
      simp [advanceTwoMaps,charge,Key.operations,e,a,r,Worker.intern_control_exact,
        Control.run,pinnedControl,b,addEdge]
    | refuse e a r b full =>
      simp [advanceTwoMaps,charge,Key.operations,e,a,r,Worker.intern_control_exact,
        Control.run,pinnedControl,b,full]
    | fresh e a r b room =>
      simp [advanceTwoMaps,charge,Key.operations,e,a,r,Worker.intern_control_exact,
        Control.run,pinnedControl,b,Nat.not_le.mpr room,Slot.pick,installFresh,addEdge]

end RegexRel.SourceMatch.Residual
