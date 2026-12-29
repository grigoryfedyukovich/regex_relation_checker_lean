module

public import RegexRel.SourceMatch.Trust.NativePlacementPrefix14

/-! Saturation for placement programs without assuming that allocation
    can succeed. Reaching an unavailable request requires enough money
    to attempt it. The attempt leaves that money in the balance. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativePlacementTerminal14

open NativePlacementPayMeter14 (Request Exec Stop Receipt)
open NativePlacementPrefix14 (Program cost cost_append Denial)
variable {C α β : Type}

inductive Final (C α : Type) where
  | returned (x : α)
  | unavailable (checkpoint : C) (req : Request)
  | invalid (checkpoint : C)

def outcome : Final C α → Except (Stop C) α
  | .returned x => .ok x
  | .unavailable c r => .error (.unavailable c r)
  | .invalid c => .error (.invalid c)

def probe : Final C α → List Request
  | .unavailable _ r => [r]
  | _ => []

def Reaches (p : Exec C α) (xs : List Request) (z : Final C α) : Prop :=
  ∀ b, if cost (xs ++ probe z) ≤ b then p b = ⟨xs,b - cost xs,outcome z⟩
       else Denial p (xs ++ probe z) b

def Settles (p : Exec C α) : Prop := ∃ xs z, Reaches p xs z

theorem prepend_denial {p : Exec C α} {next : α → Exec C β} {xs b}
    (stop : Denial p xs b) :
    Denial (NativePlacementPayMeter14.bind p next) xs b := by
  obtain ⟨pre,r,post,site,shape,lo,hi,stopped⟩ := stop
  exact ⟨pre,r,post,site,shape,lo,hi,fun f low high =>
    NativePlacementPayMeter14.bind_stopped (stopped f low high)⟩

theorem abort {p : Exec C α} (next : α → Exec C β)
    {xs : List Request} {z : Final C α} {z' : Final C β} {e : Stop C}
    (prior : Reaches p xs z) (err : outcome z = .error e)
    (err' : outcome z' = .error e) (same : probe z' = probe z) :
    Reaches (NativePlacementPayMeter14.bind p next) xs z' := by
  intro b
  rw [same,err']
  have seen := prior b
  rw [err] at seen
  split
  next high =>
    rw [ite_eq_left high] at seen
    exact NativePlacementPayMeter14.bind_stopped seen
  next low =>
    rw [ite_eq_right low] at seen
    exact prepend_denial seen

theorem continueWith {p : Exec C α} {next : α → Exec C β} {x xs ys z}
    (prior : Reaches p xs (.returned x)) (rest : Reaches (next x) ys z) :
    Reaches (NativePlacementPayMeter14.bind p next) (xs ++ ys) z := by
  have front (b) := prior b
  simp only [probe,List.append_nil,outcome] at front
  intro b
  rw [List.append_assoc,cost_append]
  by_cases paid : cost xs ≤ b
  · have left := front b
    rw [ite_eq_left paid] at left
    have right := rest (b-cost xs)
    split
    next enough =>
      rw [ite_eq_left (show cost (ys ++ probe z) ≤ b - cost xs by omega)] at right
      rw [NativePlacementPayMeter14.bind_accepted left,right]
      simp only [Receipt.prepend,cost_append,Nat.sub_sub]
    next short =>
      rw [ite_eq_right (show ¬cost (ys ++ probe z) ≤ b - cost xs by omega)] at right
      obtain ⟨pre,r,post,site,shape,lo,hi,stop⟩ := right
      refine ⟨xs ++ pre,r,post,site,by rw [shape,List.append_assoc],?_,?_,?_⟩
      · rw [cost_append]; omega
      · rw [cost_append]; omega
      · intro f low high
        rw [cost_append] at low high ⊢
        have start := front f
        rw [ite_eq_left (show cost xs ≤ f by omega)] at start
        rw [NativePlacementPayMeter14.bind_accepted start,stop _ (by omega) (by omega)]
        simp only [Receipt.prepend,Nat.sub_sub]
  · have early := front b
    rw [ite_eq_right paid] at early
    rw [ite_eq_right (show ¬cost xs + cost (ys ++ probe z) ≤ b by omega)]
    obtain ⟨pre,r,post,site,shape,lo,hi,stop⟩ := early
    exact ⟨pre,r,post ++ (ys ++ probe z),site,by simp [shape],lo,hi,
      fun f low high => NativePlacementPayMeter14.bind_stopped (stop f low high)⟩

theorem bind {p : Exec C α} {next : α → Exec C β}
    (first : Settles p) (rest : ∀ x, Settles (next x)) :
    Settles (NativePlacementPayMeter14.bind p next) := by
  obtain ⟨xs,z,prior⟩ := first
  cases z with
  | returned x =>
    obtain ⟨ys,t,suffix⟩ := rest x
    exact ⟨xs ++ ys,t,continueWith prior suffix⟩
  | unavailable c r =>
    exact ⟨xs,.unavailable c r,abort next (e := .unavailable c r) prior rfl rfl rfl⟩
  | invalid c =>
    exact ⟨xs,.invalid c,abort next (e := .invalid c) prior rfl rfl rfl⟩

theorem settled {p : Exec C α} (built : Program C p) : Settles p := by
  induction built with
  | pure x =>
    exact ⟨[],.returned x,fun b => by simp [probe,cost,outcome,NativePlacementPayMeter14.pure]⟩
  | reject site =>
    exact ⟨[],.invalid site,fun b => by simp [probe,cost,outcome,NativePlacementPayMeter14.reject]⟩
  | lift site action =>
    cases act : action () with
    | none =>
      exact ⟨[],.invalid site,fun b => by simp [probe,cost,outcome,NativePlacementPayMeter14.lift,act]⟩
    | some x =>
      exact ⟨[],.returned x,fun b => by simp [probe,cost,outcome,NativePlacementPayMeter14.lift,act]⟩
  | gate site r alloc =>
    have refusal (b : Nat) (low : ¬ r.bytes ≤ b) :
        Denial (NativePlacementPayMeter14.gate site r alloc) [r] b := by
      refine ⟨[],r,[],site,rfl,Nat.zero_le _,by simpa [cost] using Nat.lt_of_not_ge low,?_⟩
      intro f _ under
      simp only [cost,List.map_nil,List.sum_nil,Nat.zero_add,Nat.sub_zero] at under ⊢
      exact NativePlacementPayMeter14.gate_denied alloc under
    cases a : alloc () with
    | none =>
      refine ⟨[],.unavailable site r,?_⟩
      intro b
      simp only [probe,List.nil_append,show cost [r] = r.bytes by simp [cost]]
      split
      next high =>
        rw [NativePlacementPayMeter14.gate_unavailable high a]
        simp [cost,outcome]
      next low => exact refusal b low
    | some x =>
      refine ⟨[r],.returned x,?_⟩
      intro b
      simp only [probe,List.append_nil,show cost [r] = r.bytes by simp [cost]]
      split
      next high => exact NativePlacementPayMeter14.gate_accepted high a
      next low => exact refusal b low
  | bind _ _ ih rest => exact bind ih rest

def Denied (r : Receipt C α) : Prop :=
  ∃ site req, r.outcome = .error (.denied site req)

theorem boundary {p : Exec C α} {xs z} (reaches : Reaches p xs z) (b : Nat) :
    Denied (p b) ↔ b < cost (xs ++ probe z) := by
  have seen := reaches b
  by_cases paid : cost (xs ++ probe z) ≤ b
  · rw [ite_eq_left paid] at seen
    rw [seen]
    cases z <;> simp [Denied,outcome,Nat.not_lt.mpr paid] at *
  · rw [ite_eq_right paid] at seen
    obtain ⟨_,req,_,site,_,lo,hi,stop⟩ := seen
    rw [stop b lo hi]
    exact ⟨fun _ => Nat.lt_of_not_ge paid,fun _ => ⟨site,req,rfl⟩⟩

/-- Derive a finite boundary for each program, including those for
    which no budget can make the storage action succeed. -/
theorem threshold {p : Exec C α} (built : Program C p) :
    ∃ n, (∀ b, Denied (p b) ↔ b < n) ∧
      ∀ extra, p (n+extra) =
        ⟨(p n).accepted, (p n).remaining+extra, (p n).outcome⟩ := by
  obtain ⟨xs,z,reaches⟩ := settled built
  refine ⟨cost (xs ++ probe z),boundary reaches,?_⟩
  intro extra
  have later := reaches (cost (xs ++ probe z)+extra)
  have here := reaches (cost (xs ++ probe z))
  rw [ite_eq_left (Nat.le_add_right _ _)] at later
  rw [ite_eq_left (Nat.le_refl _)] at here
  rw [later,here,cost_append]
  dsimp only
  congr 1
  omega

/-- A funded refusal identifies the entire budget profile. In particular
    the rejected payload is never debited and the continuation never runs. -/
theorem unavailable {p : Exec C α} {initial xs left site req}
    (built : Program C p)
    (observed : p initial = ⟨xs,left,.error (.unavailable site req)⟩) :
    cost xs + left = initial ∧ req.bytes ≤ left ∧
    ∀ b, if cost xs + req.bytes ≤ b then
        p b = ⟨xs,b - cost xs,.error (.unavailable site req)⟩
      else Denial p (xs ++ [req]) b := by
  obtain ⟨accepted,z,run⟩ := settled built
  have reached := run initial
  split at reached
  next paid =>
    rw [reached] at observed
    cases z with
    | returned x => cases observed
    | invalid c => cases observed
    | unavailable c r =>
      simp only [outcome,NativePlacementPayMeter14.Receipt.mk.injEq,Except.error.injEq,
        Stop.unavailable.injEq] at observed
      obtain ⟨rfl,rfl,rfl,rfl⟩ := observed
      rw [cost_append,probe,show cost [r] = r.bytes by simp [cost]] at paid
      refine ⟨by omega,by omega,?_⟩
      intro b
      have answer := run b
      rw [probe,cost_append,show cost [r] = r.bytes by simp [cost],outcome] at answer
      exact answer
  next low =>
    obtain ⟨_,_,_,_,_,lo,hi,stop⟩ := reached
    rw [stop _ lo hi] at observed
    cases observed

theorem no_repair {p : Exec C α} {initial xs left site req}
    (built : Program C p)
    (observed : p initial = ⟨xs,left,.error (.unavailable site req)⟩) (b : Nat) (x : α) :
    (p b).outcome ≠ .ok x := by
  intro ok
  have seen := (unavailable built observed).2.2 b
  split at seen
  · rw [seen] at ok
    cases ok
  · obtain ⟨_,_,_,_,_,lo,hi,stop⟩ := seen
    rw [stop _ lo hi] at ok
    cases ok

end RegexRel.SourceMatch.Trust.NativePlacementTerminal14
