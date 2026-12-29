module

public import RegexRel.SourceMatch.Trust.NativePlacementPayMeter14

/-! A successful allocation trace determines the effect of changing the
    initial budget. This is restricted to programs built out of the meter
    primitives. An arbitrary function of the available balance need not
    follow the same control path. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativePlacementPrefix14

open List
open NativePlacementPayMeter14 (Exec Receipt Request gate lift reject)

variable {C α β : Type}

inductive Program (C : Type) : {α : Type} → Exec C α → Prop
  | pure {α : Type} (x : α) : Program C (NativePlacementPayMeter14.pure x)
  | reject {α : Type} (atSite : C) : Program C (NativePlacementPayMeter14.reject (α := α) atSite)
  | lift {α : Type} (atSite : C) (action : Unit → Option α) : Program C (NativePlacementPayMeter14.lift atSite action)
  | gate {α : Type} (atSite : C) (r : Request) (alloc : Unit → Option α) :
      Program C (NativePlacementPayMeter14.gate atSite r alloc)
  | bind {α β : Type} {p : Exec C α} {next : α → Exec C β}
      (first : Program C p) (rest : ∀ x, Program C (next x)) :
      Program C (NativePlacementPayMeter14.bind p next)

def cost (xs : List Request) : Nat := (xs.map Request.bytes).sum

theorem cost_append (xs ys : List Request) : cost (xs ++ ys) = cost xs + cost ys := by
  simp [cost]

/-- The same checkpoint is obtained throughout the half-open interval
    where this particular request is the first one that cannot be paid. -/
def Denial (p : Exec C α) (xs : List Request) (funds : Nat) : Prop :=
  ∃ pre req post site, xs = pre ++ req :: post ∧
    cost pre ≤ funds ∧ funds < cost pre + req.bytes ∧
    ∀ b, cost pre ≤ b → b < cost pre + req.bytes →
      p b = ⟨pre, b - cost pre, .error (.denied site req)⟩

def Stable (p : Exec C α) : Prop :=
  ∀ {original xs left value}, p original = ⟨xs, left, .ok value⟩ →
    ∀ b, if cost xs ≤ b then p b = ⟨xs, b - cost xs, .ok value⟩
         else Denial p xs b

theorem composed {p : Exec C α} {next : α → Exec C β}
    (first : Stable p) (rest : ∀ x, Stable (next x)) :
    Stable (NativePlacementPayMeter14.bind p next) := by
  intro original xs left value success b
  cases a : p original with
  | mk before mid status =>
    cases status with
    | error reason =>
      rw [NativePlacementPayMeter14.bind_stopped a] at success
      cases success
    | ok x =>
      rw [NativePlacementPayMeter14.bind_accepted a] at success
      cases h : next x mid with
      | mk after₁ remain result =>
        rw [h] at success
        cases success
        dsimp only
        have front (f : Nat) (ok : cost before ≤ f) :
            p f = ⟨before, f - cost before, .ok x⟩ := by
          simpa only [ite_eq_left ok] using first a f
        rw [cost_append]
        split
        next enough =>
          rw [NativePlacementPayMeter14.bind_accepted (front b (by omega))]
          have paid : cost after₁ ≤ b - cost before := by omega
          have suffix := rest x h (b - cost before)
          rw [ite_eq_left paid] at suffix
          rw [suffix]
          simp only [Receipt.prepend, Nat.sub_sub]
        next short =>
          by_cases paid : cost before ≤ b
          · have denial := rest x h (b - cost before)
            rw [ite_eq_right (show ¬cost after₁ ≤ b - cost before by omega)] at denial
            obtain ⟨pre,req,post,site,shape,lo,hi,stop⟩ := denial
            refine ⟨before ++ pre,req,post,site,by rw [shape,List.append_assoc],?_,?_,?_⟩
            · rw [cost_append]; omega
            · rw [cost_append]; omega
            · intro f lower upper
              rw [cost_append] at lower upper ⊢
              rw [NativePlacementPayMeter14.bind_accepted (front f (by omega)),
                stop _ (by omega) (by omega)]
              simp only [Receipt.prepend, Nat.sub_sub]
          · have denial := first a b
            rw [ite_eq_right paid] at denial
            obtain ⟨pre,req,post,site,shape,lo,hi,stop⟩ := denial
            exact ⟨pre,req,post ++ after₁,site,by simp [shape],lo,hi,
              fun f lower upper => NativePlacementPayMeter14.bind_stopped (stop f lower upper)⟩


theorem stable {p : Exec C α} (built : Program C p) : Stable p := by
  induction built with
  | pure x =>
    intro original xs left value success b
    cases success
    simp [cost,NativePlacementPayMeter14.pure]
  | reject atSite =>
    intro original xs left value success
    cases success
  | lift atSite action =>
    intro original xs left value success b
    cases act : action () <;> simp only [lift,act] at success ⊢ <;> cases success
    simp [cost]
  | gate atSite r alloc =>
    intro original xs left value success b
    by_cases paid : r.bytes ≤ original
    · cases a : alloc () with
      | none =>
        rw [NativePlacementPayMeter14.gate_unavailable paid a] at success
        cases success
      | some x =>
        rw [NativePlacementPayMeter14.gate_accepted paid a] at success
        cases success
        have one : cost [r] = r.bytes := by simp [cost]
        rw [one]
        split
        next enough => exact NativePlacementPayMeter14.gate_accepted enough a
        next short =>
          refine ⟨[],r,[],atSite,rfl,Nat.zero_le _,by simpa [cost] using Nat.lt_of_not_ge short,?_⟩
          intro f _ under
          simp only [cost,List.map_nil,List.sum_nil,Nat.zero_add,Nat.sub_zero] at under ⊢
          exact NativePlacementPayMeter14.gate_denied alloc under
    · rw [NativePlacementPayMeter14.gate_denied alloc (Nat.lt_of_not_ge paid)] at success
      cases success
  | bind _ _ ih ih' => exact composed ih ih'

variable {p : Exec C α} {initial : Nat} {trace : List Request} {balance : Nat} {result : α}

theorem first_unpaid (built : Program C p) (done : p initial = ⟨trace,balance,.ok result⟩)
    {b : Nat} (short : b < cost trace) : Denial p trace b := by
  simpa only [ite_eq_right (Nat.not_le.mpr short)] using stable built done b

theorem funded (built : Program C p) (done : p initial = ⟨trace,balance,.ok result⟩)
    {b : Nat} (paid : cost trace ≤ b) :
    p b = ⟨trace,b - cost trace,.ok result⟩ := by
  simpa only [ite_eq_left paid] using stable built done b

theorem cutoff (built : Program C p) (done : p initial = ⟨trace,balance,.ok result⟩) (b : Nat) :
    (∃ x, (p b).outcome = .ok x) ↔ cost trace ≤ b := by
  constructor
  · rintro ⟨x,ok⟩
    apply Nat.le_of_not_gt
    intro short
    obtain ⟨_,_,_,_,_,lo,hi,stop⟩ := first_unpaid built done short
    rw [stop b lo hi] at ok
    cases ok
  · intro paid
    exact ⟨result,by rw [funded built done paid]⟩

/-- Invert an observed refusal on a program that can finish. Its unused
    balance is exact and retrying anywhere in its interval preserves
    both the accepted prefix and the concrete refusal checkpoint. -/
theorem retry {b left : Nat} {pre : List Request} {site : C} {req : Request}
    (built : Program C p) (done : p initial = ⟨trace,balance,.ok result⟩)
    (stopped : p b = ⟨pre,left,.error (.denied site req)⟩) :
    (∃ post, trace = pre ++ req :: post) ∧
    cost pre + left = b ∧ left < req.bytes ∧
    ∀ extra, left + extra < req.bytes →
      p (b + extra) = ⟨pre,left + extra,.error (.denied site req)⟩ := by
  have short : b < cost trace := by
    apply Nat.lt_of_not_ge
    intro paid
    rw [funded built done paid] at stopped
    cases stopped
  obtain ⟨earlier,r,later,cp,shape,lo,hi,stop⟩ := first_unpaid built done short
  rw [stop b lo hi] at stopped
  cases stopped
  refine ⟨⟨later,shape⟩,by omega,by omega,?_⟩
  intro extra below
  rw [stop _ (by omega) (by omega)]
  rw [show b + extra - cost pre = b - cost pre + extra by omega]

theorem cost_le {xs ys : List Request} (part : xs <+: ys) : cost xs ≤ cost ys := by
  obtain ⟨zs,rfl⟩ := part
  rw [cost_append]
  exact Nat.le_add_right _ _

theorem accepted (built : Program C p) (done : p initial = ⟨trace,balance,.ok result⟩) (b : Nat) :
    (p b).accepted <+: trace ∧ cost (p b).accepted ≤ b := by
  by_cases paid : cost trace ≤ b
  · rw [funded built done paid]
    exact ⟨⟨[],List.append_nil _⟩,paid⟩
  · obtain ⟨pre,r,post,_,shape,lo,hi,stop⟩ := first_unpaid built done (Nat.lt_of_not_ge paid)
    rw [stop _ lo hi]
    exact ⟨⟨r :: post,shape.symm⟩,lo⟩

/-- Every affordable prefix of the successful trace is run in full,
    including zero-byte gates after the last positive debit. -/
theorem longest (built : Program C p) (done : p initial = ⟨trace,balance,.ok result⟩)
    (b : Nat) {xs : List Request} (part : xs <+: trace) :
    xs <+: (p b).accepted ↔ cost xs ≤ b := by
  refine ⟨fun sub => Nat.le_trans (cost_le sub) (accepted built done b).2,?_⟩
  intro affordable
  by_cases paid : cost trace ≤ b
  · rw [funded built done paid]
    exact part
  · obtain ⟨pre,r,post,_,shape,lo,hi,stop⟩ := first_unpaid built done (Nat.lt_of_not_ge paid)
    rw [stop _ lo hi]
    change xs <+: pre
    have prior : pre <+: trace := ⟨r :: post,shape.symm⟩
    have edge : pre ++ [r] <+: trace := ⟨post,by simp [shape]⟩
    rcases List.prefix_or_prefix_of_prefix part prior with short | longer
    · exact short
    by_cases small : xs.length ≤ pre.length
    · rw [longer.eq_of_length_le small]
      exact ⟨[],List.append_nil _⟩
    have covered : pre ++ [r] <+: xs := by
      rcases List.prefix_or_prefix_of_prefix part edge with near | past
      · have same := near.eq_of_length_le (by simp; omega)
        rw [same]
        exact ⟨[],List.append_nil _⟩
      · exact past
    have enough := Nat.le_trans (cost_le covered) affordable
    rw [cost_append,show cost [r] = r.bytes by simp [cost]] at enough
    exact False.elim (Nat.not_le.mpr hi enough)

theorem monotone (built : Program C p) (done : p initial = ⟨trace,balance,.ok result⟩)
    {a b : Nat} (more : a ≤ b) : (p a).accepted <+: (p b).accepted := by
  obtain ⟨part,fits⟩ := accepted built done a
  exact (longest built done b part).mpr (Nat.le_trans fits more)

/-- The exact additional payment that takes the caller past a failed
    gate depends on its retained balance, even for repeated requests. -/
theorem advance {b left : Nat} {pre : List Request} {site : C} {req : Request}
    (built : Program C p) (done : p initial = ⟨trace,balance,.ok result⟩)
    (stopped : p b = ⟨pre,left,.error (.denied site req)⟩) (extra : Nat) :
    pre ++ [req] <+: (p (b + extra)).accepted ↔ req.bytes - left ≤ extra := by
  obtain ⟨⟨post,shape⟩,money,_,_⟩ := retry built done stopped
  have part : pre ++ [req] <+: trace := ⟨post,by simp [shape]⟩
  rw [longest built done _ part,cost_append,show cost [req] = req.bytes by simp [cost]]
  omega

end RegexRel.SourceMatch.Trust.NativePlacementPrefix14
