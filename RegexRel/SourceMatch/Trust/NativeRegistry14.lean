module

public import RegexRel.SourceMatch.Trust.NativeLoan14

/-! Allocation identities and per-allocation loan tokens obey separate counters.
A valid registry relates the address table to the allocation counter and each
occupied slot's stack to its loan counter. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRegistry14

open NativeLoan14
open MirBorrow14 (Kind Loan)

def Valid (m : Memory α) : Prop :=
  IdsValid m ∧ ∀ address a, m.atAddress address = some a → MirBorrow14.Valid (project a)

theorem id_lt_nextId {m : Memory α} (valid : Valid m) {address : Nat} {a : Allocation α}
    (found : m.atAddress address = some a) : a.id < m.nextId :=
  valid.1.1 address a.id (by simp [identityAt, found])

theorem address_eq_of_id_eq {m : Memory α} (valid : Valid m) {x y : Nat}
    {a b : Allocation α} (left : m.atAddress x = some a) (right : m.atAddress y = some b)
    (sameId : a.id = b.id) : x = y :=
  valid.1.2 x y b.id (by simp [identityAt, left, sameId]) (by simp [identityAt, right])

theorem loan_lt_nextLoan {m : Memory α} (valid : Valid m) {address : Nat} {a : Allocation α}
    (found : m.atAddress address = some a) {loan : Loan} (live : loan ∈ a.stack) :
    loan.token < a.nextLoan :=
  (valid.2 address a found).1 loan live

theorem loan_tokens_nodup {m : Memory α} (valid : Valid m) {address : Nat} {a : Allocation α}
    (found : m.atAddress address = some a) : (a.stack.map Loan.token).Nodup :=
  (valid.2 address a found).2

theorem empty_valid : Valid (empty : Memory α) := by
  refine ⟨empty_idsValid, ?_⟩
  simp [empty]

private theorem loans_frame {m after : Memory α} {address : Nat}
    {slot : Option (Allocation α)} (valid : Valid m) (here : after.atAddress address = slot)
    (elsewhere : PreservesElsewhere m after address)
    (slotValid : ∀ a, slot = some a → MirBorrow14.Valid (project a)) :
    ∀ other a, after.atAddress other = some a → MirBorrow14.Valid (project a) := by
  intro other a found
  by_cases same : other = address
  · subst other
    exact slotValid a (here.symm.trans found)
  · exact valid.2 other a ((elsewhere other same).symm.trans found)

private theorem modify_valid {m : Memory α} {address : Nat} {old new : Allocation α}
    (valid : Valid m) (found : m.atAddress address = some old) (sameId : new.id = old.id)
    (newValid : MirBorrow14.Valid (project new)) : Valid (store m address (some new)) := by
  refine ⟨existing_store_idsValid valid.1 found sameId, ?_⟩
  apply loans_frame valid (store_here ..) (fun other diff => store_elsewhere _ _ other _ diff)
  intro a slot
  cases slot
  exact newValid

theorem allocate_valid {m after : Memory α} {address : Nat} {p : Place} {value : α}
    (valid : Valid m) (done : allocate m address value = some (p, after)) : Valid after := by
  have ids := allocate_idsValid valid.1 done
  obtain ⟨vacant, _, _, _, _⟩ := allocate_spec done
  simp [allocate, vacant] at done
  obtain ⟨_, rfl⟩ := done
  refine ⟨ids, ?_⟩
  intro other a found
  by_cases same : other = address
  · subst other
    simp [store] at found
    subst a
    exact MirBorrow14.fresh_valid m.nextId value
  · exact valid.2 other a (by simpa [store, same] using found)

theorem free_valid {m after : Memory α} {address : Nat} {p : Place}
    (valid : Valid m) (done : free m address p = some after) : Valid after := by
  obtain ⟨_, vacant, _, elsewhere⟩ := free_spec done
  exact ⟨free_idsValid valid.1 done, loans_frame valid vacant elsewhere (by simp)⟩

theorem borrow_valid {m after : Memory α} {address : Nat} {p : Place}
    {kind : Kind} {r : Pointer} (valid : Valid m)
    (done : borrow m address p kind = some (r, after)) : Valid after := by
  cases found : locate m address p with
  | none => simp [borrow, found] at done
  | some a =>
    simp [borrow, found] at done
    obtain ⟨_, _, rfl⟩ := done
    have slot := (locate_sound found).1
    exact modify_valid valid slot rfl (MirBorrow14.push_valid (project a) kind
      (valid.2 address a slot))

theorem reborrow_valid {m after : Memory α} {address : Nat} {r child : Pointer}
    (valid : Valid m) (done : reborrowShared m address r = some (child, after)) :
    Valid after := by
  cases found : locateLoan m address r with
  | none => simp [reborrowShared, found] at done
  | some a =>
    simp [reborrowShared, found] at done
    obtain ⟨_, _, rfl⟩ := done
    have slot := (locateLoan_sound found).1
    exact modify_valid valid slot rfl (MirBorrow14.push_valid (project a) .shared
      (valid.2 address a slot))

theorem write_valid {m after : Memory α} {address : Nat} {r : Pointer} {value : α}
    (valid : Valid m) (done : write m address r value = some after) : Valid after := by
  obtain ⟨a, found, _, _, _, _, wrote, _, elsewhere⟩ := write_spec done
  refine ⟨write_idsValid valid.1 done, loans_frame valid wrote elsewhere ?_⟩
  intro b slot
  cases slot
  exact valid.2 address a found

theorem release_valid {m after : Memory α} {address : Nat} {r : Pointer}
    (valid : Valid m) (done : release m address r = some after) : Valid after := by
  cases found : locateLoan m address r with
  | none => simp [release, found] at done
  | some a =>
    simp [release, found] at done
    subst after
    have slot := (locateLoan_sound found).1
    have stackValid := valid.2 address a slot
    refine modify_valid valid slot (new := {a with stack := a.stack.tail}) rfl ?_
    refine ⟨fun l member => stackValid.1 l (List.mem_of_mem_tail member), ?_⟩
    change (a.stack.tail.map Loan.token).Nodup
    rw [List.map_tail]
    exact stackValid.2.tail

theorem replace_valid {m after : Memory α} {address : Nat} {p newPlace : Place}
    {value : Option α} (valid : Valid m)
    (done : replace m address p value = some (newPlace, after)) : Valid after := by
  cases found : locate m address p with
  | none => simp [replace, found] at done
  | some a =>
    simp [replace, found] at done
    obtain ⟨_, _, rfl⟩ := done
    have slot := (locate_sound found).1
    exact modify_valid valid slot rfl (valid.2 address a slot)

/-- A token below the loan counter that is absent from the live stack. -/
def Retired (a : Allocation α) (token : Nat) : Prop :=
  token < a.nextLoan ∧ token ∉ a.stack.map Loan.token

/-- A successful release removes the token entirely, including from suspended loans. -/
theorem release_retires {m after : Memory α} {address : Nat} {r : Pointer}
    (valid : Valid m) (done : release m address r = some after) :
    ∃ a, after.atAddress address = some a ∧ place address a = r.place ∧
      Retired a r.loan.token := by
  cases found : locateLoan m address r with
  | none => simp [release, found] at done
  | some a =>
    simp [release, found] at done
    subst after
    obtain ⟨slot, matching, head⟩ := locateLoan_sound found
    have stackValid := valid.2 address a slot
    refine ⟨{a with stack := a.stack.tail}, store_here .., matching, ?_⟩
    cases stack : a.stack with
    | nil => simp [stack] at head
    | cons loan rest =>
      simp [stack] at head
      subst loan
      refine ⟨stackValid.1 r.loan (by simp [project, stack]), ?_⟩
      have noDuplicates := stackValid.2
      simpa [project, stack] using (List.nodup_cons.mp (by simpa [project, stack] using
        noDuplicates : (r.loan.token :: rest.map Loan.token).Nodup)).1

/-- Issuance takes the next token, so it preserves retirement of every older token. -/
theorem retired_push {a : Allocation α} {token : Nat} (retired : Retired a token)
    (kind : Kind) : Retired (push a kind) token := by
  refine ⟨Nat.lt_succ_of_lt retired.1, ?_⟩
  simp [push, Nat.ne_of_lt retired.1, retired.2]

theorem retired_tail {a : Allocation α} {token : Nat} (retired : Retired a token) :
    Retired {a with stack := a.stack.tail} token := by
  refine ⟨retired.1, ?_⟩
  change token ∉ a.stack.tail.map Loan.token
  rw [List.map_tail]
  exact fun member => retired.2 (List.mem_of_mem_tail member)

theorem retired_refused {m : Memory α} {address : Nat} {a : Allocation α}
    {r : Pointer} (found : m.atAddress address = some a) (retired : Retired a r.loan.token)
    (value : α) : read m address r = none ∧ write m address r value = none ∧
      reborrowShared m address r = none ∧ release m address r = none := by
  apply missing_loan_refused
  cases live : locateLoan m address r with
  | none => rfl
  | some b =>
    obtain ⟨slot, _, head⟩ := locateLoan_sound live
    have same : b = a := Option.some.inj (slot.symm.trans found)
    subst b
    exfalso
    apply retired.2
    cases stack : a.stack with
    | nil => simp [stack] at head
    | cons loan rest =>
      simp [stack] at head
      simp [head]

theorem release_refuses_reuse {m after : Memory α} {address : Nat} {r : Pointer}
    (valid : Valid m) (done : release m address r = some after) (value : α) :
    read after address r = none ∧ write after address r value = none ∧
      reborrowShared after address r = none ∧ release after address r = none := by
  obtain ⟨a, found, _, retired⟩ := release_retires valid done
  exact retired_refused found retired value

end RegexRel.SourceMatch.Trust.NativeRegistry14
