module

public import RegexRel.SourceRelation.Checked.IndependentLaunch

/-! Intersect file-size constraints after replaying each RR1 against its own
event stream. A report from one time profile need not be a report from the
other. The checker takes two native captures and one command. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Separate

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input projection)
open InterruptedProcess (Native observe)
open BudgetedHeaders (Limit)
open ClockSites (Reading)
open PairedReceipt (Pair)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open StreamRecord (healthy gate header)
open StreamEmission (start preflight healthy_iff healthy_shape)
open Coupled (Other Written solve infer)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  {x : Input} {a : Limit} {obs : Delivery.Seen} {ans : Pair}
  {z : Other} {f : ByteArray} {l : Launch} {p : Price}


structure Report where
  quota : Coupled.Range
  original : Native
  guarded : Native
  left : Pair
  right : Pair

variable {c : Report} {n m : Native} {b d : Pair} {k : Nat}

/-- The old wire for the second clock is an internal reconstruction only. -/
def check (x : Input) (z : Other) (a : Limit) : Option Report := do
  guard (StreamRecord.gate program x = true ∧ (header program x).size ≤ x.native.out.size)
  let (s,b) ← healthy program x a
  let n ← observe 0 s
  let file ← sourceFile program x a z
  let (_,d) ← healthy program (second x z file) a
  guard (z.wire = some d.guardedFile)
  let m ← observe 0 d.guardedSeen
  let quota ← solve n m x.native z.native
  return ⟨quota,n,m,b,d⟩

/-- Realizability is defined in terms of the two complete command replays
and two writes at k. There is no call to the inverse, solver or checker. -/
structure Origin (x : Input) (z : Other) (a : Limit) (n m : Native) (b d : Pair) : Prop where
  passed : StreamRecord.gate program x = true
  left : ∃ s, healthy program x a = some (s,b) ∧ observe 0 s = some n
  right : ∃ file t, healthy program (second x z file) a = some (t,d)
  receipt : z.wire = some d.guardedFile
  delivered : observe 0 d.guardedSeen = some m

def Valid (x : Input) (z : Other) (a : Limit) (n m : Native) (b d : Pair) (k : Nat) : Prop :=
  (header program x).size ≤ k ∧ Origin program x z a n m b d ∧
    Written n x.native k ∧ Written m z.native k

theorem source_unique (v : Origin program x z a n m b d) :
    ∃! file, ∃ t, healthy program (second x z file) a = some (t,d) := by
  obtain ⟨file,t,ran⟩ := v.right
  refine ⟨file,⟨t,ran⟩,?_⟩
  rintro other ⟨u,h⟩
  exact Option.some.inj ((inverse program h v.receipt).symm.trans (inverse program ran v.receipt))

theorem shape (v : Origin program x z a n m b d) :
    0 ≤ n.status ∧ 0 ≤ m.status ∧
    ∃ left right, n.out = header program x ++ left ∧ m.out = header program x ++ right ∧
      n.err = .empty ∧ m.err = .empty := by
  obtain ⟨s,first,seen⟩ := v.left
  obtain ⟨_,t,other⟩ := v.right
  obtain ⟨code,left,_,hl,_⟩ := healthy_shape program first
  obtain ⟨code',_,right,_,hr⟩ := healthy_shape program other
  have next := v.delivered
  rw [hl,InterruptedProcess.normal] at seen
  rw [hr,InterruptedProcess.normal] at next
  rw [← Option.some.inj seen,← Option.some.inj next]
  exact ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,left,right,rfl,rfl,rfl,rfl⟩

theorem lengths (v : Origin program x z a n m b d) :
    (header program x).size ≤ n.out.size ∧ (header program x).size ≤ m.out.size := by
  obtain ⟨_,_,left,right,h,g,_⟩ := shape program v
  rw [h,g]
  simp

theorem check_iff :
    check program x z a = some c ↔
      (header program x).size ≤ x.native.out.size ∧
      Origin program x z a c.original c.guarded c.left c.right ∧
      solve c.original c.guarded x.native z.native = some c.quota := by
  unfold check
  simp only [guard,Bind.bind,Option.bind_eq_some_iff,Prod.exists]
  constructor
  · intro yes
    split at yes
    next pass =>
      obtain ⟨_,_,s,left,hl,n,ns,file,_,t,right,hr,rest⟩ := yes
      split at rest
      next receipt =>
        obtain ⟨_,_,m,ms,q,solved,eq⟩ := rest
        cases Option.some.inj eq
        exact ⟨pass.2,⟨pass.1,⟨s,hl,ns⟩,⟨file,t,hr⟩,receipt,ms⟩,solved⟩
      next => simp at rest
    next => simp at yes
  · rintro ⟨paid,v,q⟩
    obtain ⟨s,run,hit⟩ := v.left
    obtain ⟨file,t,other⟩ := v.right
    exact ⟨(),by simp [paid,v.passed],s,_,run,_,hit,file,inverse program other v.receipt,
      t,_,other,(),by simp [v.receipt],_,v.delivered,_,q,rfl⟩

theorem sound (ok : check program x z a = some c) :
    c.quota = infer x.native z.native ∧
      ∀ j, Valid program x z a c.original c.guarded c.left c.right j ↔ c.quota.admits j := by
  obtain ⟨paid,v,solved⟩ := (check_iff program).mp ok
  obtain ⟨lo,hi,_⟩ := shape program v
  obtain ⟨quota,compat⟩ := (Coupled.solve_iff lo hi).mp solved
  refine ⟨quota,fun j => ⟨fun h => (compat j).mp h.2.2,fun hit => ?_⟩⟩
  obtain ⟨one,two⟩ := (compat j).mpr hit
  have size := one.size
  exact ⟨by omega,v,one,two⟩

theorem complete (v : Valid program x z a n m b d k) :
    check program x z a = some ⟨infer x.native z.native,n,m,b,d⟩ := by
  obtain ⟨paid,h,left,right⟩ := v
  have size := left.size
  have len := (lengths program h).1
  obtain ⟨lo,hi,_⟩ := shape program h
  exact (check_iff program).mpr ⟨by omega,h,
    (Coupled.solve_iff lo hi).mpr ⟨rfl,Coupled.equivalence_class lo hi left right⟩⟩

theorem least (ok : check program x z a = some c) :
    Valid program x z a c.original c.guarded c.left c.right c.quota.first ∧
      ∀ j, Valid program x z a c.original c.guarded c.left c.right j → c.quota.first ≤ j := by
  have iff := (sound program ok).2
  exact ⟨(iff _).mpr c.quota.least.1,fun _ v => c.quota.least.2 _ ((iff _).mp v)⟩

theorem rejects :
    check program x z a = none ↔ ¬ ∃ n m b d k, Valid program x z a n m b d k := by
  constructor
  · rintro none ⟨_,_,_,_,_,h⟩
    rw [complete program h] at none
    contradiction
  · intro h
    cases ok : check program x z a with
    | none => rfl
    | some c => exact (h ⟨_,_,_,_,_,(least program ok).1⟩).elim

theorem unique (ok : check program x z a = some c)
    (alt : Valid program x z a n m b d k) :
    c.original = n ∧ c.guarded = m ∧ c.left = b ∧ c.right = d ∧ c.quota.admits k := by
  have e := Option.some.inj (ok.symm.trans (complete program alt))
  subst c
  exact ⟨rfl,rfl,rfl,rfl,((sound program ok).2 k).mp alt⟩

end RegexRel.SourceRelation.Checked.Separate
