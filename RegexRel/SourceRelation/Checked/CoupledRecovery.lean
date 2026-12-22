module

public import RegexRel.SourceRelation.Checked.CoupledReader

/-! Soundness and completeness for a pair of native records. The
definition of Valid uses the older full command reader on a proposed
complete original observation. The executable Coupled.check sees only
the two actual captures. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Coupled

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input projection)
open StreamCapture (Port)
open InterruptedProcess (Native observe)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open StreamRecord (healthy header)
open StreamEmission (full full_iff healthy_shape)

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384


variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
  {x : Input} {a : Limit} {z : Other} {c : Report} {k : Nat}


def Valid (x : Input) (z : Other) (a : Limit) (n m : Native) (b : Pair) (k : Nat) : Prop :=
  (header program x).size ≤ k ∧
  z.clock = x.clock ∧ z.wire = some b.guardedFile ∧
  (∃ s, full program help {x with native := n} a = some (s,b) ∧
    observe 0 b.guardedSeen = some m) ∧
  Written n x.native k ∧ Written m z.native k

variable {n m : Native} {b : Pair} {s : Delivery.Seen}

theorem common_status (ok : full program help {x with native := n} a = some (s,b))
    (gm : observe 0 b.guardedSeen = some m) :
    0 ≤ n.status ∧ 0 ≤ m.status ∧ n.status = m.status ∧
    n.out = s.out ∧ m.out = b.guardedSeen.out ∧
    (header program x).size ≤ n.out.size ∧ (header program x).size ≤ m.out.size := by
  obtain ⟨_,good,native⟩ := (full_iff program help).mp ok
  obtain ⟨code,left,right,h,g⟩ := healthy_shape program good
  change observe 0 s = some n at native
  change s = ⟨.exit code,header program x ++ left,.empty⟩ at h
  change b.guardedSeen = ⟨.exit code,header program x ++ right,.empty⟩ at g
  rw [h,InterruptedProcess.normal] at native
  rw [g,InterruptedProcess.normal] at gm
  rw [← Option.some.inj gm,← Option.some.inj native,h,g]
  simp

/-- Every admitted capacity reproduces both observations, and no other
capacity does. This includes the case of a shorter original report. -/
theorem sound (ok : check program help x z a = some (.report c)) :
    c.quota = infer x.native z.native ∧
    ∀ j, Valid program help x z a c.original c.guarded c.pair j ↔ c.quota.admits j := by
  obtain ⟨paid,report⟩ := (report_iff program help).mp ok
  obtain ⟨gate,clock,obs,good,wire,native,guarded,solved⟩ := (read_iff program).mp report
  have whole : full program help {x with native := c.original} a = some (obs,c.pair) :=
    (full_iff program help).mpr ⟨gate,good,native⟩
  obtain ⟨lo,hi,_⟩ := common_status program help whole guarded
  obtain ⟨quota,eq⟩ := (solve_iff lo hi).mp solved
  refine ⟨quota,fun j => ⟨fun e => (eq j).mp e.2.2.2.2,fun hit => ?_⟩⟩
  obtain ⟨one,two⟩ := (eq j).mpr hit
  have size := one.size
  exact ⟨by omega,clock,wire,⟨obs,whole,guarded⟩,one,two⟩

theorem complete (v : Valid program help x z a n m b k) :
    check program help x z a = some (.report ⟨infer x.native z.native,n,m,b⟩) := by
  obtain ⟨paid,clock,wire,⟨obs,whole,guarded⟩,one,two⟩ := v
  obtain ⟨lo,hi,_,_,_,left,_⟩ := common_status program help whole guarded
  obtain ⟨gate,good,native⟩ := (full_iff program help).mp whole
  have size := one.size
  refine (report_iff program help).mpr ⟨by omega,(read_iff program).mpr ?_⟩
  exact ⟨gate,clock,obs,good,wire,native,guarded,
    (solve_iff lo hi).mpr ⟨rfl,equivalence_class lo hi one two⟩⟩

theorem rejects_iff :
    (¬ ∃ answer, check program help x z a = some (.report answer)) ↔
    ¬ ∃ left right pair j, Valid program help x z a left right pair j := by
  constructor
  · rintro no ⟨left,right,pair,j,v⟩
    exact no ⟨_,complete program help v⟩
  · rintro no ⟨d,ok⟩
    exact no ⟨_,_,_,_,((sound program help ok).2 d.quota.first).mpr d.quota.least.1⟩

theorem unique (ok : check program help x z a = some (.report c))
    (v : Valid program help x z a n m b k) :
    n = c.original ∧ m = c.guarded ∧ b = c.pair ∧ c.quota.admits k := by
  have eq := Option.some.inj (ok.symm.trans (complete program help v))
  cases eq
  exact ⟨rfl,rfl,rfl,((sound program help ok).2 k).mp v⟩

theorem smallest (ok : check program help x z a = some (.report c)) :
    Valid program help x z a c.original c.guarded c.pair c.quota.first ∧
      ∀ n m b j, Valid program help x z a n m b j → c.quota.first ≤ j := by
  exact ⟨((sound program help ok).2 _).mpr c.quota.least.1,
    fun _ _ _ _ v => c.quota.least.2 _ (unique program help ok v).2.2.2⟩

theorem identifiable (v : Valid program help x z a n m b k) :
    (∀ n' m' b' j, Valid program help x z a n' m' b' j → j = k) ↔
      x.native.status = -6 ∨ z.native.status = -6 := by
  have ok := complete program help v
  have eq := (sound program help ok).2
  change ∀ j, Valid program help x z a n m b j ↔ (infer x.native z.native).admits j at eq
  have adm := (eq k).mp v
  unfold infer at adm eq
  by_cases cut : x.native.status = -6 ∨ z.native.status = -6
  · simp only [cut, ↓reduceIte, Range.admits] at adm eq
    refine ⟨fun _ => cut,fun _ n' m' b' j v' => ?_⟩
    have h : (infer x.native z.native).admits j :=
      (unique program help ok v').2.2.2
    simp only [infer,cut,↓reduceIte,Range.admits] at h
    exact h.trans adm.symm
  · simp only [cut, ↓reduceIte,Range.admits] at adm eq
    exact ⟨fun only => by have h := only n m b (k+1) ((eq _).mpr (by omega)); omega,
      fun h => (cut h).elim⟩

end RegexRel.SourceRelation.Checked.Coupled
