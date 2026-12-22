module

public import RegexRel.SourceRelation.Checked.CoupledRecovery

/-! Derive the exact exit and prefix disagreement intervals on the
observed images. Every capacity in the inferred range has the same
meaning and the same heap and stack thresholds. -/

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


open CommandBudget (fits resize)
open StreamEmission (price boundary)

theorem Written.prefix {n u : Native} (w : Written n u k) :
    u.out = n.out.extract 0 k := by
  rcases w with ⟨le,rfl⟩ | ⟨_,_,_,_,rfl⟩
  · exact (StreamLimit.whole le).symm
  · rfl

theorem Written.exitCode {n u : Native} (w : Written n u k) :
    u.status = if k < n.out.size then -6 else n.status := by
  rcases w with ⟨le,rfl⟩ | ⟨lt,_,_,_,rfl⟩
  · simp [Nat.not_lt.mpr le]
  · simp [lt,StreamEmission.signal]

theorem differences (ok : check program help x z a = some (.report c)) (admitK : c.quota.admits k) :
    (x.native.status ≠ z.native.status ↔
      min c.original.out.size c.guarded.out.size ≤ k ∧ k < max c.original.out.size c.guarded.out.size) ∧
    (x.native.out ≠ z.native.out ↔ ∃ n, boundary c.original.out c.guarded.out = some n ∧ n ≤ k) := by
  obtain ⟨_,_,_,⟨_,whole,g⟩,l,r⟩ := ((sound program help ok).2 _).mpr admitK
  obtain ⟨old,_,same,_⟩ := common_status program help whole g
  constructor
  · rw [l.exitCode,r.exitCode,← same]
    split <;> split <;> omega
  · rw [l.prefix,r.prefix]
    simp only [StreamEmission.boundary_iff]
    constructor
    · intro diff
      have unequal : c.original.out ≠ c.guarded.out := fun eq =>
        diff (congrArg (fun b : ByteArray => b.extract 0 k) eq)
      obtain ⟨j,first⟩ := (WritePair.first_iff ..).mp unequal
      exact ⟨j,first,(first.2.2 k).mp diff⟩
    · rintro ⟨_,h,le⟩
      exact (h.2.2 k).mpr le

theorem guard_only (ok : check program help x z a = some (.report c)) (admitK : c.quota.admits k) :
    (x.native.status = -6 ∧ z.native.status ≠ -6 ↔
      c.guarded.out.size ≤ k ∧ k < c.original.out.size) ∧
    (x.native.status ≠ -6 ∧ z.native.status = -6 ↔
      c.original.out.size ≤ k ∧ k < c.guarded.out.size) := by
  obtain ⟨_,_,_,⟨_,whole,g⟩,l,r⟩ := ((sound program help ok).2 _).mpr admitK
  obtain ⟨old,new,_⟩ := common_status program help whole g
  simp only [ne_eq,(l.status old).1,(r.status new).1]
  omega

theorem complete_ends (ok : check program help x z a = some (.report c)) :
    (x.native.status ≠ -6 ∧ z.native.status ≠ -6 ↔
      c.quota = .atLeast (max c.original.out.size c.guarded.out.size)) ∧
    (x.native.status = -6 ∨ z.native.status = -6 ↔
      c.quota = .exact (max x.native.out.size z.native.out.size)) := by
  obtain ⟨_,_,_,⟨_,whole,g⟩,l,r⟩ := (smallest program help ok).1
  obtain ⟨old,new,_⟩ := common_status program help whole g
  have eq := (sound program help ok).1
  constructor
  · have h := eq.trans (inferred old new l r)
    simp only [ne_eq,(l.status old).1,(r.status new).1]
    split at h
    · conv_rhs => rw [h]
      simp
      omega
    · conv_rhs => rw [h]
      simp
      omega
  · rw [eq,infer]
    split <;> simp [*]

theorem priced (ok : check program help x z a = some (.report c)) :
    ∃ req, price program x a = some req ∧ fits req req.heap req.stack = true ∧
      ∀ heap stack, check program help x z (resize a heap stack) =
        if fits req heap stack then some (.report c) else none := by
  obtain ⟨le,value⟩ := (report_iff program help).mp ok
  obtain ⟨gate,clock,s,good,_⟩ := (read_iff program).mp value
  obtain ⟨rows,read,recvd⟩ := (StreamEmission.healthy_iff program).mp good
  have ran := (CommandTranscript.recover_iff program).mpr recvd
  obtain ⟨req,quote,law,all⟩ := CommandBudget.report_budget program ran
  refine ⟨req,quote,law,fun heap stack => ?_⟩
  have resizeHealthy : healthy program x (resize a heap stack) =
      if fits req heap stack then some (s,c.pair) else none := by
    simp only [healthy,read,Bind.bind,Option.bind_some,all]
    cases fits req heap stack <;> rfl
  rw [check,ite_eq_right (Nat.not_lt.mpr le)]
  cases eq : fits req heap stack with
  | false =>
    simp [readReport,gate,clock,resizeHealthy,eq]
  | true =>
    have unchanged : readReport program x z (resize a heap stack) = readReport program x z a := by
      simp only [readReport,resizeHealthy,eq,good,↓reduceIte]
    simp [unchanged,value]

end RegexRel.SourceRelation.Checked.Coupled
