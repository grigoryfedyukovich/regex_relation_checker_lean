module

public import RegexRel.SourceRelation.Checked.IndependentReports

/-! Distinct time profiles can lead to a decision on one side and a stop
on the other. Compare claims only after deriving the same plan for both. -/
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

variable {c : Report} {k : Nat} {n m : Native} {b d : Pair}

theorem common (v : Origin program x z a n m b d) :
    ∃ u q file, Evidence program x a b u q ∧
      Evidence program (second x z file) a d u q ∧ sourceFile program x a z = some file := by
  obtain ⟨_,left,_⟩ := v.left
  obtain ⟨file,_,right⟩ := v.right
  obtain ⟨l,p,one⟩ := evidence program left
  obtain ⟨l',p',two⟩ := evidence program right
  have prep := two.prepared
  rw [same_launch program,one.prepared] at prep
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj prep)
  exact ⟨_,_,_,one,two,inverse program right v.receipt⟩

theorem clocks (ok : check program x z a = some c) :
    ∃ l p file rows es wire g t u,
      prepare program x a = some (l,p) ∧ x.wire = some file ∧ z.wire = some g ∧
      ClockWire.read x.clock = some rows ∧ ClockWire.read z.clock = some es ∧
      PinTransport.replay pg x.lim l p rows file = some t ∧
      ReceiptDetail.replay pg (PinTransport.extend x.lim) l p es g = some u ∧
      PinTransport.restore pg x.lim l p es g = some wire ∧ g.size = wire.size + 78 ∧
      x.clock = ClockWire.encode (ClockSites.readings t.timed.trace) ∧
      z.clock = ClockWire.encode (ClockSites.readings u.timed.trace) ∧
      ReportLanguages.Returned program.base x.lim c.left l p t ∧
      ReportLanguages.Returned program.base x.lim c.right l p u := by
  have v := ((check_iff program).mp ok).2.1
  obtain ⟨l,p,f,one,two,_⟩ := common program v
  obtain ⟨rows,file,t,read,present,first,_,lang⟩ := one.run
  obtain ⟨es,wire,u,read',_,other,correct,lang'⟩ := two.run
  have price := plan program one.prepared
  obtain ⟨_,_,lt⟩ := PinTransport.forward price first
  obtain ⟨_,rep,rt⟩ := PinTransport.forward price other
  have up : PinTransport.upgrade pg x.lim l p es wire = some c.right.guardedFile :=
    Option.map_eq_some_iff.mpr ⟨u,other,correct.symm⟩
  refine ⟨l,p,file,rows,es,wire,_,t,u,one.prepared,present,v.receipt,read,read',first,
    ?_,(PinTransport.roundtrip price).mp up,(PinTransport.exact_growth price up).1,
    ?_,?_,lang,lang'⟩
  · rw [correct]
    exact rep
  · exact ((ClockWire.read_iff ..).mp read).2.1.trans
      (congrArg ClockWire.encode (CommandTrace.clock_exact lt).1)
  · exact ((ClockWire.read_iff ..).mp read').2.1.trans
      (congrArg ClockWire.encode (CommandTrace.clock_exact rt).1)

theorem decisions (ok : check program x z a = some c) :
    ∃ l p, prepare program x a = some (l,p) ∧
      ∀ left right, Decisions.classify c.left.detail.phase = some left →
        Decisions.classify c.right.detail.phase = some right →
        left = right ∧ Decisions.Meaning l.route.val.cfg.policy l.route.val.fields.request left := by
  obtain ⟨l,p,_,one,two,_⟩ := common program ((check_iff program).mp ok).2.1
  have lft := validated program one
  have rgt := validated program two
  exact ⟨l,p,one.prepared,fun _ _ got want =>
    ⟨RecordCommand.independent_agreement program lft rgt got want,
     RecordCommand.claim_meaning program lft got⟩⟩

theorem reconstruct (ok : check program x z a = some c) :
    PredecessorArray.Backed program x c.left ∧
      ∃ file, sourceFile program x a z = some file ∧
        PredecessorArray.Backed program (second x z file) c.right := by
  have v := ((check_iff program).mp ok).2.1
  obtain ⟨_,h,_⟩ := v.left
  obtain ⟨f,_,u⟩ := v.right
  exact ⟨PredecessorArray.healthy program h,f,inverse program u v.receipt,
    PredecessorArray.healthy program u⟩

theorem frames (ok : check program x z a = some c) :
    ∃ left right, let h := header program x
                  c.original.out = h ++ left ∧ c.guarded.out = h ++ right ∧
                  ∀ j, c.quota.admits j →
                    Coupled.Delivered h left j x.native ∧ Coupled.Delivered h right j z.native := by
  obtain ⟨lo,hi,left,right,h,g,_⟩ := shape program ((check_iff program).mp ok).2.1
  refine ⟨left,right,h,g,fun j adm => ?_⟩
  obtain ⟨paid,_,a,b⟩ := ((sound program ok).2 j).mpr adm
  exact ⟨a.frames lo h paid,b.frames hi g paid⟩

/-- With independent clocks unequal return codes need not indicate a short
write. The last clause captures two different completed results. -/
theorem exits (ok : check program x z a = some c) (hit : c.quota.admits k) :
    (x.native.status ≠ z.native.status ↔
      (min c.original.out.size c.guarded.out.size ≤ k ∧
        k < max c.original.out.size c.guarded.out.size) ∨
      (max c.original.out.size c.guarded.out.size ≤ k ∧ c.original.status ≠ c.guarded.status)) := by
  obtain ⟨_,v,left,right⟩ := ((sound program ok).2 k).mpr hit
  obtain ⟨a,b,_⟩ := shape program v
  rw [left.exitCode,right.exitCode]
  split <;> split <;> omega

theorem all_limits (v : Origin program x z a n m b d) (paid : (header program x).size ≤ k)
    (t u : Nat) (left : 0 < t ∧ t < 2^64) (right : 0 < u ∧ u < 2^64) :
    check program {x with native := Coupled.realize n k t}
      {z with native := Coupled.realize m k u} a =
      some ⟨Coupled.expected n m k,n,m,b,d⟩ := by
  have first := Coupled.realize_written n k t left
  have last := Coupled.realize_written m k u right
  obtain ⟨lo,hi,_⟩ := shape program v
  have q : infer (Coupled.realize n k t) (Coupled.realize m k u) = Coupled.expected n m k :=
    Coupled.inferred lo hi first last
  rw [← q]
  exact complete program (x := {x with native := Coupled.realize n k t})
    (z := {z with native := Coupled.realize m k u}) (a := a) (k := k)
    ⟨paid,⟨v.passed,v.left,v.right,v.receipt,v.delivered⟩,first,last⟩

variable (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)

theorem shared_clock {r : Coupled.Report}
    (ok : Coupled.check program help x z a = some (.report r)) :
    check program x z a = some ⟨r.quota,r.original,r.guarded,r.pair,r.pair⟩ := by
  obtain ⟨paid,run⟩ := (Coupled.report_iff program help).mp ok
  obtain ⟨gate,clock,s,ran,wire,seen,observed,solved⟩ := (Coupled.read_iff program).mp run
  obtain ⟨_,_,_,f,_,present,_⟩ := (CommandReceipt.report_iff program).mp
    ((healthy_iff program).mp ran).choose_spec.2
  refine (check_iff program).mpr ⟨paid,⟨gate,⟨s,ran,seen⟩,⟨f,s,?_⟩,wire,observed⟩,solved⟩
  change healthy program {x with clock := z.clock, wire := some f, native := z.native} a = some (s,r.pair)
  rw [clock,← present]
  exact ran

theorem shared_iff {r : Coupled.Report} :
    Coupled.check program help x z a = some (.report r) ↔
      z.clock = x.clock ∧ check program x z a = some ⟨r.quota,r.original,r.guarded,r.pair,r.pair⟩ := by
  constructor
  · intro got
    have clock := ((Coupled.read_iff program).mp ((Coupled.report_iff program help).mp got).2).2.1
    exact ⟨clock,shared_clock program help got⟩
  · rintro ⟨clock,h⟩
    obtain ⟨paid,v,solved⟩ := (check_iff program).mp h
    obtain ⟨s,ran,first⟩ := v.left
    exact (Coupled.report_iff program help).mpr ⟨paid,(Coupled.read_iff program).mpr
      ⟨v.passed,clock,s,ran,v.receipt,first,v.delivered,solved⟩⟩

end RegexRel.SourceRelation.Checked.Separate
