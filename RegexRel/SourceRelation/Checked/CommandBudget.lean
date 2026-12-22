module

public import RegexRel.SourceRelation.Checked.CommandTranscript

/-! The command determines whether a resource quote exists. For a verified
report the two thresholds characterize every heap/stack replacement at
fixed rates. No successful clock trace or fabricated resource stop can
overcome a rejected preflight. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CommandBudget

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open DiagnosticRoute (BinaryReads)
open MatchRelG3CliEndpoint (Format)
open BudgetedHeaders (Limit)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open CommandTranscript (recover predict)
open PairedReceipt (Pair)

set_option maxHeartbeats 1100000
set_option maxRecDepth 16384

structure Need where
  heap : Nat
  stack : Nat
  deriving DecidableEq, Repr

def need (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price) : Need :=
  ⟨JoinedBlocks.heapNeed pin early a l p,MeteredRoute.stackNeed a l⟩

def fits (n : Need) (heap stack : Nat) : Bool :=
  decide (n.heap ≤ heap ∧ heap < 2^63 ∧ n.stack ≤ stack ∧ stack < 2^63)

def resize (a : Limit) (h k : Nat) : Limit := {a with heap := h,stack := k}

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  {svc : Startup.Services} {files : BinaryReads J} {args : List String}
  {fs : MatchRelG3ConfigFile.Services I S} {fmt : Format I S} {io : Emit.Service}
  {raw : List ClockSites.Reading} {opt : Option ByteArray} {claim : Delivery.Seen}
  {target : String} {a : Limit} {lim : Schema.Limits} {ans : Pair}
  {early : Bool} {ordinary : List String} {wire : ByteArray}
  {l : Launch} {p : Price} {n : Need}

def quote (program : CharsetRelation.Program pg) (target : String) (a : Limit)
    (svc : Startup.Services) (files : BinaryReads J) (args : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (fmt : Format I S) (io : Emit.Service) :
    Option Need := do
  let .proceed canonical print ← CommandStart.run program.base.base.route svc files args fs fmt io
    | none
  let (l,p) ← CharsetRelation.preflight program target print a InlineFlags.reference canonical fs fmt
  return need pin print a l p

theorem independent (program : CharsetRelation.Program pg) (h k : Nat) :
    quote program target (resize a h k) svc files args fs fmt io =
      quote program target a svc files args fs fmt io := rfl

theorem front_peak (pin : Canonical.Capture) (early : Bool) (a : Limit) (l : Launch) (p : Price) :
    (need pin early a l p).heap =
      max (MeteredRoute.carry early a l + p.build.total)
        (MeteredRoute.carry early a l + JoinedBlocks.worker pin a l p +
          JoinedBlocks.publication pin a l p) := by
  simp only [need,JoinedBlocks.heapNeed]
  omega

theorem resize_permits (permitted : JoinedBlocks.permits pin early a l p = true) (h k : Nat) :
    JoinedBlocks.permits pin early (resize a h k) l p = fits (need pin early a l p) h k := by
  obtain ⟨align,top,multiple,frame,parser,_⟩ := JoinedBlocks.permits_iff.mp permitted
  apply Bool.eq_iff_iff.mpr
  rw [JoinedBlocks.permits_iff,fits,decide_eq_true_eq]
  exact ⟨fun pass => pass.2.2.2.2.2,fun pass => ⟨align,top,multiple,frame,parser,pass⟩⟩

theorem lawful (permitted : JoinedBlocks.permits pin early a l p = true) :
    fits (need pin early a l p) (need pin early a l p).heap (need pin early a l p).stack = true := by
  obtain ⟨_,_,_,_,_,h,hs,k,ks⟩ := JoinedBlocks.permits_iff.mp permitted
  exact decide_eq_true ⟨le_rfl,lt_of_le_of_lt h hs,le_rfl,lt_of_le_of_lt k ks⟩

theorem predict_resize (program : CharsetRelation.Program pg)
    (start : CharsetRelation.preflight program target early a InlineFlags.reference ordinary fs fmt =
      some (l,p)) (permitted : JoinedBlocks.permits pin early a l p = true)
    (ok : predict program target io early a lim ordinary fs fmt raw wire = some (claim,ans)) (h k : Nat) :
    predict program target io early (resize a h k) lim ordinary fs fmt raw wire =
      if fits (need pin early a l p) h k then some (claim,ans) else none := by
  have same : CharsetRelation.preflight program target early (resize a h k)
      InlineFlags.reference ordinary fs fmt = some (l,p) := start
  unfold predict at ok ⊢
  simp only [start,same,Bind.bind,Option.bind_some,resize_permits permitted,permitted] at ok ⊢
  cases fuel : fits (need pin early a l p) h k
  · by_cases clear : early = true → (io .header l.header).fault = none
    · simp [guard,ite_eq_left clear]
    · simp [guard,clear]
  · exact ok

theorem report_budget (program : CharsetRelation.Program pg)
    (ok : recover program target a lim svc files args fs fmt io raw opt =
      some (claim,.report ans)) :
    ∃ req, quote program target a svc files args fs fmt io = some req ∧
      fits req req.heap req.stack = true ∧
      (∀ h k, recover program target (resize a h k) lim svc files args fs fmt io raw opt =
        if fits req h k then some (claim,.report ans) else none) := by
  obtain ⟨targetOK,ordinary,early,wire,screen,rfl,checked⟩ := (CommandReceipt.report_iff program).mp
    ((CommandTranscript.recover_iff program).mp ok)
  obtain ⟨l,p,prepared,_,permitted,_⟩ := (InterruptedProcess.device_iff program).mp checked
  have ran := (CommandTranscript.predict_iff program).mpr checked
  refine ⟨need pin early a l p,?_,lawful permitted,fun h k => ?_⟩
  · simp [quote,screen,prepared]
  · simp only [recover,guard,targetOK,↓reduceIte,pure,Bind.bind,Option.bind_some,screen,
      predict_resize program prepared permitted ran h k]
    cases fits (need pin early a l p) h k <;> rfl

theorem exact_minimum (program : CharsetRelation.Program pg)
    (ok : recover program target a lim svc files args fs fmt io raw opt = some (claim,.report ans))
    (quoted : quote program target a svc files args fs fmt io = some n) :
    recover program target (resize a n.heap n.stack) lim svc files args fs fmt io raw opt =
      some (claim,.report ans) ∧
    ∀ h k, h < n.heap ∨ k < n.stack ∨ 2^63 ≤ h ∨ 2^63 ≤ k →
      recover program target (resize a h k) lim svc files args fs fmt io raw opt = none := by
  obtain ⟨req,hq,good,every⟩ := report_budget program ok
  obtain rfl := Option.some.inj (hq.symm.trans quoted)
  refine ⟨by simp [every,good],fun h k bad => ?_⟩
  rw [every,ite_eq_right]
  simp only [fits,decide_eq_true_eq]
  omega

theorem before_analysis (program : CharsetRelation.Program pg) {why : CommandStart.Cause}
    (ok : recover program target a lim svc files args fs fmt io raw opt = some (claim,.stopped why)) :
    quote program target a svc files args fs fmt io = none ∧
    ∀ replacement limits, recover program target replacement limits svc files args fs fmt io raw opt =
      some (claim,.stopped why) := by
  have accepted := (CommandTranscript.recover_iff program).mp ok
  obtain ⟨targetOK,empty,absent,stop⟩ := (CommandReceipt.stop_iff program).mp accepted
  exact ⟨by simp [quote,stop],fun _ _ => (CommandTranscript.recover_iff program).mpr
    ((CommandReceipt.stop_iff program).mpr ⟨targetOK,empty,absent,stop⟩)⟩

end RegexRel.SourceRelation.Checked.CommandBudget
