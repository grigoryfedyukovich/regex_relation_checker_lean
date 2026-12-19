module

public import RegexRel.MatchRelA4NumericFields
public import RegexRel.MatchRelG3Total
public import RegexRel.MatchRelG3MeterWidths

@[expose] public section
namespace RegexRel.MatchRelA4NumericWidths

open MatchCLI (Reply)
open MatchJSON (Phases Counters Settings sum)
open MatchRelA4Numeric (Leaf u64Digits u128Digits)
open MatchRelA4CliJson (SerdeInvocation capturedSerde replySettings)
open MatchRelA4PrettyJson (JsonValue report)

structure MachineReport (reply : Reply) : Prop where
  left : (MatchText.metrics reply).1.counters.left < 2^64
  visited : (MatchText.metrics reply).1.counters.visited < 2^64
  generated : (MatchText.metrics reply).1.counters.generated < 2^64
  cap : (replySettings reply).cap < 2^64
  timeout : (replySettings reply).timeout < 2^64
  detail : match reply with
    | .normal doc => match doc.pre.d with
      | .yes subject => (MatchReport.makeWitness subject).codepoints < 2^64
      | .no _ | .unknown _ => True
    | .declined doc => doc.issue.loc.start < 2^64 ∧ doc.issue.loc.stop < 2^64

def Fits (leaf : Leaf) : Prop :=
  match leaf with
  | .flag _ => True
  | .count n => n < 2^64
  | .timing n => n < 2^128

def draftTimeValues (call : SerdeInvocation) : List Nat :=
  let phase := (MatchText.metrics call.reply).2.1
  [phase.parse, phase.build, phase.backend, phase.extract, phase.validate,
    call.previousRendering, call.previousTotal]

def detailValues : Reply → List Nat
  | .normal doc => match doc.pre.d with
    | .yes subject => [(MatchReport.makeWitness subject).codepoints]
    | .no _ | .unknown _ => []
  | .declined doc => [doc.issue.loc.start, doc.issue.loc.stop]

def countValues (reply : Reply) : List Nat :=
  let stats := (MatchText.metrics reply).1.counters
  let cfg := replySettings reply
  [stats.left, stats.visited, stats.generated, cfg.cap, cfg.timeout] ++ detailValues reply

def flagValues (reply : Reply) : List Bool := [(replySettings reply).dotNewline, false]

def projectedScalars (call : SerdeInvocation) : List Leaf :=
  (detailValues call.reply).map Leaf.count ++
    ((countValues call.reply).take 5).map Leaf.count ++
    (draftTimeValues call).map Leaf.timing ++ (flagValues call.reply).map Leaf.flag

/-- The JSON tree loses Rust integer types. The exact ordered scalar
    traversal restores the captured u128 choice inside the timings object. -/
def treeScalars : Nat → Bool → JsonValue → List Leaf
  | 0, _, _ => []
  | _ + 1, true, .number n => [.timing n]
  | _ + 1, false, .number n => [.count n]
  | _ + 1, _, .flag b => [.flag b]
  | fuel + 1, timed, .array items => items.flatMap (treeScalars fuel timed)
  | fuel + 1, timed, .object fields =>
    fields.flatMap (fun (field, value) => treeScalars fuel (timed || field == "timings") value)
  | _ + 1, _, _ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem tree_report_scalars (call : SerdeInvocation) :
    treeScalars 8 false (report call) = projectedScalars call := by
  rcases call with ⟨backend, mode, reply, shape, previousRendering, previousTotal⟩
  cases reply with
  | declined declined =>
    rfl
  | normal doc =>
    rcases doc with ⟨⟨decision, settings, counters, phases⟩, rendering⟩
    cases decision <;> rfl

theorem counts_fit {reply : Reply} (typed : MachineReport reply) : ∀ n ∈ countValues reply, n < 2^64 := by
  have detail : ∀ n ∈ detailValues reply, n < 2^64 := by
    have h := typed.detail
    cases reply with
    | declined doc =>
      simp only [detailValues, List.mem_cons, List.mem_nil_iff, or_false]
      rintro n (rfl | rfl)
      · exact h.1
      · exact h.2
    | normal doc =>
      rcases doc with ⟨⟨decision, cfg, counters, phases⟩, rendering⟩
      cases decision with
      | yes subject =>
        simp only [detailValues, List.mem_cons, List.mem_nil_iff, or_false]
        rintro _ rfl
        exact h
      | no _ | unknown _ => simp [detailValues]
  simp only [countValues, List.cons_append, List.nil_append, List.mem_cons]
  rintro n (rfl | rfl | rfl | rfl | rfl | h)
  · exact typed.left
  · exact typed.visited
  · exact typed.generated
  · exact typed.cap
  · exact typed.timeout
  · exact detail n h

theorem draft_time_values_fit (call : SerdeInvocation)
    (total : call.previousTotal = sum (MatchText.metrics call.reply).2.1 call.previousRendering)
    (initial : call.previousTotal < 2^128) : ∀ n ∈ draftTimeValues call, n < 2^128 := by
  let phase := (MatchText.metrics call.reply).2.1
  have full : phase.parse + phase.build + phase.backend + phase.extract + phase.validate +
      call.previousRendering < 2^128 := by
    rwa [total] at initial
  simp only [draftTimeValues, List.mem_cons, List.mem_nil_iff, or_false]
  rintro n (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · change phase.parse < 2^128
    omega
  · change phase.build < 2^128
    omega
  · change phase.backend < 2^128
    omega
  · change phase.extract < 2^128
    omega
  · change phase.validate < 2^128
    omega
  · omega
  · exact initial

theorem every_draft_scalar_fits (call : SerdeInvocation) (typed : MachineReport call.reply)
    (total : call.previousTotal = sum (MatchText.metrics call.reply).2.1 call.previousRendering)
    (initial : call.previousTotal < 2^128) :
    ∀ leaf ∈ treeScalars 8 false (report call), Fits leaf := by
  rw [tree_report_scalars]
  simp only [projectedScalars, List.mem_append, List.mem_map]
  rintro leaf (((⟨n, h, rfl⟩ | ⟨n, h, rfl⟩) | ⟨n, h, rfl⟩) | ⟨_, _, rfl⟩)
  · exact counts_fit typed n (List.mem_append_right _ h)
  · exact counts_fit typed n (List.mem_of_mem_take h)
  · exact draft_time_values_fit call total initial n h
  · trivial

/-- Actual draft rendering starts at zero. More generally the existing
    abstract stale draft fits if its rendering time is at most the final time. -/
theorem captured_draft_fits (backend : RegexConfig.Backend) (mode : MatchOrient.Mode) (reply : Reply)
    (typed : MachineReport reply) (prior : Nat) (older : prior ≤ (MatchText.metrics reply).2.2)
    (final : MatchCLI.FitsTime (.result reply)) :
    let call := capturedSerde backend mode reply prior (sum (MatchText.metrics reply).2.1 prior)
    ∀ leaf ∈ treeScalars 8 false (report call), Fits leaf := by
  have upper := (MatchJSON.elapsed_monotone (MatchText.metrics reply).2.1 _ _).2 older
  rw [MatchText.elapsed_metrics] at upper
  exact every_draft_scalar_fits _ typed rfl (upper.trans_lt final)

/-- The previous/current pair on each of the two actual u128 Display
    calls fits. The initial Rust report enters serialization with render=0. -/
theorem patch_casts_fit (reply : Reply)
    (final : MatchCLI.FitsTime (.result reply)) :
    let phases := (MatchText.metrics reply).2.1
    let render := (MatchText.metrics reply).2.2
    (BitVec.ofNat 128 0).toNat = 0 ∧ (BitVec.ofNat 128 render).toNat = render ∧
      (BitVec.ofNat 128 (sum phases 0)).toNat = sum phases 0 ∧
      (BitVec.ofNat 128 (sum phases render)).toNat = sum phases render := by
  have h : sum (MatchText.metrics reply).2.1 (MatchText.metrics reply).2.2 < 2^128 := by
    rwa [MatchText.elapsed_metrics]
  have older : sum (MatchText.metrics reply).2.1 0 ≤
      sum (MatchText.metrics reply).2.1 (MatchText.metrics reply).2.2 :=
    (MatchJSON.elapsed_monotone _ _ _).2 (Nat.zero_le _)
  have render : (MatchText.metrics reply).2.2 < 2^128 := by
    unfold sum at h
    omega
  exact ⟨rfl, Nat.mod_eq_of_lt render,
    Nat.mod_eq_of_lt (older.trans_lt h), Nat.mod_eq_of_lt h⟩

inductive WordLeaf where
  | flag : Bool → WordLeaf
  | count : UInt64 → WordLeaf
  | timing : BitVec 128 → WordLeaf

def typedLeaf : Leaf → WordLeaf
  | .flag b => .flag b
  | .count n => .count (UInt64.ofNat n)
  | .timing n => .timing (BitVec.ofNat 128 n)

def forgetWidth : WordLeaf → Leaf
  | .flag b => .flag b
  | .count word => .count word.toNat
  | .timing word => .timing word.toNat

theorem fits_iff_lossless (leaf : Leaf) : Fits leaf ↔ forgetWidth (typedLeaf leaf) = leaf := by
  cases leaf with
  | flag => simp [Fits, typedLeaf, forgetWidth]
  | count n =>
    change n < 2^64 ↔ Leaf.count (n % 2^64) = Leaf.count n
    constructor
    · intro h
      rw [Nat.mod_eq_of_lt h]
    · intro same
      exact Leaf.count.inj same ▸ Nat.mod_lt n (by decide)
  | timing n =>
    change n < 2^128 ↔ Leaf.timing (n % 2^128) = Leaf.timing n
    constructor
    · intro h
      rw [Nat.mod_eq_of_lt h]
    · intro same
      exact Leaf.timing.inj same ▸ Nat.mod_lt n (by decide)

theorem width_roundtrip (call : SerdeInvocation) (typed : MachineReport call.reply)
    (total : call.previousTotal = sum (MatchText.metrics call.reply).2.1 call.previousRendering)
    (initial : call.previousTotal < 2^128) :
    ((treeScalars 8 false (report call)).map typedLeaf).map forgetWidth =
      treeScalars 8 false (report call) := by
  rw [List.map_map]
  calc
    List.map (forgetWidth ∘ typedLeaf) (treeScalars 8 false (report call)) =
        List.map id (treeScalars 8 false (report call)) :=
      List.map_congr_left (fun leaf member =>
        (fits_iff_lossless leaf).1 (every_draft_scalar_fits call typed total initial leaf member))
    _ = _ := List.map_id _

theorem stale_overflow_reaches_numeric_draft (backend : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : Reply) :
    let call := capturedSerde backend mode reply (2^128) (sum (MatchText.metrics reply).2.1 (2^128))
    ∃ leaf ∈ treeScalars 8 false (report call), ¬ Fits leaf := by
  dsimp only
  rw [tree_report_scalars]
  refine ⟨Leaf.timing (2^128), ?_, ?_⟩
  · simp [projectedScalars, draftTimeValues, capturedSerde]
  · change ¬2^128 < 2^128
    exact Nat.lt_irrefl _

end RegexRel.MatchRelA4NumericWidths
