import RegexRel.OneReader.BuilderRecFuel
import RegexRel.SourceMatch.Trust.ArenaPlan
import RegexRel.SourceMatch.Nesting
import RegexRel.SourceMatch.Size

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderLeaves RustNfaArena RustNfaCompile
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax)
open Decimal (bound)
open SourceMatch
open SourceMatch.Trust
open MatchRelC1NfaResource (layout_capacity_word exact_request_le_ceiling)
open MatchRelC1ReverseSeed (transitionBytes)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem guarded_admitted {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    (ok : Guarded.parse cfg pattern = .ok tree) :
    SourceAdmissible wordMax tree.expr := by
  have raw : Parse.run cfg pattern = .ok tree := by
    rw [Guarded.parse_guarded] at ok
    split at ok
    · contradiction
    · exact ok
  exact (MatchRelG3RawNfa.native_parse_sound cfg pattern tree ((Parse.run_ok ..).mp raw)).1

/-- A tight reserve deduced from the parsed AST and the pre-existing
numeric space gate supplies word fit and the old envelope. It is not an
assumption of physical allocation success. -/
theorem reserve_fit {tree : Parsed} (space : ArenaPlan.space (ArenaPlan.reserve tree) tree = true) :
    WordFit (ArenaPlan.reserve tree) ∧ BuildEnvelope (ArenaPlan.reserve tree) [] tree.expr := by
  obtain ⟨machine,room,layouts⟩ := (ArenaPlan.space_iff ..).mp space
  have countFit := layout_capacity_word (stride := transitionBytes) (by decide) layouts.transitionGrowth
  have edges : (ArenaPlan.reserve tree).edgeSlots < bound := by
    change edgeCost wordMax tree.expr < bound
    have next := exact_request_le_ceiling 4 (edgeCost (ArenaPlan.reserve tree).wordMax tree.expr)
    exact next.trans_lt countFit
  have machineFit : (ArenaPlan.reserve tree).wordMax < bound := by rw [machine]; decide
  have envelope : BuildEnvelope (ArenaPlan.reserve tree) [] tree.expr := by
    simpa [BuildEnvelope,MatchArena.Room,edgeCount] using room
  exact ⟨⟨machineFit,edges⟩,envelope⟩

theorem empty_wf (r : Resources) : ArenaWF r [] := by
  constructor <;> simp [edgeCount]

/-- Read the legacy size-check success as a state-count bound, then carry
the parsed-tree admission and reserve-space facts to the recursive builder.
The edge fit follows from the layout guard, not a supplied graph. -/
theorem preflight {cfg : NativeConfig} {pattern : String} {tree : Parsed} {n : Nat}
    (parsed : Guarded.parse cfg pattern = .ok tree)
    (sized : Size.required tree.expr cfg.cap.toNat = .ok n)
    (space : ArenaPlan.space (ArenaPlan.reserve tree) tree = true) :
    n = (ArenaPlan.reserve tree).stateSlots ∧ n ≤ cfg.cap.toNat ∧
    WordFit (ArenaPlan.reserve tree) ∧
    SourceAdmissible (ArenaPlan.reserve tree).wordMax tree.expr ∧
    BuildEnvelope (ArenaPlan.reserve tree) [] tree.expr := by
  obtain ⟨count,cap⟩ := Size.required_sound sized
  obtain ⟨fit,envelope⟩ := reserve_fit space
  exact ⟨count,cap,fit,guarded_admitted parsed,envelope⟩

theorem reserve_small {tree : Parsed} {cap n : Nat}
    (sized : Size.required tree.expr cap = .ok n) (small : cap ≤ 2^20) :
    ArenaPlan.space (ArenaPlan.reserve tree) tree = true := by
  have basic : ArenaPlan.space (Size.arena cap) tree = true :=
    (ArenaPlan.space_iff ..).mpr ⟨rfl,Size.space sized small⟩
  exact (ArenaPlan.reserve_minimal basic).1

theorem guarded_run_exact {img cfg pattern tree n}
    (gate : repeatGate img = true)
    (parsed : Guarded.parse cfg pattern = .ok tree)
    (sized : Size.required tree.expr cfg.cap.toNat = .ok n)
    (space : ArenaPlan.space (ArenaPlan.reserve tree) tree = true) :
    let r := ArenaPlan.reserve tree
    runFullTree img (bodyFuel tree.expr).1 (bodyFuel tree.expr).2 (plan r.wordMax tree.expr).depth
      (builderVal []) (encodeFull tree.expr) = (fromExpr r tree.expr).map nfaVal := by
  obtain ⟨_,_,fit,admitted,envelope⟩ := preflight parsed sized space
  exact runFuel_accepted gate fit admitted (empty_wf _) envelope

end RegexRel.OneReader.BuilderRecRepeat
