module

public import RegexRel.SourceRelation.Checked.PeakPaid
public import RegexRel.SourceRelation.Checked.PeakParserPaid

/-! A funded Match reference passes every reservation and compiler check,
including the numeric guards attached to arena writes. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open RustNfaArena (edgeCount)

variable {files : PublicPin.Files}

private theorem builder_cut_funded {cfg : NativeConfig} {tree : Parsed} {count quota capBytes : Nat}
    {cut : LiveBuild.BuildCut (ArenaPlan.reserve tree)}
    (counted : Size.required tree.expr cfg.cap.toNat = .ok count) (small : cfg.cap.toNat ≤ 2^20)
    (fits : builderCutBytes ⟨Size.arena 0,0,0⟩ cut ≤ capBytes)
    (room : capBytes ≤ quota) (width : capBytes < CompilerRefusal.ceiling) :
    cut.denied (Match42.policy cfg quota) = false := by
  let p := Match42.policy cfg quota
  have same : builderCutBytes p cut = builderCutBytes ⟨Size.arena 0,0,0⟩ cut := by
    cases h : cut.check <;> rfl
  rw [← same] at fits
  have arena := MatchRelC1NfaResource.builder_prefix_wf cut.attempt.after.history.certified
  have space := Size.space (tree := tree) counted small
  have state : cut.attempt.after.arena.length ≤ p.slots.stateSlots :=
    arena.stateSlots.trans space.1.1
  have word : cut.attempt.after.arena.length ≤ p.slots.wordMax := arena.wordBound
  have links : edgeCount cut.attempt.after.arena ≤ p.slots.edgeSlots :=
    arena.edgeSlots.trans space.1.2.2
  change cut.denied p = false
  cases h : cut.check with
  | argument =>
    simp only [builderCutBytes, h] at fits
    have admitted : CompilerRefusal.allowed p.room (cut.attempt.argument p) = true :=
      decide_eq_true ⟨fits.trans room, fits.trans_lt width⟩
    simp [LiveBuild.BuildCut.denied, LiveBuild.BuildCut.reason, h, admitted]
  | stateSlots =>
    simp only [LiveBuild.BuildCut.denied, LiveBuild.BuildCut.reason, h]
    exact decide_eq_false (Nat.not_lt_of_ge state)
  | stateWidth =>
    simp only [LiveBuild.BuildCut.denied, LiveBuild.BuildCut.reason, h]
    exact decide_eq_false (Nat.not_lt_of_ge word)
  | edgeSlots =>
    simp only [LiveBuild.BuildCut.denied, LiveBuild.BuildCut.reason, h]
    exact decide_eq_false (Nat.not_lt_of_ge links)
  | relocation =>
    simp only [builderCutBytes, h] at fits
    have admitted : CompilerRefusal.allowed p.room (cut.attempt.relocation p) = true :=
      decide_eq_true ⟨fits.trans room, fits.trans_lt width⟩
    simp [LiveBuild.BuildCut.denied, LiveBuild.BuildCut.reason, h, admitted]

/-- A quota at least the joint peak satisfies every logical guard on the
admitted Match path. The quota can exceed the machine layout width, since
each request separately fits that width. -/
theorem match_funded (c : Live.Certificate files) (time : Public.Time)
    {cfg : NativeConfig} {text input : String} {tree : Parsed} {count quota : Nat}
    (scope : Scope.Canonical cfg [text,input]) (parsed : Guarded.parse cfg text = .ok tree)
    (counted : Size.required tree.expr cfg.cap.toNat = .ok count)
    (room : matchReserve (text.utf8ByteSize + input.utf8ByteSize) count cfg.cap.toNat ≤ quota) :
    ∀ cut (_visit : cut ∈ Match42.reference c quota time cfg text input),
      Match42.denied cfg (fun _ => quota) quota cut = false := by
  have width := (scope.bytes text (by simp)).trans_lt (show 2^20 < 2^64 by decide)
  have both : text.utf8ByteSize + input.utf8ByteSize ≤ 2 * 2^20 := by
    rw [Nat.two_mul]
    exact Nat.add_le_add (scope.bytes text (by simp)) (scope.bytes input (by simp))
  have stateCap := (Size.required_sound counted).2
  have peakWidth := (matchReserve_width both (stateCap.trans scope.cap.2) scope.cap.2).trans_le
    (show 2^60 ≤ CompilerRefusal.ceiling by decide)
  have parserRoom : frontendBound text.utf8ByteSize ≤ quota :=
    ((frontendBound_mono (Nat.le_add_right text.utf8ByteSize input.utf8ByteSize)).trans (le_max_left _ _)).trans room
  intro cut visit
  have fits := match_reference c quota time scope parsed counted cut visit
  by_cases part : ∃ ev, cut = .prepare ev
  · obtain ⟨ev,rfl⟩ := part
    have seen := match_prepare_reference c time width parsed counted visit
    rcases List.mem_append.mp seen with read | rest
    · obtain ⟨source,found,rfl⟩ := List.mem_map.mp read
      change ParserClassTimeline.denied (fun _ => quota) quota source = false
      exact parser_paid c.parser cfg text width quota parserRoom source found
    · simp only [List.mem_cons] at rest
      rcases rest with rfl | rfl | rfl | build
      · rfl
      · rfl
      · rfl
      · obtain ⟨request,_,rfl⟩ := List.mem_map.mp build
        have localFit : builderCutBytes ⟨Size.arena 0,0,0⟩ request ≤
            matchReserve (text.utf8ByteSize + input.utf8ByteSize) count cfg.cap.toNat :=
          (Nat.le_add_left _ _).trans fits
        exact builder_cut_funded counted scope.cap.2 localFit room peakWidth
  · exact after_paid cfg text cut quota (fun ev equal => part ⟨ev,equal⟩) (fits.trans room)

end RegexRel.SourceRelation.Checked.Peak
