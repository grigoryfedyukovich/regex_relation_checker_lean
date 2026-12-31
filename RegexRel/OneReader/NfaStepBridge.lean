import RegexRel.OneReader.NfaStep
import RegexRel.OneReader.CharSets

/-! Link each label test to the pinned membership body. The epsilon-closure
boundary uses the bounded NFA model. -/
namespace RegexRel.OneReader.NfaStepBridge

private def decodeInterval : Val → Option Interval
  | .node "Interval" [.nat lo, .nat hi] => some ⟨lo, hi⟩
  | _ => none

private theorem decode_intervals (xs : List Interval) :
    (xs.map CharSets.interval).mapM decodeInterval = some xs := by
  induction xs with
  | nil => rfl
  | cons i tail ih => simp [List.mapM_cons, CharSets.interval, decodeInterval, ih]

private def scratch : Store := fun _ => .node "()" []

def contains (image : Array String) (value : Val) (c : Char) : Option Bool := do
  let .node "CharSet" [.node "slice" intervals] := value | none
  let xs ← intervals.mapM decodeInterval
  let .bool hit ← CharSets.runContains image scratch xs c | none
  return hit

theorem contains_packed {image : Array String} (ok : CharSets.checkContains image = true)
    (xs : List Interval) (c : Char) (fit : xs.length < 2 ^ 64) :
    contains image (NfaStep.packedLabel xs) c = some (RustIntervals.test xs (RustDebugChar.ofChar c)) := by
  have decoded := decode_intervals xs
  change (xs.map (fun i => Val.node "Interval" [.nat i.lo, .nat i.hi])).mapM decodeInterval = some xs at decoded
  simp [contains, NfaStep.packedLabel, decoded, CharSets.contains_exact image scratch xs c ok fit]

theorem checked_step {image : Array String} (stepChecked : NfaStep.check image = true)
    (containsChecked : CharSets.checkContains image = true) (g : RustNfaArena.Nfa)
    (slots : Nat) (c : Char)
    (intervalFits : ∀ row ∈ g.states, ∀ edge ∈ row.transitions, edge.label.val.length < 2 ^ 64)
    (ids result : List Nat) (modeled : RustNfaStep.step g slots ids (RustDebugChar.ofChar c) = some result)
    (s : Store) :
    ∃ n work, RustNfaStep.collectRows g slots (RustDebugChar.ofChar c) ids
        (RustNfaClosure.initial g.states.length) = some work ∧
      ∀ more, NfaStep.runChecked image g slots c ids (contains image)
        (RustNfaSubset.closureSubset g slots) s (n + more) =
          some (NfaMatches.encoded result, .released, NfaStep.releases s ++ [NfaStep.packedMarks work.marks]) := by
  apply NfaStep.checked_returns stepChecked g slots c (contains image) _ ids result modeled s
  intro row stateIn edge edgeIn
  exact contains_packed containsChecked edge.label.val c (intervalFits row stateIn edge edgeIn)

private theorem admitted_label_fits (label : RustAstAdapter.CheckedSet)
    (admitted : RustNfaArena.labelAdmitted label = true) : label.val.length < 2 ^ 64 := by
  let starts := label.val.map Interval.lo
  have order : starts.Pairwise (· < ·) := by
    change (label.val.map Interval.lo).Pairwise (· < ·)
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem (p := label.property.2)
    intro first later found _ separated
    exact Nat.lt_of_le_of_lt (label.property.1 first found) separated
  have distinct : starts.Nodup := List.Pairwise.imp Nat.ne_of_lt order
  have inRange : starts.toFinset ⊆ Finset.range (0x110000 : Nat) := by
    intro key found
    obtain ⟨interval, intervalIn, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp found)
    have cap : interval.hi ≤ 0x10FFFF :=
      of_decide_eq_true ((List.all_eq_true.mp admitted) interval intervalIn)
    exact Finset.mem_range.mpr (by have low := label.property.1 interval intervalIn; omega)
  have card := Finset.card_le_card inRange
  rw [List.toFinset_card_of_nodup distinct, Finset.card_range] at card
  have count : starts.length = label.val.length := by simp [starts]
  have bound : label.val.length ≤ 1114112 := count ▸ card
  exact Nat.lt_of_le_of_lt bound (by decide)

/-- The label bound follows from normalized, admitted Unicode intervals. -/
theorem contains_of_well_formed {image : Array String} (ok : CharSets.checkContains image = true)
    {resources : RustNfaArena.Resources} {g : RustNfaArena.Nfa}
    (valid : RustNfaArena.NfaWF resources g) (c : Char) :
    ∀ row ∈ g.states, ∀ e ∈ row.transitions, contains image (NfaStep.packedLabel e.label.val) c =
      some (RustNfaStep.labelMatches (RustDebugChar.ofChar c) e) := by
  intro row rowIn edge edgeIn
  exact contains_packed ok edge.label.val c (admitted_label_fits edge.label (valid.labels row rowIn edge edgeIn))

theorem checked_value {image : Array String} (stepChecked : NfaStep.check image = true)
    (containsChecked : CharSets.checkContains image = true) {resources : RustNfaArena.Resources}
    {g : RustNfaArena.Nfa} (valid : RustNfaArena.NfaWF resources g) (slots : Nat)
    (room : g.states.length ≤ slots) (c : Char) (ids : List Nat)
    (canonical : RustNfaSubset.Canonical g.states.length ids) (s : Store) :
    (NfaStep.runChecked image g slots c ids (contains image) (RustNfaSubset.closureSubset g slots) s
      (NfaStep.fuel g ids)).map Prod.fst =
      (RustNfaStep.step g slots ids (RustDebugChar.ofChar c)).map NfaMatches.encoded := by
  obtain ⟨result, modeled, _, _⟩ := RustNfaStep.step_semantic valid slots room ids (RustDebugChar.ofChar c) canonical
  have test : ∀ row ∈ g.states, ∀ e ∈ row.transitions, contains image (NfaStep.packedLabel e.label.val) c =
      some (RustNfaStep.labelMatches (RustDebugChar.ofChar c) e) := by
    intro row rowIn edge edgeIn
    exact contains_packed containsChecked edge.label.val c (admitted_label_fits edge.label (valid.labels row rowIn edge edgeIn))
  obtain ⟨_, _, ran⟩ := NfaStep.checked_at_budget stepChecked g slots c (contains image) test ids result modeled s
  have evaluated := ran 0
  simp only [Nat.add_zero] at evaluated
  simp [modeled, evaluated]

end RegexRel.OneReader.NfaStepBridge
