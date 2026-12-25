module

public import RegexRel.SourceRelation.Checked.ReachRows11
public import RegexRel.SourceRelation.Checked.ReachProjection11

/-! Kernel checks of the recorded edges in small groups. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Reach11

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem publicChecked0 : publicRows0.all (validRow false) = true := by decide +kernel
private theorem publicChecked1 : publicRows1.all (validRow false) = true := by decide +kernel
private theorem publicChecked2 : publicRows2.all (validRow false) = true := by decide +kernel
private theorem publicChecked3 : publicRows3.all (validRow false) = true := by decide +kernel
private theorem publicChecked4 : publicRows4.all (validRow false) = true := by decide +kernel
private theorem publicChecked5 : publicRows5.all (validRow false) = true := by decide +kernel
private theorem publicChecked6 : publicRows6.all (validRow false) = true := by decide +kernel
private theorem publicChecked7 : publicRows7.all (validRow false) = true := by decide +kernel
private theorem publicChecked8 : publicRows8.all (validRow false) = true := by decide +kernel
private theorem publicChecked9 : publicRows9.all (validRow false) = true := by decide +kernel
private theorem publicChecked10 : publicRows10.all (validRow false) = true := by decide +kernel
private theorem publicChecked11 : publicRows11.all (validRow false) = true := by decide +kernel
private theorem publicChecked12 : publicRows12.all (validRow false) = true := by decide +kernel
private theorem publicChecked13 : publicRows13.all (validRow false) = true := by decide +kernel
private theorem publicChecked14 : publicRows14.all (validRow false) = true := by decide +kernel
private theorem publicChecked15 : publicRows15.all (validRow false) = true := by decide +kernel
private theorem publicChecked16 : publicRows16.all (validRow false) = true := by decide +kernel
private theorem publicChecked17 : publicRows17.all (validRow false) = true := by decide +kernel
private theorem publicChecked18 : publicRows18.all (validRow false) = true := by decide +kernel
private theorem publicChecked19 : publicRows19.all (validRow false) = true := by decide +kernel
private theorem publicChecked20 : publicRows20.all (validRow false) = true := by decide +kernel
private theorem publicChecked21 : publicRows21.all (validRow false) = true := by decide +kernel
private theorem publicChecked22 : publicRows22.all (validRow false) = true := by decide +kernel
private theorem publicChecked23 : publicRows23.all (validRow false) = true := by decide +kernel
private theorem publicChecked24 : publicRows24.all (validRow false) = true := by decide +kernel
private theorem publicChecked25 : publicRows25.all (validRow false) = true := by decide +kernel
private theorem publicChecked26 : publicRows26.all (validRow false) = true := by decide +kernel
private theorem publicChecked27 : publicRows27.all (validRow false) = true := by decide +kernel
private theorem publicChecked28 : publicRows28.all (validRow false) = true := by decide +kernel
private theorem publicChecked29 : publicRows29.all (validRow false) = true := by decide +kernel
private theorem publicChecked30 : publicRows30.all (validRow false) = true := by decide +kernel
private theorem publicChecked31 : publicRows31.all (validRow false) = true := by decide +kernel
private theorem publicChecked32 : publicRows32.all (validRow false) = true := by decide +kernel
private theorem publicChecked33 : publicRows33.all (validRow false) = true := by decide +kernel
private theorem publicChecked34 : publicRows34.all (validRow false) = true := by decide +kernel
private theorem publicChecked35 : publicRows35.all (validRow false) = true := by decide +kernel
private theorem publicChecked36 : publicRows36.all (validRow false) = true := by decide +kernel
private theorem publicChecked37 : publicRows37.all (validRow false) = true := by decide +kernel
private theorem publicChecked38 : publicRows38.all (validRow false) = true := by decide +kernel
private theorem publicChecked39 : publicRows39.all (validRow false) = true := by decide +kernel
private theorem publicChecked40 : publicRows40.all (validRow false) = true := by decide +kernel
private theorem publicChecked41 : publicRows41.all (validRow false) = true := by decide +kernel
private theorem publicChecked42 : publicRows42.all (validRow false) = true := by decide +kernel
private theorem publicChecked43 : publicRows43.all (validRow false) = true := by decide +kernel
private theorem publicChecked44 : publicRows44.all (validRow false) = true := by decide +kernel
private theorem publicChecked45 : publicRows45.all (validRow false) = true := by decide +kernel
private theorem publicChecked46 : publicRows46.all (validRow false) = true := by decide +kernel
private theorem publicChecked47 : publicRows47.all (validRow false) = true := by decide +kernel
private theorem publicChecked48 : publicRows48.all (validRow false) = true := by decide +kernel
private theorem publicChecked49 : publicRows49.all (validRow false) = true := by decide +kernel
private theorem publicChecked50 : publicRows50.all (validRow false) = true := by decide +kernel
private theorem publicChecked51 : publicRows51.all (validRow false) = true := by decide +kernel
private theorem publicChecked52 : publicRows52.all (validRow false) = true := by decide +kernel
private theorem publicChecked53 : publicRows53.all (validRow false) = true := by decide +kernel
private theorem publicChecked54 : publicRows54.all (validRow false) = true := by decide +kernel
private theorem publicChecked55 : publicRows55.all (validRow false) = true := by decide +kernel
private theorem publicChecked56 : publicRows56.all (validRow false) = true := by decide +kernel

theorem public_checked : publicGroups.all (fun group => group.all (validRow false)) = true := by
  simp only [publicGroups, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact ⟨publicChecked0, publicChecked1, publicChecked2, publicChecked3, publicChecked4, publicChecked5, publicChecked6, publicChecked7, publicChecked8, publicChecked9, publicChecked10, publicChecked11, publicChecked12, publicChecked13, publicChecked14, publicChecked15, publicChecked16, publicChecked17, publicChecked18, publicChecked19, publicChecked20, publicChecked21, publicChecked22, publicChecked23, publicChecked24, publicChecked25, publicChecked26, publicChecked27, publicChecked28, publicChecked29, publicChecked30, publicChecked31, publicChecked32, publicChecked33, publicChecked34, publicChecked35, publicChecked36, publicChecked37, publicChecked38, publicChecked39, publicChecked40, publicChecked41, publicChecked42, publicChecked43, publicChecked44, publicChecked45, publicChecked46, publicChecked47, publicChecked48, publicChecked49, publicChecked50, publicChecked51, publicChecked52, publicChecked53, publicChecked54, publicChecked55, publicChecked56⟩

/-- Compare the expected edge row against the library projection when the
body and receiver are shared by both callers. -/
private def sameLibraryRow (row : Row) : Option Row :=
  publicGroups.flatten.find? (·.first == row.first)

private def reusable (row : Row) : Bool :=
  !cliAddresses.contains row.first && !wrappedCallers.contains row.first &&
    (forwardBlocks.lookup row.first).isNone &&
    (sameLibraryRow row).any (fun original => original.targets == row.targets)

private theorem shared_row {row : Row} (ok : reusable row = true) :
    validRow true row = true := by
  simp only [reusable, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    Option.any_eq_true] at ok
  obtain ⟨⟨⟨libraryAddress, receiver⟩, uncut⟩, old, found, edges⟩ := ok
  have sameFirst : old.first = row.first :=
    beq_iff_eq.mp (List.find?_some (p := fun candidate : Row => candidate.first == row.first) found)
  have sameTargets : old.targets = row.targets := beq_iff_eq.mp edges
  have shape : { old with parent := row.parent } = row := by
    cases old
    cases row
    simp_all
  have oldMem := List.mem_of_find?_eq_some found
  obtain ⟨group, groupMem, rowMem⟩ := List.mem_flatten.mp oldMem
  have checked := List.all_eq_true.mp (List.all_eq_true.mp public_checked group groupMem) old rowMem
  rw [← shape, validRow_reuse old row.parent _ _ _]
  · exact checked
  · simpa only [sameFirst] using libraryAddress
  · simpa only [sameFirst] using receiver
  · simpa only [sameFirst] using uncut

private def verifyCliRow (row : Row) : Bool :=
  reusable row || validRow true row

private theorem cliChecked0 : cliRows0.all verifyCliRow = true := by decide +kernel
private theorem cliChecked1 : cliRows1.all verifyCliRow = true := by decide +kernel
private theorem cliChecked2 : cliRows2.all verifyCliRow = true := by decide +kernel
private theorem cliChecked3 : cliRows3.all verifyCliRow = true := by decide +kernel
private theorem cliChecked4 : cliRows4.all verifyCliRow = true := by decide +kernel
private theorem cliChecked5 : cliRows5.all verifyCliRow = true := by decide +kernel
private theorem cliChecked6 : cliRows6.all verifyCliRow = true := by decide +kernel
private theorem cliChecked7 : cliRows7.all verifyCliRow = true := by decide +kernel
private theorem cliChecked8 : cliRows8.all verifyCliRow = true := by decide +kernel
private theorem cliChecked9 : cliRows9.all verifyCliRow = true := by decide +kernel
private theorem cliChecked10 : cliRows10.all verifyCliRow = true := by decide +kernel
private theorem cliChecked11 : cliRows11.all verifyCliRow = true := by decide +kernel
private theorem cliChecked12 : cliRows12.all verifyCliRow = true := by decide +kernel
private theorem cliChecked13 : cliRows13.all verifyCliRow = true := by decide +kernel
private theorem cliChecked14 : cliRows14.all verifyCliRow = true := by decide +kernel
private theorem cliChecked15 : cliRows15.all verifyCliRow = true := by decide +kernel
private theorem cliChecked16 : cliRows16.all verifyCliRow = true := by decide +kernel
private theorem cliChecked17 : cliRows17.all verifyCliRow = true := by decide +kernel
private theorem cliChecked18 : cliRows18.all verifyCliRow = true := by decide +kernel
private theorem cliChecked19 : cliRows19.all verifyCliRow = true := by decide +kernel
private theorem cliChecked20 : cliRows20.all verifyCliRow = true := by decide +kernel
private theorem cliChecked21 : cliRows21.all verifyCliRow = true := by decide +kernel
private theorem cliChecked22 : cliRows22.all verifyCliRow = true := by decide +kernel
private theorem cliChecked23 : cliRows23.all verifyCliRow = true := by decide +kernel
private theorem cliChecked24 : cliRows24.all verifyCliRow = true := by decide +kernel
private theorem cliChecked25 : cliRows25.all verifyCliRow = true := by decide +kernel
private theorem cliChecked26 : cliRows26.all verifyCliRow = true := by decide +kernel
private theorem cliChecked27 : cliRows27.all verifyCliRow = true := by decide +kernel
private theorem cliChecked28 : cliRows28.all verifyCliRow = true := by decide +kernel
private theorem cliChecked29 : cliRows29.all verifyCliRow = true := by decide +kernel
private theorem cliChecked30 : cliRows30.all verifyCliRow = true := by decide +kernel
private theorem cliChecked31 : cliRows31.all verifyCliRow = true := by decide +kernel
private theorem cliChecked32 : cliRows32.all verifyCliRow = true := by decide +kernel
private theorem cliChecked33 : cliRows33.all verifyCliRow = true := by decide +kernel
private theorem cliChecked34 : cliRows34.all verifyCliRow = true := by decide +kernel
private theorem cliChecked35 : cliRows35.all verifyCliRow = true := by decide +kernel
private theorem cliChecked36 : cliRows36.all verifyCliRow = true := by decide +kernel
private theorem cliChecked37 : cliRows37.all verifyCliRow = true := by decide +kernel
private theorem cliChecked38 : cliRows38.all verifyCliRow = true := by decide +kernel
private theorem cliChecked39 : cliRows39.all verifyCliRow = true := by decide +kernel
private theorem cliChecked40 : cliRows40.all verifyCliRow = true := by decide +kernel
private theorem cliChecked41 : cliRows41.all verifyCliRow = true := by decide +kernel
private theorem cliChecked42 : cliRows42.all verifyCliRow = true := by decide +kernel
private theorem cliChecked43 : cliRows43.all verifyCliRow = true := by decide +kernel
private theorem cliChecked44 : cliRows44.all verifyCliRow = true := by decide +kernel
private theorem cliChecked45 : cliRows45.all verifyCliRow = true := by decide +kernel
private theorem cliChecked46 : cliRows46.all verifyCliRow = true := by decide +kernel
private theorem cliChecked47 : cliRows47.all verifyCliRow = true := by decide +kernel
private theorem cliChecked48 : cliRows48.all verifyCliRow = true := by decide +kernel
private theorem cliChecked49 : cliRows49.all verifyCliRow = true := by decide +kernel
private theorem cliChecked50 : cliRows50.all verifyCliRow = true := by decide +kernel
private theorem cliChecked51 : cliRows51.all verifyCliRow = true := by decide +kernel
private theorem cliChecked52 : cliRows52.all verifyCliRow = true := by decide +kernel
private theorem cliChecked53 : cliRows53.all verifyCliRow = true := by decide +kernel
private theorem cliChecked54 : cliRows54.all verifyCliRow = true := by decide +kernel
private theorem cliChecked55 : cliRows55.all verifyCliRow = true := by decide +kernel
private theorem cliChecked56 : cliRows56.all verifyCliRow = true := by decide +kernel
private theorem cliChecked57 : cliRows57.all verifyCliRow = true := by decide +kernel
private theorem cliChecked58 : cliRows58.all verifyCliRow = true := by decide +kernel
private theorem cliChecked59 : cliRows59.all verifyCliRow = true := by decide +kernel

theorem cli_checked : cliGroups.all (fun group => group.all (validRow true)) = true := by
  have checked : cliGroups.all (fun group => group.all verifyCliRow) = true := by
    simp only [cliGroups, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    exact ⟨cliChecked0, cliChecked1, cliChecked2, cliChecked3, cliChecked4, cliChecked5, cliChecked6, cliChecked7, cliChecked8, cliChecked9, cliChecked10, cliChecked11, cliChecked12, cliChecked13, cliChecked14, cliChecked15, cliChecked16, cliChecked17, cliChecked18, cliChecked19, cliChecked20, cliChecked21, cliChecked22, cliChecked23, cliChecked24, cliChecked25, cliChecked26, cliChecked27, cliChecked28, cliChecked29, cliChecked30, cliChecked31, cliChecked32, cliChecked33, cliChecked34, cliChecked35, cliChecked36, cliChecked37, cliChecked38, cliChecked39, cliChecked40, cliChecked41, cliChecked42, cliChecked43, cliChecked44, cliChecked45, cliChecked46, cliChecked47, cliChecked48, cliChecked49, cliChecked50, cliChecked51, cliChecked52, cliChecked53, cliChecked54, cliChecked55, cliChecked56, cliChecked57, cliChecked58, cliChecked59⟩
  apply List.all_eq_true.mpr
  intro group groupMem
  apply List.all_eq_true.mpr
  intro row rowMem
  have check := List.all_eq_true.mp (List.all_eq_true.mp checked group groupMem) row rowMem
  simp only [verifyCliRow, Bool.or_eq_true] at check
  rcases check with shared | fresh
  · exact shared_row shared
  · exact fresh

end RegexRel.SourceRelation.Checked.Reach11
