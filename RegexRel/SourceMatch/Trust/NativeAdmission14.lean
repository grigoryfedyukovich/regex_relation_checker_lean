module

public import RegexRel.SourceMatch.Trust.CharsetAny13
public import RegexRel.SourceMatch.Trust.MirIntervalAdmission14

/-! A shared image and a single decoded program for all selected paths.
Each body is selected by its unique Fix 04 signature before checking its
actual blocks. This check covers the two derived clones as well. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeAdmission14

open PublicPin
open MirIntervalAdmission14 (select)
def required : List Body := [
  pin29880,pin30035,pin30293,pin30460,pin30736,pin30663,pin30701,pin28851,
  pin29140,pin29194,pin29407,pin29421,pin29484,pin29550,pin29690,pin29704,
  pin29716,pin29807,pin29936,pin29951,pin30018,pin30805]

def check (rows : List String) (t : Body) : Bool :=
  (select t Fix04.PublicPin.pinBodies).any (·.check rows)

structure Image (rows : List String) where
  program : CharsetAdmission12.Program
  dot : CharsetAny13.Image rows
  matched : required.all (check rows) = true
  bindings : CharsetAdmission12.checkImageBodies rows Fix04.PublicPin.pinBodies = true
  decoded : CharsetAdmission12.decodeBodies Fix04.PublicPin.pinBodies = some program

def load (rows : List String) : Option (Image rows) :=
  if ok : required.all (check rows) = true ∧
      CharsetAdmission12.checkImageBodies rows Fix04.PublicPin.pinBodies = true then
    match decoded : CharsetAdmission12.decodeBodies Fix04.PublicPin.pinBodies with
    | none => none
    | some p => (CharsetAny13.load rows).map fun d => ⟨p,d,ok.1,ok.2,decoded⟩
  else none

theorem Image.bound (im : Image rows) (t : Body) (member : t ∈ required) :
    ∃ b, select t Fix04.PublicPin.pinBodies = some b ∧ Bound b rows := by
  have hit := List.all_eq_true.mp im.matched t member
  unfold check at hit
  cases got : select t Fix04.PublicPin.pinBodies with
  | none => simp [got] at hit
  | some b =>
    simp only [got, Option.any_some] at hit
    exact ⟨b,rfl,Body.check_iff.mp hit⟩

theorem refused {rows t} (member : t ∈ required) (failed : check rows t = false) :
    load rows = none := by
  have no : required.all (check rows) ≠ true := by
    intro all
    exact Bool.false_ne_true (failed.symm.trans (List.all_eq_true.mp all t member))
  simp [load,no]

end RegexRel.SourceMatch.Trust.NativeAdmission14
