import RegexRel.OneReader.GroupSccNextAltModel

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed Sequence nextChar stopsConcat)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- Unlike the old theorem about forget, this stability property retains
the entire ParserSites.Fault, including report fields and advice. -/
def SiteFuelStable (input : String) (offset fuel : Nat)
    (phase : Nat → Nat → ParserSites.Result α) : Prop :=
  ∀ pos other, pos ≤ input.toList.length →
    6*(input.toList.length-pos)+offset ≤ fuel →
    6*(input.toList.length-pos)+offset ≤ other →
    phase fuel pos = phase other pos

theorem nextChar_room (input : String) {pos : Nat} {ch : Char} (read : nextChar input pos = some ch) :
    pos+1 ≤ input.toList.length := by
  obtain ⟨e,look,_⟩ := Option.map_eq_some_iff.mp read
  exact Nat.succ_le_of_lt (bump_success input pos e look).2.1

/-- All four independent model phases at arbitrary cursors stabilize
after enough fuel, retaining both successful ASTs and complete diagnostics.
This is needed to choose one concrete interpreter budget for all adequate
mathematical fuel levels in the recursive SCC. -/
theorem siteLayer_stable (policy : Policy) (input : String) (fuel : Nat) :
    SiteFuelStable input 1 fuel (fun n => (ParserSites.layer policy input n).leaf) ∧
    SiteFuelStable input 2 fuel (fun n => (ParserSites.layer policy input n).cat) ∧
    SiteFuelStable input 2 fuel (fun n => (ParserSites.layer policy input n).branches) ∧
    SiteFuelStable input 3 fuel (fun n => (ParserSites.layer policy input n).alt) := by
  induction fuel with
  | zero =>
    refine ⟨?_,?_,?_,?_⟩ <;> (intro pos other inside here there; omega)
  | succ n ih =>
    obtain ⟨atomStays,catStays,tailStays,altStays⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · intro pos other inside here there
      cases other with
      | zero => omega
      | succ m =>
        change ParserSites.atomStep policy input (ParserSites.layer policy input n).alt pos =
          ParserSites.atomStep policy input (ParserSites.layer policy input m).alt pos
        unfold ParserSites.atomStep
        split
        · rfl
        next opening =>
          have room := nextChar_room input opening
          have same := altStays (pos+1) m room (by omega) (by omega)
          simp [ParserSites.groupAt,same]
        · rfl
    · intro pos other inside here there
      cases other with
      | zero => omega
      | succ m =>
        simp only [catLayer_succ]
        split
        · rfl
        · have same := atomStays pos m inside (by omega) (by omega)
          have sameRepeat : layerRepeat policy input n pos = layerRepeat policy input m pos := by
            simp [layerRepeat,same]
          rw [←sameRepeat]
          cases one : layerRepeat policy input n pos with
          | error f => rfl
          | ok pair =>
            rcases pair with ⟨body,next⟩
            obtain ⟨advance,safe,_⟩ := layerRepeat_progress policy input n pos body next one
            have tail := catStays next m safe (by omega) (by omega)
            simp [bind,Except.bind,tail]
    · intro pos other inside here there
      cases other with
      | zero => omega
      | succ m =>
        simp only [branchLayer_succ]
        split
        next bar =>
          have room := nextChar_room input bar
          have same : (ParserSites.layer policy input n).cat (pos+1) = (ParserSites.layer policy input m).cat (pos+1) := catStays (pos+1) m room (by omega) (by omega)
          rw [←same]
          cases first : (ParserSites.layer policy input n).cat (pos+1) with
          | error f => rfl
          | ok seq =>
            obtain ⟨advance,safe,_⟩ := catLayer_progress policy input n (pos+1) seq room first
            have tail : (ParserSites.layer policy input n).branches seq.next = (ParserSites.layer policy input m).branches seq.next := tailStays seq.next m safe (by omega) (by omega)
            simp [bind,Except.bind,tail]
        · rfl
    · intro pos other inside here there
      cases other with
      | zero => omega
      | succ m =>
        simp only [altLayer_succ]
        have same : (ParserSites.layer policy input n).cat pos = (ParserSites.layer policy input m).cat pos := catStays pos m inside (by omega) (by omega)
        rw [←same]
        cases first : (ParserSites.layer policy input n).cat pos with
        | error f => rfl
        | ok seq =>
          obtain ⟨advance,safe,_⟩ := catLayer_progress policy input n pos seq inside first
          have tail : (ParserSites.layer policy input n).branches seq.next = (ParserSites.layer policy input m).branches seq.next := tailStays seq.next m safe (by omega) (by omega)
          simp [bind,Except.bind,tail]

theorem siteRepeat_stable (policy : Policy) (input : String) (fuel pos other : Nat)
    (inside : pos ≤ input.toList.length)
    (here : 6*(input.toList.length-pos)+1 ≤ fuel) (there : 6*(input.toList.length-pos)+1 ≤ other) :
    layerRepeat policy input fuel pos = layerRepeat policy input other pos := by
  have same := (siteLayer_stable policy input fuel).1 pos other inside here there
  simp [layerRepeat,same]

end RegexRel.OneReader.ParserGroup
