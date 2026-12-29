import RegexRel.OneReader.ClosedImage
import RegexRel.OneReader.ClosedDirectCatalog

namespace RegexRel.OneReader.ClosedImage
open ValueMemory LinkedBodies
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000

def location (start : Nat) := pinLocations.find? fun a => a.first == start

theorem catalog_covered :
    directFrameStarts.all (fun e => (location e.2).isSome) = true := by decide

theorem catalog_name {n : String} (h : n ∈ directFrameStarts.map Prod.fst) :
    ∃ start, directBodyStart n = some start := by
  unfold directBodyStart
  obtain ⟨⟨k,x⟩,mem,rfl⟩ := List.mem_map.mp h
  cases eq : directFrameStarts.find? (fun e => e.1 == (k,x).1) with
  | none =>
    have no := List.find?_eq_none.mp eq (k,x) mem
    simp at no
  | some p => exact ⟨_,rfl⟩

theorem location_of_name {n first} (h : directBodyStart n = some first) :
    ∃ loc, location first = some loc ∧ loc ∈ pinLocations ∧ loc.first = first := by
  have yes := List.all_eq_true.mp catalog_covered _ (directBodyStart_sound h)
  obtain ⟨loc,found⟩ := Option.isSome_iff_exists.mp yes
  have start := List.find?_some found
  exact ⟨loc,found,List.mem_of_find?_eq_some found,by simpa using start⟩

theorem read_first {a img cap} (h : readCapture a img = some cap) : cap.first = a.first := by
  unfold readCapture at h
  simp only [Bind.bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := h
  cases Option.some.inj h
  rfl

theorem load_first {a img b} (h : load a img = some b) : b.capture.first = a.first := by
  simp only [load,Bind.bind,Option.bind_eq_some_iff] at h
  obtain ⟨cap,r,_,_,_,_,h⟩ := h
  cases Option.some.inj h
  exact read_first r

def directBody (pin img : Array String) (name : String) : Option Body := do
  let first ← directBodyStart name
  let loc ← location first
  let b ← load loc pin
  if b.accept img then return b else none

theorem directBody_checked {pin img n b} (found : directBody pin img n = some b) :
    directFrameAllowed n b.capture = true ∧ b.capture.check img = true ∧
    captureLocalLayout b.capture img = some b.locals ∧ typedAuditGate b.capture img b.code = true := by
  simp only [directBody,Bind.bind,Option.bind_eq_some_iff] at found
  obtain ⟨first,h,loc,found,body,loaded,yes⟩ := found
  split at yes
  · rename_i agree
    cases Option.some.inj yes
    obtain ⟨_,whereAt,_,right⟩ := location_of_name h
    cases Option.some.inj (found.symm.trans whereAt)
    refine ⟨?_,Body.accept_checked agree⟩
    unfold directFrameAllowed
    rw [load_first loaded,right]
    exact List.contains_iff_mem.mpr (directBodyStart_sound h)
  · contradiction

theorem available {pin img n} (gate : imageGate pinLocations pin img = true)
    (listed : n ∈ directFrameStarts.map Prod.fst) : ∃ b, directBody pin img n = some b := by
  obtain ⟨first,start⟩ := catalog_name listed
  obtain ⟨loc,found,mem,_⟩ := location_of_name start
  obtain ⟨b,read,_⟩ := checked gate mem
  have accepts := List.all_eq_true.mp gate loc mem
  rw [read] at accepts
  change b.accept img = true at accepts
  exact ⟨b,by simp [directBody,start,found,read,accepts]⟩

end RegexRel.OneReader.ClosedImage
