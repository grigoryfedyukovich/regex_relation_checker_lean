module

public import RegexRel.SourceMatch.Trust.NativeCoexistSort14
public import RegexRel.SourceMatch.Trust.NativeAlphabetCost14

/-! Alphabet creation reserves two disjoint suffix vectors. Even the
intermediate copy preceding a refused normalization has a lower fence. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointDomain14

open NativeCoexist14 (Keeps Lower)
open NativeCoexistFrames14 (publish_keeps normalize)
open NativeCoexistRange14 (reserved)
open NativeDomainOwners14 (State reserve_spec)
open NativeDotDomain14 (layout destIndex)
open NativeSuffix14 (header data)
open NativeLoan14 (Place)

variable {lo index : Nat} {s out : State} {d : Place} {mode : Alphabet}

theorem copy (lower : Lower lo s.owners) (above : lo ≤ header index)
    (ran : NativeAlphabetCost14.copy s mode index = some (out,d)) :
    Keeps lo s.bytes out.bytes ∧ Lower lo out.owners := by
  unfold NativeAlphabetCost14.copy at ran
  obtain ⟨⟨p,t⟩,alloc,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨items,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨bytes,wrote,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have payload : lo ≤ data index := by unfold data; omega
  have low := reserved lower above (fun _ => payload) alloc
  obtain ⟨unchanged,_,reg,_⟩ := reserve_spec alloc
  obtain ⟨head,body⟩ := low _ _ reg
  have kept := publish_keeps head body wrote
  rw [unchanged] at kept
  exact ⟨kept,low⟩

theorem finish {source : Place} (lower : Lower lo s.owners) (above : lo ≤ header index)
    (ran : NativeAlphabetCost14.finish s source mode index = some (out,d)) :
    Keeps lo s.bytes out.bytes ∧ Lower lo out.owners := by
  unfold NativeAlphabetCost14.finish at ran
  obtain ⟨⟨p,t⟩,alloc,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨bytes,m⟩,built,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have head : lo ≤ header (destIndex mode index) := by
    unfold header at *
    unfold destIndex
    omega
  have payload : lo ≤ data (destIndex mode index) := by unfold data; omega
  have low := reserved lower head (fun _ => payload) alloc
  obtain ⟨kept,final⟩ := normalize low built
  rw [(reserve_spec alloc).1] at kept
  exact ⟨kept,final⟩

theorem staged {scratch : State} {src : Place}
    (lower : Lower lo s.owners) (above : lo ≤ header index)
    (steps : NativeAlphabetCost14.Staged s out mode index d scratch src) :
    Keeps lo s.bytes out.bytes ∧ Lower lo out.owners := by
  obtain ⟨one,first⟩ := copy lower above steps.copied
  obtain ⟨two,second⟩ := finish first above steps.finished
  exact ⟨one.trans two,second⟩

theorem make (lower : Lower lo s.owners) (above : lo ≤ header index)
    (ran : NativeDomainOwners14.make s (layout mode index) mode none = some (out,d)) :
    Keeps lo s.bytes out.bytes ∧ Lower lo out.owners := by
  obtain ⟨_,_,steps⟩ := NativeAlphabetCost14.staged ran
  exact staged lower above steps

end RegexRel.SourceMatch.Trust.NativeJointDomain14
