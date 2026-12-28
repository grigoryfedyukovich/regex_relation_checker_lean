module

public import RegexRel.SourceMatch.Trust.NativeClassCompare14

/-! Bound the final two domain buffers and the growing result by the
same suffix used for member updates. Both the path-sensitive and the
length-only reserve estimates are sufficient, never denial oracles. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassReserve14

open NativeClassReplay14 (Caller Ready Image execute plan fits)
open NativeClassScan14 (InputCell)
open NativeClassWalk14 (Returned Physical)
open NativeClassStep14 (Valid)
open NativeClassJournal14 (run Op)
open NativeClassSpace14 (bound ordered)
open NativeFrame14 (Region)
open NativeLoan14 (Place)
open NativeSuffix14 (nextIndex endAddress)
open MatchRelB2MirEndpoint (Address)
open MirBorrow14 (Ref)
open MirPaid14 (Meter)
open MirPaidClassUnion14 (State)

def total : List Op → Nat
  | [] => 0
  | x::xs => x.incoming.length + total xs

def reserve (limit : Nat) (xs : List Op) :=
  bound (limit+32) 0 xs + 216 + 64*total xs

def quick (limit fuel : Nat) :=
  NativeClassBound14.extent (limit+32) 0 fuel + 216 + 64*(fuel*2^32)

theorem sum (xs : List Op) (sizes : ∀ x, ∀ (_mem : x ∈ xs), NativeClassBound14.small x) :
    total xs ≤ xs.length * 2^32 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have h := sizes x (by simp)
    unfold NativeClassBound14.small at h
    have t := ih (fun y hy => sizes y (List.mem_cons_of_mem _ hy))
    rw [total,List.length_cons,Nat.succ_mul]
    omega

theorem high (w : Physical) (v : State) (mode : Alphabet) (clip : Bool) :
    NativeClassDeliver14.mark clip mode v.words (NativeClassGates14.index w mode) ≤
      w.limit + 216 + 64*v.words.length := by
  have a := NativeClassSpace14.padding w.limit
  have b := NativeClassSpace14.padding (NativeDotDomain14.mark mode (nextIndex w.limit))
  have n : NativeDotDomain14.capacity mode ≤ 2 := by cases mode <;> decide
  have u : NativeAlphabetGrowthEntry14.bound clip mode v.words ≤ 2*(v.words.length+1) := by
    unfold NativeAlphabetGrowthEntry14.bound
    rw [ClassPublicationTimeline.domain_length]
    cases mode <;> cases clip <;> simp only [ClassPublicationTimeline.domainSlots,
      NativeGrowingCalls14.upper,Bool.false_eq_true,ite_false,ite_true]
    all_goals by_cases empty : v.words.length = 0 <;> simp [empty]
    omega
  unfold NativeClassDeliver14.mark NativeGrowSuffix14.mark NativeClassGates14.index NativeSuffix14.data
  simp only [NativeDotDomain14.mark,NativeSuffix14.endAddress,NativeSuffix14.data,
    NativeDotDomain14.destIndex,NativeSuffix14.header] at a b ⊢
  omega

theorem series (im : NativeClassRange14.Image raw manifest) (m : Meter) (cursor owner : Nat)
    {cap : Nat} {f : Region} {kept : List Place} {w out : Physical}
    {v after : State} {xs : List Op}
    (good : Valid cap f kept w v) (order : ordered xs)
    (space : bound w.limit v.words.length xs < 2^63)
    (normal : (run m cursor cap f kept xs w).output = .ok (some out))
    (rd : NativeClassCost14.physical out.heap.bytes out.heap.owners out.owner = some after) :
    out.limit ≤ bound w.limit v.words.length xs ∧ after.words.length ≤ v.words.length + total xs := by
  induction xs generalizing w v owner with
  | nil =>
    cases normal
    cases Option.some.inj (good.read.symm.trans rd)
    simp [bound,total]
  | cons x xs ih =>
    have room := NativeClassSpace14.room (old := v) m space
    have orderedX := order x (by simp)
    by_cases yes : x.cost v ≤ m.bytes
    · obtain ⟨next,t,native,step,_,valid,limit,_,_⟩ :=
        NativeClassStep14.succeeds im cursor (owner+16) good orderedX room yes
      have length := NativeClassSpace14.length (code := im.code) (old := v) (x := x) room.size step
      have tailSpace := NativeClassSpace14.rest (old := v)
        (next := MirPaidClassUnion14.after x.item v x.incoming t) space length
      rw [← limit] at tailSpace
      rw [run,native] at normal
      change (run m cursor cap f kept xs next).output = .ok (some out) at normal
      obtain ⟨mark,count⟩ := ih (owner+19) valid (fun y h => order y (List.mem_cons_of_mem _ h))
        tailSpace normal
      rw [limit] at mark
      rw [bound,total]
      exact ⟨mark.trans (NativeClassSpace14.mono (NativeClassSpace14.after _ _ _) length xs),by omega⟩
    · obtain ⟨denied,_⟩ := NativeClassStep14.denied im cursor (owner+16) good orderedX room
        (Nat.lt_of_not_ge yes)
      rw [run,denied] at normal
      contradiction

variable (im : Image raw manifest) (a : Address) (r : Ref) (start fuel owner : Nat)
  (seen : Bool) (cell : InputCell) (m : Meter) (c : Caller)

def room := reserve c.limit (plan im a r start fuel owner seen cell).ops < 2^63

theorem sufficient (space : quick c.limit fuel < 2^63) :
    room im a r start fuel owner seen cell c := by
  obtain ⟨num,sizes⟩ := NativeClassBound14.scanned im.parser im.sets.norm.classes.sh.esc.cls im.esc
    im.sets a r start fuel owner seen cell
  have first := NativeClassBound14.reserve (c.limit+32) 0 _ _ num sizes
  have second := sum _ sizes
  unfold room reserve plan
  unfold quick at space
  omega

theorem fit (space : room im a r start fuel owner seen cell c) :
    fits im a r start fuel owner seen cell c := by
  unfold room reserve at space
  unfold fits
  omega

theorem publication (ready : Ready c) (space : room im a r start fuel owner seen cell c)
    {out : Returned} {v : State}
    (success : (execute im a r start fuel owner seen cell m c).output = .ok (some out))
    (rd : NativeClassCost14.physical out.machine.heap.bytes out.machine.heap.owners out.machine.owner = some v)
    (mode : Alphabet) (clip : Bool) :
    NativeClassGates14.enough out.machine v mode clip := by
  have space' := fit im a r start fuel owner seen cell c space
  obtain ⟨order,_⟩ := NativeClassWalk14.factor im.parser im.sets.norm.classes.sh.esc.cls
    im.esc a r start im.sets m im.native.member.code.program fuel owner seen ⟨[],0⟩ cell
  obtain ⟨boot,ran,entered,agreement⟩ := NativeClassSeries14.enter (u := c.u) im.native m start owner
    ready.frame ready.slots ready.heap ready.fence order space'
  rw [execute,ran] at success
  dsimp only at success
  rw [NativeClassWalk14.interleave] at success
  rcases agreement with ⟨paid,w,state,done⟩ | ⟨_,_,_,_,_,_,_,_,_,_,stop,_⟩
  · rw [done.actual] at success
    cases success
    have initialSpace : endAddress (nextIndex c.limit) 0 ≤ c.limit+32 := by
      simpa using NativeClassSpace14.allocation c.limit 0
    have initial : Valid c.cap c.f c.kept (NativeClassSeries14.initial c.limit boot c.locals) ⟨[],0⟩ :=
      ⟨entered.loop,entered.fence,entered.physical,ready.slots⟩
    have growth := NativeClassSpace14.mono initialSpace (Nat.le_refl 0)
      (plan im a r start fuel owner seen cell).ops
    obtain ⟨last,count⟩ := series im.native.member m start owner (out := w) initial order
      (growth.trans_lt space') (by rw [done.actual]) rd
    have endLimit := last.trans growth
    simp only [List.length_nil,Nat.zero_add] at count
    apply (high w v mode clip).trans_lt
    unfold room reserve plan at space
    unfold plan at endLimit
    omega
  · rw [stop] at success
    contradiction

end RegexRel.SourceMatch.Trust.NativeClassReserve14
