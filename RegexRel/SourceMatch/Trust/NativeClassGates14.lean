module

public import RegexRel.SourceMatch.Trust.NativeAlphabetStart14
public import RegexRel.SourceMatch.Trust.NativeClassDeliver14

/-! Composition of native publication phases. A gate must pass before
its continuation can inspect the next allocation. The growth bank is
derived from free address space, distinct from simultaneous live bytes. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassGates14

open NativeClassReplay14 (Caller)
open NativeAlphabetHeld14 (Arguments)
open NativeClassDeliver14 (Delivered deliver)
open NativeClassWalk14 (Physical)
open NativeSuffix14 (header data nextIndex)
open NativeAlphabetGrowthEntry14 (bound value)
open NativeAlphabetGrowth14 (Prepared)
open MirPaid14 (Meter Exec lift)
open MirPaidClassUnion14 (State)
open MirPaidClassPublish14 (domainTrace endTrace)
open MirPaidClassLoopAgreement14 (pushes)
open ParserClassTimeline (Cut)

def gates (m : Meter) (cuts : List Cut) (x : α) : Exec α :=
  Journal.walk m.fails m.parents cuts (fun _ => MirPaid14.pure x)

theorem append (m : Meter) (xs ys : List Cut) (x : α) (y : β)
    (k : α → Exec β) (next : k x = gates m ys y) :
    MirPaid14.bind (gates m xs x) k = gates m (xs ++ ys) y := by
  induction xs with
  | nil => simpa only [gates,Journal.walk,MirPaid14.pure_bind,List.nil_append] using next
  | cons cut xs ih =>
    by_cases fail : m.fails cut = true
    · simp only [gates,Journal.walk,Journal.issue,fail,ite_true,List.cons_append]
      rfl
    · simp only [gates,Journal.walk,Journal.issue,fail,Bool.false_eq_true,ite_false,List.cons_append,MirPaid14.bind_prepend]
      exact congrArg (Journal.Receipt.prepend [cut]) ih

theorem changeValue (m : Meter) (xs : List Cut) (x : α) (y : β) :
    (gates m xs x).admitted = (gates m xs y).admitted ∧
    ∀ h, (gates m xs x).output = .error h ↔ (gates m xs y).output = .error h := by
  induction xs with
  | nil => simp [gates,Journal.walk,MirPaid14.pure,Journal.Receipt.pure]
  | cons cut xs ih =>
    unfold gates at *
    by_cases fail : m.fails cut = true
    · simp [Journal.walk,Journal.issue,fail]
    · simp [Journal.walk,Journal.issue,fail,Journal.Receipt.prepend,ih.1,ih.2]

def enter (m : Meter) (cursor : Nat) (w : Physical) (mode : Alphabet) (clip : Bool) :
    Exec Arguments :=
  match NativeAlphabetStart14.run m cursor w mode clip with
  | none => lift none
  | some out => out.journal

theorem begin_exact {c : Caller} {w : Physical} {v : State} {args : Arguments}
    (m : Meter) (cursor : Nat) (mode : Alphabet) (clip : Bool)
    (valid : NativeClassStep14.Valid c.cap c.f c.kept w v)
    (room : NativeDotDomain14.mark mode (nextIndex w.limit) ≤ 2^64)
    (made : NativeAlphabetHeld14.prepare w.heap w.owner mode (nextIndex w.limit) clip = some args) :
    enter m cursor w mode clip = gates m (domainTrace cursor v.capacity mode) args := by
  by_cases short : m.bytes < 8*(v.capacity+NativeDotDomain14.capacity mode+NativeDotDomain14.capacity mode)
  · obtain ⟨out,ran,declined⟩ := NativeAlphabetStart14.denied (clip := clip) m cursor 0 valid room short
    obtain ⟨halt,failure,typed⟩ := declined.journal
    have same := declined.admitted
    have model := MirPaidClassPublish14.domain_exact m cursor 0 v.capacity mode
    rw [model] at typed same
    have transfer := changeValue m (domainTrace cursor v.capacity mode)
      (MirBorrow14.fresh (0+3) (MirAlphabet14.scalarIntervals mode)) args
    rw [enter,ran]
    have stop := (transfer.2 halt).mp typed
    exact (show out.journal = _ from by
      cases a : out.journal
      rw [a] at same failure
      have history := same.trans transfer.1
      cases b : gates m (domainTrace cursor v.capacity mode) args
      rw [b] at stop history
      exact congr (congrArg Journal.Receipt.mk history) (failure.trans stop.symm))
  · obtain ⟨actual,prepared,_,ran,model⟩ := NativeAlphabetStart14.succeeds (clip := clip)
      m cursor 0 valid room (Nat.le_of_not_gt short)
    cases Option.some.inj (prepared.symm.trans made)
    rw [enter,ran]
    have paid : 8*(v.capacity+ClassPublicationTimeline.domainSlots mode+
        ClassPublicationTimeline.domainSlots mode) ≤ m.bytes := by
      simpa [NativeAlphabetCost14.capacity_eq] using Nat.le_of_not_gt short
    have a : ¬ m.bytes < 8*(v.capacity+ClassPublicationTimeline.domainSlots mode) := by omega
    have b := Nat.not_lt.mpr paid
    simp [gates,domainTrace,Journal.walk,Journal.issue,MirPaid14.Meter.fails,
      ParserClassTimeline.denied,MirPaidClassPublish14.request,ClassPublicationTimeline.Cut.bytes,
      a,b,Journal.Receipt.prepend,MirPaid14.pure,Journal.Receipt.pure]

def index (w : Physical) (mode : Alphabet) : Nat :=
  nextIndex (NativeDotDomain14.mark mode (nextIndex w.limit))

def enough (w : Physical) (v : State) (mode : Alphabet) (clip : Bool) : Prop :=
  NativeGrowSuffix14.Budget (data (index w mode)) (bound clip mode v.words)

def consume (cap : Nat) (f : NativeFrame14.Region) (w : Physical)
    (start close : Nat) (clip : Bool) (args : Arguments) (p : Prepared)
    (limit : Nat) (g : NativeGrow14.State) : Option Delivered := do
  let ret ← NativeAlphabetReturn14.finish clip args p g
  let out ← NativeClassReturn14.run cap f w.stack start close ret
  return ⟨out,ret.result,limit⟩

theorem consume_exact {cap f w start close clip args limit amount} {p : Prepared}
    (paid : (p.pay clip amount).stop = none) :
    consume cap f w start close clip args p limit (p.pay clip amount).state =
      deliver cap f w start close clip args p amount limit := by
  simp [consume,deliver,NativeAlphabetReturn14.run,paid]

def release (m : Meter) (cursor cap : Nat) (f : NativeFrame14.Region)
    (w : Physical) (start close : Nat) (clip : Bool) (args : Arguments) (p : Prepared)
    (limit raw : Nat) (g : NativeGrow14.State) : Exec Delivered :=
  match NativeDomain14.fetch g.bytes g.slot with
  | none => lift none
  | some words =>
    Journal.walk m.fails m.parents (endTrace cursor raw words.length) fun _ =>
      lift (consume cap f w start close clip args p limit g)

def binary (m : Meter) (cursor : Nat) (c : Caller) (w : Physical) (start close : Nat)
    (mode : Alphabet) (clip : Bool) (args : Arguments) : Exec Delivered :=
  match NativeClassCost14.physical w.heap.bytes w.heap.owners w.owner with
  | none => lift none
  | some v =>
    let i := index w mode
    let bank := NativeGrowSuffix14.plan (data i) (bound clip mode v.words) 0
    match NativeAlphabetGrowth14.prepare clip args.state args.frame c.kept i bank with
    | none => lift none
    | some p =>
      MirPaid14.bind (NativeAlphabetJournal14.run m cursor clip p).journal
        (release m cursor c.cap c.f w start close clip args p
          (NativeClassDeliver14.mark clip mode v.words i) v.capacity)

def run (m : Meter) (cursor : Nat) (c : Caller) (w : Physical) (start close : Nat)
    (mode : Alphabet) (clip : Bool) : Exec Delivered :=
  MirPaid14.bind (enter m cursor w mode clip) (binary m cursor c w start close mode clip)

end RegexRel.SourceMatch.Trust.NativeClassGates14
