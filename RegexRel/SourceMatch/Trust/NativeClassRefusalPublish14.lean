module

public import RegexRel.SourceMatch.Trust.NativeClassRefusalGrowth14

/-! At publication, domain, push, and terminal gates expose the paid
prefix and the physical state retained by their existing executors.
The terminal gate receipt comes before the batched consume operation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassRefusalPublish14

open NativeClassCensusReplay14 (Complete)
open NativeClassReplay14 (Caller)
open NativeClassStep14 (Machine)
open NativeClassGates14 (index enough)
open NativeAlphabetGrowth14 (Prepared emitted)
open NativeAlphabetHeld14 (Arguments)
open NativeAlphabetReturn14 (publish resultPlace)
open NativeLoan14 (Place)
open NativeNormalize14 (Memory)
open NativeSuffix14 (nextIndex header data)
open MirPaid14 (Meter)
open ParserClassTimeline (Cut)
open MirNormalization14 (WordInterval)

structure Pending (c : Caller) (w : NativeClassStep14.Machine) (mode : Alphabet) (clip : Bool)
    (words : List WordInterval) (args : Arguments) (p : Prepared) (grown : NativeGrow14.State)
    (used : List WordInterval) : Prop where
  heap : ∃ (m : Memory), publish p grown = some m ∧
    NativeCensus14.Valid grown.bytes m (resultPlace p grown :: w.owner :: args.domain :: c.kept)
      (NativeClassDeliver14.mark clip mode words (index w mode)) ∧
    NativeFrameGuard14.LiveShared m args.accLoan ∧ NativeFrameGuard14.LiveShared m args.domainLoan ∧
    NativeNormalize14.read grown.bytes m (resultPlace p grown) = some used

inductive Receipt (m : Meter) (cursor : Nat) (c : Caller) (w : NativeClassStep14.Machine)
    (mode : Alphabet) (clip : Bool) (words : List WordInterval) :
    List Cut → Journal.Halt → Prop where
  | domain (out : NativeAlphabetStart14.Result) (halt : Journal.Halt)
      (ran : NativeAlphabetStart14.run m cursor w mode clip = some out)
      (cut : NativeClassRefusalDomain14.Cut m cursor w mode c.kept out halt)
      (owner : out.accLoan.place = w.owner)
      (active : NativeFrameGuard14.LiveShared out.state.owners out.accLoan) :
      Receipt m cursor c w mode clip words out.journal.admitted halt
  | push (args : Arguments) (p : Prepared) (ended : NativeAlphabetJournal14.Result)
      (domainPaid : List Cut) (halt : Journal.Halt)
      (entered : NativeClassGates14.enter m cursor w mode clip = ⟨domainPaid,.ok (some args)⟩)
      (prepared : NativeAlphabetGrowth14.prepare clip args.state args.frame c.kept (index w mode)
        (NativeGrowSuffix14.plan (data (index w mode))
          (NativeAlphabetGrowthEntry14.bound clip mode words) 0) = some p)
      (grew : NativeAlphabetJournal14.run m cursor clip p = ended)
      (stopped : ended.journal.output = .error halt)
      (count : ended.accepted = ended.journal.admitted.length)
      (next : ∃ word, (emitted clip p.xs p.ys)[ended.accepted]? = some word)
      (census : Pending c w mode clip words args p ended.state
        ((emitted clip p.xs p.ys).take ended.accepted)) :
      Receipt m cursor c w mode clip words (domainPaid ++ ended.journal.admitted) halt
  | terminal (args : Arguments) (p : Prepared) (ended : NativeAlphabetJournal14.Result)
      (domainPaid : List Cut) (cuts : List Cut) (failed : Cut)
      (entered : NativeClassGates14.enter m cursor w mode clip = ⟨domainPaid,.ok (some args)⟩)
      (prepared : NativeAlphabetGrowth14.prepare clip args.state args.frame c.kept (index w mode)
        (NativeGrowSuffix14.plan (data (index w mode))
          (NativeAlphabetGrowthEntry14.bound clip mode words) 0) = some p)
      (grew : NativeAlphabetJournal14.run m cursor clip p = ended)
      (pushed : ended.journal.output = .ok (some ended.state))
      (rawCapacity : Nat)
      (observed : NativeClassCost14.physical w.heap.bytes w.heap.owners w.owner =
        some ⟨words, rawCapacity⟩)
      (endCuts : cuts = MirPaidClassPublish14.endTrace cursor rawCapacity
        (emitted clip p.xs p.ys).length)
      (found : cuts.find? m.fails = some failed)
      (census : Pending c w mode clip words args p ended.state (emitted clip p.xs p.ys)) :
      Receipt m cursor c w mode clip words
        (domainPaid ++ ended.journal.admitted ++ cuts.takeWhile (fun x => !m.fails x))
        ⟨failed,Journal.context failed :: m.parents⟩

theorem denied {m cursor c w start close mode clip halt ops v}
    (before : Complete c ops w v)
    (room : enough w v mode clip)
    (ran : (NativeClassGates14.run m cursor c w start close mode clip).output = .error halt) :
    Receipt m cursor c w mode clip v.words
      (NativeClassGates14.run m cursor c w start close mode clip).admitted halt := by
  have domainRoom := NativeClassPaid14.domain_room room
  by_cases short : m.bytes < 8*(v.capacity+NativeDotDomain14.capacity mode+NativeDotDomain14.capacity mode)
  · obtain ⟨out, executed, declined⟩ := NativeAlphabetStart14.denied (clip := clip) m cursor 0
      before.live.valid domainRoom short
    obtain ⟨cause, failure, _⟩ := declined.journal
    have stopped : NativeClassGates14.run m cursor c w start close mode clip =
        ⟨out.journal.admitted, .error cause⟩ := by
      simp [NativeClassGates14.run, NativeClassGates14.enter, executed, MirPaid14.bind,
        Journal.Receipt.bind, failure]
    rw [stopped] at ran ⊢
    cases ran
    obtain ⟨cut, place, active⟩ := NativeClassRefusalDomain14.denied before domainRoom executed failure
    exact .domain out halt executed cut place active
  · obtain ⟨args, made, held, executed, _⟩ := NativeAlphabetStart14.succeeds (clip := clip) m cursor 0
      before.live.valid domainRoom (Nat.le_of_not_gt short)
    let paid := MirPaidClassPublish14.domainTrace cursor v.capacity mode
    have domainStep : NativeClassGates14.enter m cursor w mode clip = ⟨paid,.ok (some args)⟩ := by
      simp [NativeClassGates14.enter, executed, paid]
    have above : NativeDotDomain14.mark mode (nextIndex w.limit) ≤ header (index w mode) :=
      NativeSuffix14.nextIndex_above _
    obtain ⟨p, prepared, entered⟩ := NativeAlphabetGrowthEntry14.enter held
      (NativeClassExit14.contents before.live).1 above (NativeSuffix14.nextIndex_positive _) room
    let growth := NativeAlphabetJournal14.run m cursor clip p
    let continued := NativeClassGates14.release m cursor c.cap c.f w start close clip args p
      (NativeClassDeliver14.mark clip mode v.words (index w mode)) v.capacity
    have whole : NativeClassGates14.run m cursor c w start close mode clip =
        (MirPaid14.bind growth.journal continued).prepend paid := by
      simp [NativeClassGates14.run, domainStep, NativeClassGates14.binary, before.live.valid.read,
        prepared, growth, continued, MirPaid14.bind, Journal.Receipt.bind]
    obtain ⟨_, _, trace⟩ := NativeAlphabetJournal14.exact m cursor entered.admitted
    have registry := NativeClassRefusalGrowth14.reserved
      (NativeClassRefusalGrowth14.held before.heap.exact made) prepared
    rw [whole] at ran ⊢
    cases output : growth.journal.output with
    | error cause =>
      have equal : cause = halt := by
        simpa [MirPaid14.bind, Journal.Receipt.bind, Journal.Receipt.prepend, output] using ran
      subst cause
      have folded := trace.acceptedFold
      have input := NativeClassRefusalGrowth14.census held entered prepared above registry folded
      obtain ⟨word, atWord, _, _⟩ := NativeAlphabetJournal14.denied m cursor entered.admitted output
      simpa [MirPaid14.bind, Journal.Receipt.bind, Journal.Receipt.prepend, output] using
        (Receipt.push args p growth paid halt domainStep prepared rfl output trace.count ⟨word, atWord⟩ ⟨input⟩)
    | ok value =>
      have ending := trace.ending
      change growth.journal.output = _ at output
      change (match growth.journal.output with | .ok value => _ | .error halt => _) at ending
      rw [output] at ending
      obtain ⟨same, _, count⟩ := ending
      subst value
      change growth.journal.output = .ok (some growth.state) at output
      have outputBytes := trace.read
      change NativeDomain14.fetch growth.state.bytes growth.state.slot =
        some ([] ++ (emitted clip p.xs p.ys).take growth.accepted) at outputBytes
      rw [List.nil_append, count, List.take_length] at outputBytes
      let cuts := MirPaidClassPublish14.endTrace cursor v.capacity (emitted clip p.xs p.ys).length
      have release : continued growth.state = Journal.walk m.fails m.parents cuts
          (fun _ => MirPaid14.lift (NativeClassGates14.consume c.cap c.f w start close clip args p
            (NativeClassDeliver14.mark clip mode v.words (index w mode)) growth.state)) := by
        simp [continued, NativeClassGates14.release, outputBytes, cuts]
      cases found : cuts.find? m.fails with
      | none =>
        have checked := Journal.admitted m.fails m.parents cuts found
          (fun _ => MirPaid14.lift (NativeClassGates14.consume c.cap c.f w start close clip args p
            (NativeClassDeliver14.mark clip mode v.words (index w mode)) growth.state))
        simp only [MirPaid14.bind, Journal.Receipt.bind, Journal.Receipt.prepend, output, release,
          checked] at ran
        cases ran
      | some failed =>
        have checked := Journal.stopped m.fails m.parents cuts failed found
          (fun _ => MirPaid14.lift (NativeClassGates14.consume c.cap c.f w start close clip args p
            (NativeClassDeliver14.mark clip mode v.words (index w mode)) growth.state))
        have equal : ⟨failed, Journal.context failed :: m.parents⟩ = halt := by
          simpa [MirPaid14.bind, Journal.Receipt.bind, Journal.Receipt.prepend, output, release, checked] using ran
        subst halt
        have folded := trace.acceptedFold
        change NativeGrow14.fold [p.a,p.b] p.growth ((emitted clip p.xs p.ys).take growth.accepted) =
          some growth.state at folded
        rw [count, List.take_length] at folded
        have input := NativeClassRefusalGrowth14.census held entered prepared above registry folded
        simpa [MirPaid14.bind, Journal.Receipt.bind, Journal.Receipt.prepend, output, release, checked,
          List.append_assoc] using
          (Receipt.terminal args p growth paid cuts failed domainStep prepared rfl output v.capacity before.live.valid.read rfl found ⟨input⟩)

end RegexRel.SourceMatch.Trust.NativeClassRefusalPublish14
