module

public import RegexRel.SourceMatch.Trust.NativeCoexistGrowth14
public import RegexRel.SourceMatch.Trust.NativeCoexistDomain14
public import RegexRel.SourceMatch.Trust.NativeCoexistReplay14

/-! Both a normal class delivery and the executable publication snapshot
carry the physical result of the same loop. These frames cover the two
domain gates, push refusals, terminal refusals, and owner destruction. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistPublish14

open NativeCoexist14 (Keeps Lower)
open NativeCoexistFrames14 (lower_released lower_freed clear_keeps)
open NativeCoexistUnion14 (lift_output charged)
open NativeCoexistGrowth14 (AtBank Above)
open NativeClassRefusalCapture14 (Snapshot)
open NativeClassGates14 (index)
open NativeSuffix14 (data)
open NativeNormalize14 (clear footprint)

private theorem retired {limit m ptr after}
    (lower : Lower limit m) (ran : NativeDotReturn14.retire m ptr = some after) :
    Lower limit after := by
  unfold NativeDotReturn14.retire at ran
  obtain ⟨_,released,freed⟩ := Option.bind_eq_some_iff.mp ran
  exact lower_freed (lower_released lower released) freed

private theorem finished {limit clip} {args : NativeAlphabetHeld14.Arguments}
    {p g out} (bank : AtBank limit p) (grown : Above limit g)
    (head : limit ≤ args.domain.address)
    (ran : NativeAlphabetReturn14.finish clip args p g = some out) :
    Keeps limit g.bytes out.state.bytes ∧ Lower limit out.state.owners := by
  unfold NativeAlphabetReturn14.finish at ran
  obtain ⟨m,published,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨frame,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨v,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases v with
  | shared => contradiction
  | owned domain =>
    dsimp only at ran
    by_cases matchDomain : domain = args.domain ∧ domain = args.domainLoan.place
    · rw [ite_eq_left matchDomain] at ran
      obtain ⟨_,freed,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_,released,same⟩ := Option.bind_eq_some_iff.mp ran
      cases same
      have lower := NativeCoexistGrowth14.published bank.owners bank.result grown.payload published
      have low := lower_released (retired lower freed) released
      have payload : 0 < (NativeAlphabetReturn14.domainRegion clip p).capacity →
          limit ≤ (NativeAlphabetReturn14.domainRegion clip p).data := by
        cases clip
        · exact bank.a
        · exact bank.b
      have header : limit ≤ domain.address := matchDomain.1.symm ▸ head
      refine ⟨?_,low⟩
      intro q before
      have outside : ¬footprint domain (NativeAlphabetReturn14.domainRegion clip p) q := by
        unfold footprint
        intro hit
        rcases hit with h | d
        · omega
        · have nonempty : 0 < (NativeAlphabetReturn14.domainRegion clip p).capacity := by omega
          have bound := payload nonempty
          omega
      simp [clear,outside]
    · simp [matchDomain] at ran

private theorem returned {limit cap f s start close} {ret : NativeDomainOwners14.Returned} {out}
    (lower : Lower limit ret.state.owners) (ran : NativeClassReturn14.run cap f s start close ret = some out) :
    Keeps limit ret.state.bytes out.state.bytes ∧ Lower limit out.state.owners := by
  unfold NativeClassReturn14.run at ran
  by_cases block : ret.block ≠ 5
  · simp [block] at ran
  · simp only [block,ite_false,Pure.pure,Bind.bind] at ran
    obtain ⟨⟨v,_⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases v with
    | shared => contradiction
    | owned p =>
      obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
      by_cases endpoint : close+1 ≥ 2^64
      · rw [ite_eq_left endpoint] at ran
        cases ran
      · simp only [endpoint,ite_false] at ran
        obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨⟨v,_⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
        cases v with
        | flat val =>
          cases val with
          | shared => contradiction
          | owned raw =>
            obtain ⟨_,reg,ran⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨_,freed,same⟩ := Option.bind_eq_some_iff.mp ran
            cases same
            exact ⟨clear_keeps lower reg,lower_freed lower freed⟩
        | kind => contradiction
        | expr => contradiction
        | ok => contradiction

private theorem terminal {limit meter cursor cap f w start close clip} {args : NativeAlphabetHeld14.Arguments}
    {p g frontier raw out} (bank : AtBank limit p) (grown : Above limit g)
    (head : limit ≤ args.domain.address)
    (ran : (NativeClassGates14.release meter cursor cap f w start close clip args p frontier raw g).output =
      .ok (some out)) :
    Keeps limit g.bytes out.out.state.bytes ∧ Lower limit out.out.state.owners ∧ out.limit = frontier := by
  unfold NativeClassGates14.release at ran
  split at ran
  · cases ran
  · rename_i words decoded
    have gates {cuts} (ran : (Journal.walk meter.fails meter.parents cuts
        (fun _ => MirPaid14.lift (NativeClassGates14.consume cap f w start close clip args p frontier g))).output =
          .ok (some out)) :
        NativeClassGates14.consume cap f w start close clip args p frontier g = some out := by
      induction cuts with
      | nil => exact lift_output ran
      | cons cut cuts ih =>
        rw [Journal.walk, Journal.issue] at ran
        split at ran
        · contradiction
        · exact ih ran
    have result := gates ran
    unfold NativeClassGates14.consume at result
    obtain ⟨ret,done,result⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨final,delivered,same⟩ := Option.bind_eq_some_iff.mp result
    cases same
    obtain ⟨frame,post⟩ := finished bank grown head done
    obtain ⟨returnedFrame,returnedPost⟩ := returned post delivered
    exact ⟨frame.trans returnedFrame,returnedPost,rfl⟩

theorem publication {limit meter cursor c start close mode clip} {w : NativeClassStep14.Machine} {out}
    (lower : Lower limit w.heap.owners) (enclosed : limit ≤ w.limit)
    (ran : (NativeClassGates14.run meter cursor c w start close mode clip).output = .ok (some out)) :
    Keeps limit w.heap.bytes out.out.state.bytes ∧ Lower limit out.out.state.owners ∧ limit ≤ out.limit := by
  unfold NativeClassGates14.run at ran
  obtain ⟨args,entered,binary⟩ := NativeClassOutcome14.normal ran
  obtain ⟨domainFrame,domainLower,domainHead⟩ := NativeCoexistDomain14.entered lower enclosed entered
  unfold NativeClassGates14.binary at binary
  split at binary
  · cases binary
  · rename_i v rd
    dsimp only at binary
    split at binary
    · cases binary
    · rename_i p prepared
      have start := NativeCoexistDomain14.bank_start enclosed mode
      obtain ⟨reserved,bank⟩ := NativeCoexistGrowth14.prepared domainLower start prepared
      obtain ⟨g,paid,done⟩ := NativeClassOutcome14.normal binary
      obtain ⟨built,grown,success⟩ := NativeCoexistGrowth14.run bank.growth
        (meter := meter) (cursor := cursor) (clip := clip)
      have same := success g paid
      subst g
      obtain ⟨last,post,endpoint⟩ := terminal bank grown domainHead done
      refine ⟨((domainFrame.trans reserved).trans built).trans last,post,?_⟩
      rw [endpoint]
      unfold NativeClassDeliver14.mark NativeGrowSuffix14.mark data
      omega

theorem captured_domain {limit} {w : NativeClassStep14.Machine} {c mode} {out : NativeAlphabetStart14.Result} {snap}
    (lower : Lower limit out.state.owners) (enclosed : limit ≤ w.limit)
    (ran : NativeClassRefusalCapture14.domain w c mode out = some snap) :
    snap.state = out.state ∧ Lower limit snap.state.owners ∧ limit ≤ snap.limit := by
  unfold NativeClassRefusalCapture14.domain at ran
  split at ran
  · cases ran
    exact ⟨rfl,lower,enclosed⟩
  · obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact ⟨rfl,lower,enclosed.trans (NativeCoexistRange14.mark_forward _ _)⟩
  · contradiction

theorem captured_growing {limit w c frontier args p g snap}
    (bank : AtBank limit p) (grown : Above limit g) (enclosed : limit ≤ frontier)
    (ran : NativeClassRefusalCapture14.growing w c frontier args p g = some snap) :
    snap.state.bytes = g.bytes ∧ Lower limit snap.state.owners ∧ limit ≤ snap.limit := by
  unfold NativeClassRefusalCapture14.growing at ran
  obtain ⟨_,published,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  exact ⟨rfl,NativeCoexistGrowth14.published bank.owners bank.result grown.payload published,enclosed⟩

private theorem captured_binary {limit meter cursor c start close mode clip}
    {w : NativeClassStep14.Machine} {args : NativeAlphabetHeld14.Arguments} {snap}
    (lower : Lower limit args.state.owners) (enclosed : limit ≤ w.limit)
    (ran : (NativeClassRefusalCapture14.binary meter cursor c w start close mode clip args).live = some snap) :
    Keeps limit args.state.bytes snap.state.bytes ∧ Lower limit snap.state.owners ∧ limit ≤ snap.limit := by
  unfold NativeClassRefusalCapture14.binary at ran
  split at ran
  · cases ran
  · rename_i v rd
    dsimp only at ran
    split at ran
    · cases ran
    · rename_i p prepare
      have head := NativeCoexistDomain14.bank_start enclosed mode
      obtain ⟨reserved,bank⟩ := NativeCoexistGrowth14.prepared lower head prepare
      let x := NativeAlphabetJournal14.run meter cursor clip p
      have endpoint : limit ≤ NativeClassDeliver14.mark clip mode v.words (index w mode) := by
        unfold NativeClassDeliver14.mark NativeGrowSuffix14.mark data
        omega
      obtain ⟨frame,grown,success⟩ := NativeCoexistGrowth14.run bank.growth
        (meter := meter) (cursor := cursor) (clip := clip)
      change (NativeClassRefusalCapture14.bind ⟨x.journal, _⟩ _).live = some snap at ran
      cases result : x.journal.output with
      | error fail =>
        simp only [NativeClassRefusalCapture14.bind,← show x = NativeAlphabetJournal14.run meter cursor clip p from rfl,result] at ran
        obtain ⟨same,post,bound⟩ := captured_growing bank grown endpoint ran
        rw [same]
        exact ⟨reserved.trans frame,post,bound⟩
      | ok value =>
        cases value with
        | none => simp [NativeClassRefusalCapture14.bind,result] at ran
        | some g =>
          have identical : g = x.state := success g result
          simp only [NativeClassRefusalCapture14.bind,result] at ran
          split at ran
          · rw [identical] at ran
            obtain ⟨same,post,bound⟩ := captured_growing bank grown endpoint ran
            rw [same]
            exact ⟨reserved.trans frame,post,bound⟩
          · contradiction

theorem captured {limit meter cursor c start close mode clip} {w : NativeClassStep14.Machine} {snap}
    (lower : Lower limit w.heap.owners) (enclosed : limit ≤ w.limit)
    (ran : (NativeClassRefusalCapture14.publish meter cursor c w start close mode clip).live = some snap) :
    Keeps limit w.heap.bytes snap.state.bytes ∧ Lower limit snap.state.owners ∧ limit ≤ snap.limit := by
  unfold NativeClassRefusalCapture14.publish at ran
  split at ran
  · cases ran
  · rename_i out started
    obtain ⟨early,above,ret⟩ := NativeCoexistDomain14.started lower enclosed started
    cases main : out.journal.output with
    | error fail =>
      simp only [NativeClassRefusalCapture14.bind,main] at ran
      obtain ⟨same,post,bound⟩ := captured_domain above enclosed ran
      exact ⟨fun q below => by rw [same]; exact early q below,post,bound⟩
    | ok result =>
      cases result with
      | none => simp [NativeClassRefusalCapture14.bind,main] at ran
      | some args =>
        simp only [NativeClassRefusalCapture14.bind,main] at ran
        obtain ⟨same,_⟩ := ret args main
        obtain ⟨after,post,bound⟩ := captured_binary (same ▸ above) enclosed ran
        exact ⟨early.trans (same.symm ▸ after),post,bound⟩

end RegexRel.SourceMatch.Trust.NativeCoexistPublish14
