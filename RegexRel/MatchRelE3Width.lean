module

public import RegexRel.MatchRelE3Profile
public import RegexRel.MatchRelB1Request
public import RegexRel.MatchJSON

@[expose] public section
namespace RegexRel.MatchRelE3

open MatchSource (Samples asNanos)

theorem Profile.representable_budget_iff (p : Profile) (s : Samples) (wordMax : Nat)
    (needPositive : 0 < p.need) :
    (∃ cap d, 0 < cap ∧ cap ≤ wordMax ∧ 0 < d ∧ d < 2^64 ∧ p.Fits s cap d) ↔
      p.need ≤ wordMax ∧ leastDeadline s p.attempts < 2^64 := by
  constructor
  · rintro ⟨cap,d,_,bound,positive,width,fit⟩
    have least := (p.fits_iff_bounds s positive).mp fit
    exact ⟨least.1.trans bound,least.2.trans_lt width⟩
  · rintro ⟨bound,width⟩
    obtain ⟨capPos,dPos,fit⟩ := p.sufficient s needPositive
    exact ⟨p.need,leastDeadline s p.attempts,capPos,bound,dPos,width,fit⟩

theorem Profile.config_witness (p : Profile) (s : Samples) (wordMax : Nat)
    (needPositive : 0 < p.need) (capFits : p.need ≤ wordMax) (repeatFits : 1000 ≤ wordMax)
    (dFits : leastDeadline s p.attempts < 2^64) :
    ∃ c : RegexConfig.Config, RegexConfig.validate c = .ok c ∧ MatchConfig.Sized wordMax c ∧
      p.Fits s c.maxProductStates c.timeoutMs := by
  let c := {RegexConfig.defaults with maxProductStates := p.need, timeoutMs := leastDeadline s p.attempts}
  obtain ⟨capPos,dPos,fit⟩ := p.sufficient s needPositive
  refine ⟨c,(RegexConfig.validate_exact ..).mpr ⟨?_,rfl⟩,?_,fit⟩
  · simp [c,RegexConfig.ValidConfig,RegexConfig.defaults,capPos,dPos]
  · simpa [c,MatchConfig.Sized,RegexConfig.defaults,capFits,repeatFits] using dFits

theorem usize_add_exact (a b : Nat) (fits : a + b < USize.size) :
    (USize.ofNat a + USize.ofNat b).toNat = a + b := by
  have aFits : a < USize.size := by omega
  have bFits : b < USize.size := by omega
  rw [USize.toNat_add]
  change ((USize.ofNat a).toNat + (USize.ofNat b).toNat) % USize.size = a+b
  rw [USize.toNat_ofNat_of_lt' aFits,USize.toNat_ofNat_of_lt' bFits,Nat.mod_eq_of_lt fits]

theorem nfa_counter_words {rs g slots cap deadline clock word r}
    (wf : RustNfaArena.NfaWF rs g) (room : g.states.length ≤ slots)
    (ran : RustNfaMatch.run g slots cap deadline clock word = some r)
    (positive : 0 < cap) (capFits : cap < USize.size) (subjectFits : word.length < USize.size) :
    (USize.ofNat r.position.seen.card).toNat = r.position.seen.card ∧
      (USize.ofNat r.polls).toNat = r.polls ∧ (USize.ofNat r.transitions).toNat = r.transitions := by
  obtain ⟨_,_,seen,polls,trans,_⟩ := RustNfaMatch.match_input_contract wf room ran
  exact ⟨USize.toNat_ofNat_of_lt' ((seen positive).trans_lt capFits),
    USize.toNat_ofNat_of_lt' (polls.trans_lt subjectFits),
    USize.toNat_ofNat_of_lt' (trans.trans_lt subjectFits)⟩

/-- An absolute comparison can use a 128-bit sum when the starting
timestamp and the duration together fit. Conversion of the configured
u64 milliseconds to nanoseconds is separately justified by B1. -/
theorem deadline_stamp_width (start d : Nat) (positive : 0 < d) (dFits : d < 2^64)
    (sumFits : start + asNanos d < 2^128) :
    let parts := MatchRelB1.durationParts (UInt64.ofNat d)
    ((BitVec.ofNat 128 start) +
      BitVec.ofNat 128 (parts.1.toNat * 1000000000 + parts.2.toNat)).toNat =
        start + asNanos d := by
  dsimp only
  rw [(MatchRelB1.deadline_duration d positive dFits).2.2.2.2.1, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt sumFits]

/-- Model the u128 additions of six measurements used by the timing report. -/
def reportTime128 (p : MatchJSON.Phases) (r : Nat) : BitVec 128 :=
  BitVec.ofNat 128 p.parse + BitVec.ofNat 128 p.build + BitVec.ofNat 128 p.backend +
    BitVec.ofNat 128 p.extract + BitVec.ofNat 128 p.validate + BitVec.ofNat 128 r

theorem report_time_exact (p : MatchJSON.Phases) (r : Nat) :
    (reportTime128 p r).toNat = MatchJSON.sum p r ↔ MatchJSON.sum p r < 2^128 := by
  unfold reportTime128 MatchJSON.sum
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  exact ⟨fun h => h ▸ Nat.mod_lt _ (by decide), Nat.mod_eq_of_lt⟩

theorem timing_overflow_control :
    let p : MatchJSON.Phases := ⟨2^128-1,0,0,0,0⟩
    (reportTime128 p 0).toNat = 2^128-1 ∧ (reportTime128 p 1).toNat = 0 ∧
      MatchJSON.sum p 1 = 2^128 := by
  decide +kernel

end RegexRel.MatchRelE3
