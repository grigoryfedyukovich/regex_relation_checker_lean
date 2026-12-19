module

public import RegexRel.MatchConfig
public import RegexRel.MatchOrient
public import RegexRel.MatchRelB1Direct
public import RegexRel.MatchRelB1Subject
public import RegexRel.MatchRelB1Duration
public import RegexRel.MatchRelB1Cap
public import RegexRel.MatchRelB1Indices

@[expose] public section
namespace RegexRel.MatchRelB1

open RegexConfig
open MatchConfig (Job Checked Typed Sized request startup startup_ok check_ok input request_limits)
open RustPublicParsedMatch (sourceWord)

/-- Successful typed startup determines one Match request, preserving its
    chosen route, text arguments, policy and numerical worker inputs. -/
theorem request_bound (job : Job) (selection : Selection) (render : Error → String)
    (config : Checked) (bytes : ByteArray) (platform : 100000 ≤ job.rs.wordMax)
    (typed : Typed job.rs.wordMax job.flags) (started : startup render job = .ok (config, bytes)) :
    let snapshot : Invocation := ⟨config.val, selection, job.rs.wordMax⟩
    let q := request job config
    invocation job.rs.wordMax (input job.files) job.flags selection = .ok snapshot ∧
      bindRequest snapshot job.pattern job.subject = (q, selection) ∧
      RustPublicMembership.implementation (MatchOrient.select selection.backend selection.inner) =
        MatchOrient.worker selection.backend ∧
      q.pattern = job.pattern ∧ q.subject = job.subject ∧
      q.policy = sourceProfile job.rs.wordMax config.val ∧
      0 < q.cap ∧ q.cap = config.val.maxProductStates ∧ q.cap ≤ job.rs.wordMax ∧
      0 < q.deadline ∧ q.deadline = config.val.timeoutMs ∧ q.deadline < 2^64 ∧
      (UInt64.ofNat q.deadline).toNat = q.deadline ∧
      String.ofList ((sourceWord q.subject).map RustDebugChar.toChar) = job.subject ∧
      ∀ (other : Checked) data, startup render job = .ok (other, data) →
        other = config ∧ data = bytes := by
  have check := ((startup_ok ..).mp started).1
  have effective := (check_ok ..).mp check
  have sized := (MatchConfig.certified _ _ _ _ platform typed effective).2
  obtain ⟨capPos, capFits, timePos, timeFits, _, _⟩ := request_limits job config sized
  refine ⟨?_, direct_request_matches_job job config.val config.property selection,
    MatchOrient.selection .., rfl, rfl, rfl, capPos, rfl, capFits,
    timePos, rfl, timeFits, UInt64.toNat_ofNat_of_lt' timeFits, subject_roundtrip job config, ?_⟩
  · change (MatchConfig.effective job.rs.wordMax job.files job.flags).map _ = _
    rw [effective]
    rfl
  · intro other data also
    have equal := Except.ok.inj (also.symm.trans started)
    exact ⟨congrArg Prod.fst equal, congrArg Prod.snd equal⟩

theorem request_machine_fields (job : Job) (render : Error → String)
    (config : Checked) (bytes : ByteArray) (platform : 100000 ≤ job.rs.wordMax)
    (typed : Typed job.rs.wordMax job.flags) (started : startup render job = .ok (config, bytes))
    (usize : job.rs.wordMax < USize.size) (subjectFits : job.subject.length ≤ job.rs.wordMax) :
    let q := request job config
    let parts := durationParts (UInt64.ofNat q.deadline)
    (USize.ofNat q.cap).toNat = q.cap ∧
      parts.1.toNat * 1000000000 + parts.2.toNat = MatchSource.asNanos q.deadline ∧
      ∀ cursor ≤ (sourceWord q.subject).length,
        cursor ≤ job.rs.wordMax ∧ cursor ≤ RustParserStream.currentOffset job.subject cursor ∧
          RustParserStream.currentOffset job.subject cursor ≤ job.subject.utf8ByteSize := by
  have check := ((startup_ok ..).mp started).1
  have sized := (MatchConfig.certified _ _ _ _ platform typed ((check_ok ..).mp check)).2
  obtain ⟨_, _, timePos, timeFits, _, _⟩ := request_limits job config sized
  refine ⟨(positive_cap_exact config.val job.rs.wordMax config.property sized usize).2,
    (deadline_duration _ timePos timeFits).2.2.2.2.1, ?_⟩
  intro cursor bounded
  have scalarBound : cursor ≤ job.subject.length := by
    simpa only [request, sourceWord, List.length_map, String.length_toList] using bounded
  obtain ⟨machine, prefixBound, total, _⟩ :=
    subject_cursor_bounds job.subject job.rs.wordMax cursor subjectFits scalarBound
  exact ⟨machine, prefixBound, total⟩

end RegexRel.MatchRelB1
