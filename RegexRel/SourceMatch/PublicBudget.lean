module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.Public

/-!
# Consequences of the public theorem

Only real polls constrain the stop. In particular, a different terminal
measurement can change report timing without changing the decision. The
linear sufficient budget counts the already inserted starting subset.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Public

open RustNfaArena (Resources Nfa)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig resultRecord)
open MatchSource (nanos clock)

variable {files : PublicPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {rs : Resources} {cfg : NativeConfig} {t u : Time} {pattern subject : String}
  {tree : Parsed} {g : Nfa} {r : RustNfaMatch.Report} {out o}

theorem Detail.sufficient (d : Detail files.nfa rs t cfg pattern subject tree g r out o)
    (room : subject.length + 1 ≤ cfg.cap.toNat)
    (timely : ∀ i < subject.length, nanos t.worker i < 1000000 * cfg.deadline.toNat) :
    Fit rs t cfg pattern subject := by
  obtain ⟨start,keys,_,path,route,_⟩ := d.worker.exactStop.path
  have count := RustNfaMatch.route_count route
  rw [MatchSubjectIdentity.source_length] at count
  apply d.fit.mpr
  refine ⟨⟨keys,path,(List.toFinset_card_le keys).trans ?_⟩,timely⟩
  rw [count]
  exact room.trans (Nat.le_max_right ..)

theorem sufficient (pin : Fix04.PublicPin.load files = some p) (domain : Domain rs t cfg pattern subject)
    (grammar : RegexSourceLanguage.TextAdmission cfg.policy pattern.toList)
    (room : subject.length + 1 ≤ cfg.cap.toNat)
    (timely : ∀ i < subject.length, nanos t.worker i < 1000000 * cfg.deadline.toNat) :
    ∃ y, analyze files rs t cfg pattern subject = some (.ok (.inl y), [.graph,.expression]) ∧
      (y.verdict = .yes ∨ y.verdict = .no) ∧
      (y.verdict = .yes ↔ Member cfg pattern subject) ∧
      (y.verdict = .no ↔ ¬Member cfg pattern subject) := by
  obtain ⟨_,_,_,_,_,d,returned,answer⟩ :=
    (analyze_match_source_complete pin domain).admitted.mp grammar
  have fits := d.sufficient room timely
  exact ⟨_,returned,answer.definite.mpr fits,answer.yes.trans (and_iff_right fits),
    answer.no.trans (and_iff_right fits)⟩

theorem Detail.extension (pin : Fix04.PublicPin.load files = some p)
    (d : Detail files.nfa rs t cfg pattern subject tree g r out o)
    (domain : Domain rs u cfg pattern subject)
    (prefixReads : ∀ i < r.polls, nanos t.worker i = nanos u.worker i) :
    analyze files rs u cfg pattern subject =
      some (.ok (.inl (resultRecord cfg u.measured g u.worker subject r)), [.graph,.expression]) ∧
      ∃ later replay, Detail files.nfa rs u cfg pattern subject tree g r later replay := by
  obtain ⟨other,k,w,later,replay,d',returned,_⟩ :=
    (analyze_match_source_complete pin domain).admitted.mp d.grammar.grammar
  have sameTree := Except.ok.inj (d'.parsed.symm.trans d.parsed)
  subst other
  have sameGraph := Option.some.inj (d'.built.symm.trans d.built)
  subst k
  have transport : NfaProfile.Runs (invocation rs u.worker cfg g subject) r :=
    Clock.run_extension d.worker.model prefixReads
  have sameStop := Option.some.inj (d'.worker.model.symm.trans transport)
  subst w
  exact ⟨returned,later,replay,d'⟩

theorem Detail.same_report (pin : Fix04.PublicPin.load files = some p)
    (d : Detail files.nfa rs t cfg pattern subject tree g r out o)
    (domain : Domain rs u cfg pattern subject)
    (prefixReads : ∀ i < r.polls, nanos t.worker i = nanos u.worker i)
    (terminal : clock u.worker r.polls = clock t.worker r.polls)
    (otherPhases : u.measured = t.measured) :
    analyze files rs u cfg pattern subject =
      some (.ok (.inl (resultRecord cfg t.measured g t.worker subject r)), [.graph,.expression]) := by
  rw [(d.extension pin domain prefixReads).1,otherPhases]
  simp only [resultRecord, MatchRelG3RawNfa.observedRaw, terminal]

theorem Detail.replay (pin : Fix04.PublicPin.load files = some p)
    (d : Detail files.nfa rs t cfg pattern subject tree g r out o) :
    ∃ reads : Clock.Reads r.polls, reads.Agrees t.worker ∧
      out.trace.flatMap Timed.Action.reads = reads.events ∧
      ∀ u : Time, Domain rs u cfg pattern subject → u.measured = t.measured → reads.Agrees u.worker →
        analyze files rs u cfg pattern subject =
          some (.ok (.inl (resultRecord cfg t.measured g t.worker subject r)), [.graph,.expression]) := by
  obtain ⟨reads,h,events,_⟩ := d.worker.tape
  refine ⟨reads,h,events,?_⟩
  intro u domain same agree
  apply d.same_report pin domain _ _ same
  · intro i hi
    exact congrArg₂ Nat.sub ((h.2.1 ⟨i,hi⟩).trans (agree.2.1 ⟨i,hi⟩).symm)
      (h.1.trans agree.1.symm)
  · exact (Clock.compatible_extension d.worker.model h agree).2

end RegexRel.SourceMatch.Public
