module

public import RegexRel.MatchRelG3Reply
public import RegexRel.MatchRelG3CliControlRender
public import RegexRel.MatchRelA4PrettyJson

@[expose] public section
namespace RegexRel.MatchRelG3Process
open MatchConfig (Job Checked)
open MatchCLI (Reply Process elapsed)
open MatchOrient (Run)
open MatchSource (Samples)
open MatchRelG3Domain (Receipt Admissible Certified)
open MatchRelG3Linked (Linked)
open MatchRelG3Measured (Hashes)
open MatchRelG3CliControl (AnalysisError executableMatchReply)
open MatchRelA4PrettyJson (prettyCall)
open MatchRelG3Reply (checkedReply)

variable {ext : RegexConfig.Error → String} {j : Job} {sel : RegexConfig.Selection}
  {u : Run} {samples : Samples} {r : Receipt}

def output (j : Job) (c : Checked) (header : ByteArray) (sel : RegexConfig.Selection)
    (json : Bool) (reply : Reply) : Process :=
  ⟨MatchCLI.exitCode (MatchConfig.policy c j.rule) (MatchCLI.status reply),
    header ++ (if json then MatchRelF3.jsonBytes sel.backend (MatchOrient.mode sel.orientation) reply
      else MatchText.bytes j.stats reply), ByteArray.empty⟩

theorem json_printed (sel : RegexConfig.Selection) (reply : Reply) (old : Nat) :
    MatchRelG3CliControl.jsonOutput prettyCall sel.backend (MatchOrient.mode sel.orientation) reply old =
      if elapsed (.result reply) < 2 ^ 128 then
        some (.ok (MatchRelF3.jsonBytes sel.backend (MatchOrient.mode sel.orientation) reply))
      else none := by
  rw [MatchRelG3CliControl.jsonOutput, MatchRelA4PrettyJson.pretty_json_process_exact]
  split <;> rfl

/-- Controller law for a partial analysis. The old counter affects the draft.
It does not affect the final JSON fields or the selected process status. -/
theorem dispatched (json : Bool) (sel : RegexConfig.Selection) (old : Nat)
    (analyze : Checked → Option (Except AnalysisError Reply)) (debug : List String)
    {c : Checked} {header : ByteArray} {reply : Reply} {initial render : Nat}
    (started : MatchConfig.startup ext j = .ok (c,header))
    (analyzed : analyze c = if initial < 2^128 then some (.ok reply) else none)
    (time : elapsed (.result reply) = initial + render) :
    executableMatchReply ext j json sel old prettyCall analyze debug =
      if initial + render < 2^128 then some (output j c header sel json reply) else none := by
  unfold executableMatchReply
  rw [MatchRelG3CliControl.executable_match_process, started]
  by_cases before : initial < 2^128
  · rw [ite_eq_left before] at analyzed
    simp only [analyzed, Option.bind_eq_bind, Option.bind_some, MatchRelG3CliControl.text_output_exact,
      json_printed, time]
    cases json <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> rfl
  · rw [ite_eq_right before] at analyzed
    have late : ¬ initial + render < 2^128 := fun lt => before (Nat.lt_of_le_of_lt (Nat.le_add_right ..) lt)
    simp only [analyzed, Option.bind_eq_bind, Option.bind_none, ite_eq_right late]

def execute (h : Hashes) (ext : RegexConfig.Error → String) (j : Job) (sel : RegexConfig.Selection)
    (u : Run) (samples : Samples) (json : Bool) (old : Nat) : Option Process :=
  executableMatchReply ext j json sel old prettyCall
    (fun c => (checkedReply h j c sel u samples).map Except.ok) []

def published (j : Job) (sel : RegexConfig.Selection) (u : Run) (r : Receipt) (json : Bool) :=
  if r.analysis.observation.data.total + u.t.renderingMs < 2^128 then
    some (output j r.config r.header sel json (.normal (r.analysis.document j r.config u))) else none

theorem process_exact (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (cert : Certified ext j sel u samples r) (h : Hashes) (json : Bool) (old : Nat) :
    execute h ext j sel u samples json old = published j sel u r json := by
  refine dispatched json sel old (fun c => (checkedReply h j c sel u samples).map Except.ok)
    [] cert.1 ?_ (MatchRelG3Reply.total_decomposition platform typed cert)
  rw [MatchRelG3Reply.checked_reply_exact platform typed target addressable cert]
  split <;> rfl

/-- The typed job, external readings and selected route suffice. The same
unique receipt governs the linked validator, all bucket layouts, the two
public formats and every stale rendering field of the draft. -/
theorem match_release_process (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (ext : RegexConfig.Error → String) (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :
    Admissible ext j ↔ ∃! r, Certified ext j sel u samples r ∧ Linked j r ∧
      ∀ h json old, execute h ext j sel u samples json old = published j sel u r json := by
  constructor
  · intro admitted
    obtain ⟨x,⟨certificate,linked⟩,one⟩ :=
      (MatchRelG3Linked.match_release_linked platform typed ext sel u samples).mp admitted
    exact ⟨x,⟨certificate,linked,process_exact platform typed target addressable certificate⟩,
      fun y hy => one y ⟨hy.1,hy.2.1⟩⟩
  · rintro ⟨x,⟨certificate,_,_⟩,_⟩
    exact ⟨x.config,x.header,certificate.1,
      MatchRelG3Domain.receipt_implies_admission platform typed certificate.1 certificate.2.1⟩

end RegexRel.MatchRelG3Process
