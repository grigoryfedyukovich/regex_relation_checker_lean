module

public import RegexRel.SourceMatch.Orient
public import RegexRel.SourceMatch.BuiltinWorkers

/-!
# Concrete typed services

The same public preflight suffices after orientation. The inner call
runs on the directed pair. Report construction and replay retain the
original arguments. The worker is total here even with a zero raw cap
or deadline. This does not assert that it always decides membership.
-/

@[expose] public section

namespace RegexRel.SourceMatch.Orient

open RustNfaArena (Nfa Resources NfaWF)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3SinglePass (oriented terminal_selected)
open MatchRelG3Execution (methods methods_eq)
open MatchRelC1ReverseSeed (routedWF)
open MatchOrient (send Mode mode worker Guarantee)
open MatchSource (Samples clock limits)
open MatchRelG1 (terminalPoll)
open Public (Domain Time)
open RegexConfig (Selection)
open Builtin (workers hashes services)
open MatchReport (RawResult Record)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
    {rs : Resources} {cfg : NativeConfig} {pattern s : String} {tree : Parsed}
    {g : Nfa} {sel : Selection} {t : Time}

theorem directed_domain (domain : Domain rs t cfg pattern s) (m : Mode) :
    Domain rs t cfg pattern (send m s) := by
  refine ⟨domain.machine,domain.parser,?_,?_,?_,domain.room⟩
  · rw [send_bytes]; exact domain.subjectBytes
  · rw [length_send]; exact domain.capacity
  · rw [length_send]; exact domain.time

theorem builtin_dispatch (pin : BuiltinPin.load files = some p)
    (domain : Domain rs t cfg pattern s) (sel : Selection)
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree) :
    ∃ g, Build.run rs tree = some g ∧
      Evidence files.publicFiles.nfa rs cfg pattern s sel tree g (workers hashes rs t.worker) :=
  oriented_dispatch_preserves_input (BuiltinPin.nfa_bound pin) domain.machine parsed
    (domain.room _ parsed) domain.subjectBytes sel _

theorem Evidence.platform (ev : Evidence files.publicFiles.nfa rs cfg pattern s sel tree g
    (workers hashes rs t.worker)) (domain : Domain rs t cfg pattern s) :
    let f := frame sel tree g s (cfg.request pattern s)
    Platform rs (Public.invocation rs t.worker cfg f.graph f.subject) 32 :=
  (directed_domain domain (mode sel.orientation)).platform
    (routedWF ev.valid _) (routed_plan ev.valid ev.plan _)

/-- Concrete methods agree with the single-pass worker on the original
parser operand, without an anchor-erasure step. -/
theorem single_pass (pin : BuiltinPin.load files = some p) (wf : NfaWF rs g)
    (len : s.length < 2^64) (sel : Selection) (tree : Parsed) (pattern : String)
    (cfg : NativeConfig) (t : Time) :
    (services rs t cfg).dispatch sel tree g s (cfg.request pattern s) =
      oriented rs t.worker (worker sel.backend) (mode sel.orientation) tree.expr g s
        cfg.cap.toNat cfg.deadline.toNat := by
  let q := cfg.request pattern s
  change dispatch (workers hashes rs t.worker) sel tree g s q = _
  rw [dispatch_congr _ (methods hashes rs t.worker) rs sel tree g s q wf len
    (fun k ok _ u width => Builtin.nfa_eq pin hashes t.worker k ok u width q)
    (funext fun e => funext fun u => funext (Brzo.run_eq hashes rs t.worker e u))
    (funext fun e => funext fun u => funext (Anti.run_eq hashes rs t.worker e u)),
    dispatch_exact _ sel tree g s q wf, methods_eq]
  have directed := routedWF wf (mode sel.orientation)
  have width : (send (mode sel.orientation) s).length < 2^64 := by rw [length_send]; exact len
  rw [MatchRelG3Recursive.methods_exact hashes rs t.worker _ _ _ _ _ directed width
    cfg.cap.toNat_lt cfg.deadline.toNat_lt]
  rfl

theorem poll_total (wf : NfaWF rs g) (samples : Samples)
    (impl : RustPublicMembership.Implementation) (m : Mode)
    (e : RustAstAdapter.Expr) (s : String) (cap deadline : Nat) :
    ∃ k, terminalPoll impl rs g e m s cap deadline samples = some k := by
  cases impl with
  | derivative | antimirov => exact ⟨_,rfl⟩
  | nfa =>
    have directed := routedWF wf m
    obtain ⟨r,run⟩ := RustNfaMatch.run_total (cap := cap) (deadline := deadline)
      (clock := clock samples) (word := sourceWord (send m s)) directed directed.stateSlots
    refine ⟨r.polls,?_⟩
    rw [terminalPoll, MatchRelC4.oriented_run_eq_list wf]
    exact congrArg (Option.map RustNfaMatch.Report.polls) run

/-- The terminal clock read is selected by the routed execution itself.
This certificate covers width, counters, original witness identity, and
semantic agreement for any definite answer. -/
theorem worker_result (pin : BuiltinPin.load files = some p)
    (domain : Domain rs t cfg pattern s) (sel : Selection)
    (parsed : ParserSites.parse cfg.policy pattern = .ok tree) (built : Build.run rs tree = some g) :
    ∃ k out,
      terminalPoll (worker sel.backend) rs g tree.expr (mode sel.orientation) s
        cfg.cap.toNat cfg.deadline.toNat t.worker = some k ∧
      (services rs t cfg).dispatch sel tree g s (cfg.request pattern s) = some out ∧
      Guarantee (RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList)
        (limits cfg.cap.toNat cfg.deadline.toNat t.worker) s (clock t.worker k) out ∧
      (0 < cfg.cap.toNat → out.visited ≤ cfg.cap.toNat) := by
  rw [Build.run, Build.fromExpr_eq] at built
  have wf := (MatchArena.built built).1
  obtain ⟨k,poll⟩ := poll_total wf t.worker (worker sel.backend) (mode sel.orientation)
    tree.expr s cfg.cap.toNat cfg.deadline.toNat
  obtain ⟨out,run,correct,cap⟩ := MatchArena.worker_ok built (worker sel.backend)
    (mode sel.orientation) (limits cfg.cap.toNat cfg.deadline.toNat t.worker) s (clock t.worker k)
  rw [(MatchRelG3RawNfa.native_parse_sound cfg pattern tree parsed).2] at correct
  have width := domain.scalarWidth
  rw [MatchSubjectIdentity.source_length] at width
  exact ⟨k,out,poll,(single_pass pin wf width sel tree pattern cfg t).trans
    ((terminal_selected wf poll).trans run),correct,cap⟩

theorem report_operands (rs : Resources) (t : Time) (cfg : NativeConfig) (sel : Selection)
    (tree : Parsed) (g : Nfa) (pattern s : String) (out : RawResult) (parse build : Nat) (r : Record) :
    let q := cfg.request pattern s
    let f := frame sel tree g s q
    (services rs t cfg).report f.original f.input out f.config parse build sel =
      (MatchRelA4BaseReport.executeWithBase MatchRelA4MatchReport.capturedReport
        (MatchRelG3Measured.metadata sel q) g s out cfg.settings parse build sel).map Sum.inl ∧
    (services rs t cfg).validate (.inl r) f.original f.input =
      (Report.validate Public.methods t.measured g rs.stateSlots s r).map MatchRelG3Lift.checked := by
  dsimp only
  rw [← runtime_eq]
  exact ⟨rfl,rfl⟩

end RegexRel.SourceMatch.Orient
