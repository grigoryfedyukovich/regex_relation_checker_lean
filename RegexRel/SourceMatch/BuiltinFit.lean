module

public import RegexRel.SourceMatch.BuiltinReference
public import RegexRel.MatchRelG3Admitted

/-! Independent directional resource test. Even when a bounded run stops,
the profile continues to describe the ideal prefix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Builtin

open RustNfaArena (Resources Nfa NfaWF)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Analyze (captured contract captured_analyzer_refines)
open MatchRelG3Lift (Out Wire checked)
open MatchRelG3Measured (Hashes)
open MatchReport (RawResult Record)
open MatchCLI (Request)
open MatchSource (Samples)
open RegexConfig (Selection)
open Public (Time Domain)
open MatchRelG3Domain (Certified Receipt)
open MatchConfig (Job request)
open MatchRelG3Pipeline (params record_identified)
open RustPublicParsedMatch (sourceWord)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {ext : RegexConfig.Error → String} {j : Job} {sel : Selection} {r : Receipt}
  {rs : Resources} {t : Time} {cfg : NativeConfig} {pattern subject : String}

open MatchRelE3 (Profile)
open MatchOrient (worker mode)
open RustParserAnchors (eraseAnchors)

def Ideal (rs : Resources) (cfg : NativeConfig) (sel : Selection) (pattern subject : String)
    (tree : Parsed) (g : Nfa) (profile : Profile) : Prop :=
  ParserSites.parse cfg.policy pattern = .ok tree ∧
  RustNfaCompile.fromExpr rs (eraseAnchors tree.expr) = some g ∧
  MatchRelG1.idealProfile (worker sel.backend) rs g (eraseAnchors tree.expr)
    (mode sel.orientation) subject = some profile

def Enough (t : Time) (cfg : NativeConfig) (profile : Profile) : Prop :=
  profile.need ≤ cfg.cap.toNat ∧ ∀ i < profile.attempts,
    t.worker.stamps i - t.worker.start < cfg.deadline.toNat * 1000000

def Fit (rs : Resources) (t : Time) (cfg : NativeConfig) (sel : Selection)
    (pattern subject : String) : Prop :=
  ∃ tree g profile, Ideal rs cfg sel pattern subject tree g profile ∧ Enough t cfg profile

theorem Ideal.unique {x y : Parsed} {g k : Nfa} {a b : Profile}
    (u : Ideal rs cfg sel pattern subject x g a) (v : Ideal rs cfg sel pattern subject y k b) :
    x = y ∧ g = k ∧ a = b := by
  obtain rfl := Except.ok.inj (u.1.symm.trans v.1)
  obtain rfl := Option.some.inj (u.2.1.symm.trans v.2.1)
  exact ⟨rfl,rfl,Option.some.inj (u.2.2.symm.trans v.2.2)⟩

theorem Ideal.fit {tree g profile} (ok : Ideal rs cfg sel pattern subject tree g profile) :
    Fit rs t cfg sel pattern subject ↔ Enough t cfg profile := by
  constructor
  · rintro ⟨_,_,_,other,enough⟩
    exact (other.unique ok).2.2 ▸ enough
  · exact fun enough => ⟨_,_,_,ok,enough⟩

variable (cert : Certified ext j sel (session t sel) t.worker r)
  (args : request j r.config = cfg.request j.pattern j.subject)
include cert args

theorem ideal :
    Ideal j.rs cfg sel j.pattern j.subject r.analysis.tree r.analysis.graph r.analysis.profile := by
  have seen := cert.2.1.parsed
  rw [args] at seen
  exact ⟨seen,cert.2.1.compiled.1.1,cert.2.1.route.profile⟩

theorem fit_iff :
    Fit j.rs t cfg sel j.pattern j.subject ↔
      r.analysis.profile.Fits t.worker (request j r.config).cap (request j r.config).deadline := by
  rw [(ideal cert args).fit, ← MatchRelG3Admitted.fit_iff, MatchRelG3Admitted.Fit, args]
  rfl

theorem exact_record :
    MatchRelG1.PublicExact j.subject (Public.Member cfg j.pattern j.subject)
      (Fit j.rs t cfg sel j.pattern j.subject) r.analysis.observation.data r.analysis.raw := by
  rw [fit_iff cert args]
  have v := cert.2.1.route.exactVerdicts
  unfold MatchArena.source at v
  rw [args] at v ⊢
  exact v

theorem answer :
    Public.Answer (Fit j.rs t cfg sel j.pattern j.subject) (Public.Member cfg j.pattern j.subject)
      r.analysis.observation.data := by
  have v := exact_record cert args
  exact ⟨v.definite,v.yes,v.no,v.unknown⟩

theorem counters (fit : Fit j.rs t cfg sel j.pattern j.subject) :
    r.analysis.observation.data.counters.visited = r.analysis.profile.need ∧
    r.analysis.observation.data.counters.generated = r.analysis.profile.attempts :=
  cert.2.1.route.metered ((fit_iff cert args).mp fit)

theorem sufficient (states : j.subject.length + 1 ≤ cfg.cap.toNat)
    (early : ∀ i < j.subject.length, MatchSource.clock t.worker i < cfg.deadline.toNat) :
    Fit j.rs t cfg sel j.pattern j.subject := by
  apply (fit_iff cert args).mpr
  apply cert.2.1.route.conservative_fit cert.2.1.compiled.1.2.1
  · rw [args]; exact states
  · rw [args]; exact early

end RegexRel.SourceMatch.Builtin
