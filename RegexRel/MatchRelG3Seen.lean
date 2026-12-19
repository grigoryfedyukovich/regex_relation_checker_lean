module

public import RegexRel.MatchRelC3SeenWorker
public import RegexRel.MatchRelG3TwoMaps

@[expose] public section
namespace RegexRel.MatchRelG3Seen

open MatchRelG3LiveMaps (MapSeed)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open MatchRelD1MirInit (EdgeKey)
open MatchRelG3NativeModel (Address)
open MatchRelG3Measured (Hashes)
open MatchRelG3Dispatch (WorkerCalls)
open RustNfaArena (Resources)
open MatchConfig (Job Checked)
open MatchCLI (Request)
open MatchSource (Samples)
open MatchOrient (Run)

def methods {B A T S : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (seen : MatchRelC3Seen.Calls S) (a : Address)
    (h : Hashes) (rs : Resources) (samples : Samples) : WorkerCalls Request :=
  {MatchRelG3TwoMaps.methods brz anti outer a.value h rs samples with
    nfa := fun graph subject q =>
      MatchRelC3Seen.raw seen ⟨graph, rs.stateSlots, q.cap, q.deadline, subject, samples⟩}

theorem methods_eq {B A T S : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (seen : MatchRelC3Seen.Calls S) (laws : MatchRelC3Seen.Laws seen)
    (a : Address) (h : Hashes) (rs : Resources) (samples : Samples) :
    methods brz anti outer seen a h rs samples = MatchRelG3TwoMaps.methods brz anti outer a.value h rs samples := by
  have same : (fun graph subject (q : Request) =>
      MatchRelC3Seen.raw seen ⟨graph, rs.stateSlots, q.cap, q.deadline, subject, samples⟩) =
        (MatchRelG3TwoMaps.methods brz anti outer a.value h rs samples).nfa := by
    funext graph subject q
    exact MatchRelC3Seen.raw_exact seen laws ⟨graph, rs.stateSlots, q.cap, q.deadline, subject, samples⟩
  unfold methods
  rw [same]

def analyze {B A T S : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (seen : MatchRelC3Seen.Calls S) (a : Address) (h : Hashes)
    (j : Job) (c : Checked) (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :=
  MatchRelG3NativeLive.analyzeWith a (methods brz anti outer seen a h j.rs samples) j c sel u

theorem analyze_eq {B A T S : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (seen : MatchRelC3Seen.Calls S) (laws : MatchRelC3Seen.Laws seen)
    (a : Address) (h : Hashes) (j : Job) (c : Checked) (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :
    analyze brz anti outer seen a h j c sel u samples = MatchRelG3NativeModel.analyze a h j c sel u samples := by
  unfold analyze
  rw [methods_eq brz anti outer seen laws]
  exact MatchRelG3TwoMaps.analyze_eq brz anti outer a h j c sel u samples

end RegexRel.MatchRelG3Seen
