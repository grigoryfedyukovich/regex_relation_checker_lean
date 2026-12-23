module
public import RegexRel.SourceMatch.Trust.SiteVectors
public import RegexRel.SourceMatch.Trust.SiteAtom

/-! Concatenate the costs of the actual child runs in source order.
Splitting at the first failed child suppresses every later continuation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.SiteGrammar
open SiteSteps (Env)
open RecursiveCleanup (Event)
open ClassLiveReceipt (Receipt follow)
open ParserClassTimeline (Cut)
variable {mir : String}

theorem chain (c : Env mir) (a b : List RecursiveCleanup.Event) (k : Unit → Receipt α) :
    c.walk (a ++ b) k = c.walk a (fun _ => c.walk b k) := by
  rw [Env.walk_exact,List.flatMap_append,ClassLiveReceipt.follow_append,Env.walk_exact,Env.walk_exact]

theorem nested_refusal (c : Env mir) (first child after : List RecursiveCleanup.Event)
    (passed : (first.flatMap c.cost).find? c.fails = none) (cut : Cut)
    (stop : (child.flatMap c.cost).find? c.fails = some cut) (k : Unit → Receipt α) :
    c.walk (first ++ child ++ after) k =
      ⟨first.flatMap c.cost ++ (child.flatMap c.cost).takeWhile (fun op => !c.fails op),.error cut⟩ := by
  rw [List.append_assoc,chain,chain,Env.walk_exact,ClassLiveReceipt.follow_admission _ _ passed,
    Env.walk_exact,ClassLiveReceipt.follow_refusal _ _ _ stop]
  rfl

theorem paid_prefix (c : Env mir) (events : List RecursiveCleanup.Event) (k : Unit → Receipt α)
    (ok : (events.flatMap c.cost).find? c.fails = none) :
    (c.walk events k).admitted = events.flatMap c.cost ++ (k ()).admitted ∧
    (c.walk events k).output = (k ()).output := by
  rw [Env.walk_exact,ClassLiveReceipt.follow_admission _ _ ok]
  exact ⟨rfl,rfl⟩

theorem source {files : PublicPin.Files} (p : ParserClassTimeline.Certificate files)
    (limits : ParserAllocation.Site → Nat) (bytes : Nat) (cfg : MatchRelG3RawNfa.NativeConfig)
    (text : String) (w : text.utf8ByteSize < 2^64) (out : ParserCleanup.Result RustParserRecursive.Parsed)
    (paid : List Cut) (ran : SiteSteps.run p limits bytes cfg text = some ⟨.ok out,paid⟩) :
    out.output = Parse.run cfg text ∧ ∀ op ∈ paid, ParserClassTimeline.denied limits bytes op = false := by
  rw [SiteSteps.run_exact] at ran
  exact ParserClassTimeline.run_source p limits bytes cfg text w out paid ran
end RegexRel.SourceMatch.Trust.SiteGrammar
