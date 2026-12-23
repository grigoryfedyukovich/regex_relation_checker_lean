module
public import RegexRel.SourceMatch.Trust.ScopedAtom
public import RegexRel.SourceMatch.Trust.NativeQuantFuel

/-! A preflight interpreter for the parser timeline. Class calls check
their own live scanner. The unrestricted native parser is entered only
once every request passes. This two-pass model does not establish
single-pass interruption of the native parser. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.ScopedFrames
open ClassLiveReceipt (Receipt issue follow)
open SiteSteps (Env)
open MatchRelB2MirEndpoint (defaultAddress)
open ParserClassTimeline (Cut)
open RecursiveCleanup (Event)
open ParserReleases (Program)
variable {mir : String}

structure Context (mir : String) extends Env mir where
  program : Program
  decoded : ParserReleases.decode mir = some program
  image : ParserFrames.Image mir
  same : image.base.charset = im.base.base
  code : NativeQuantSpan.Code mir

def step (c : Context mir) (event : RecursiveCleanup.Event) (k : Unit → Receipt α) : Receipt α :=
  match event with
  | ⟨.pop,16,⟨.classPublished,i⟩⟩ => memberCall c.toEnv c.program c.image.faults i k
  | ⟨.transfer,55,⟨.repeatAtom,1⟩⟩ => repeatBox c.toEnv k
  | ⟨.transfer,13,⟨.catItems,n⟩⟩ => concatSlot c.toEnv n k
  | ⟨.transfer,1,⟨.altSeed,n⟩⟩ => seed c.toEnv n k
  | ⟨.transfer,20,⟨.altItems,n⟩⟩ => arm c.toEnv n k
  | e => c.toEnv.walk [e] k

theorem step_exact (c : Context mir) (e : RecursiveCleanup.Event) (k : Unit → Receipt α) :
    step c e k = follow c.fails (c.cost e) (k ()) := by
  unfold step
  split
  · exact memberCall_exact _ c.decoded _ _ _
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [Env.walk_exact,List.flatMap_cons,List.flatMap_nil,List.append_nil]

def reserve (c : Context mir) : List RecursiveCleanup.Event → (Unit → Receipt α) → Receipt α
  | [], k => k ()
  | e :: events, k => step c e (fun _ => reserve c events k)

theorem reserve_exact (c : Context mir) (events : List RecursiveCleanup.Event) (k : Unit → Receipt α) :
    reserve c events k = follow c.fails (events.flatMap c.cost) (k ()) := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    rw [reserve,step_exact,List.flatMap_cons,ClassLiveReceipt.follow_append,ih]

abbrev empty := NestedFuel.empty

def requests (c : Context mir) :=
  (ParserClassTimeline.grammar RecursiveCleanup.canonical c.im defaultAddress c.p c.s).events

def grammar (base : NestedFrames.Layer) (c : Context mir) : Receipt NestedFrames.Attempt :=
  reserve c (requests c) fun _ =>
    .pure (NativeQuantFuel.grammar c.code base c.program c.image c.p
      (NestedFuel.bracket c.program c.image c.im.base c.p) c.s)

def spec (c : Context mir) (out : α) :=
  follow c.fails ((requests c).flatMap c.cost) (Receipt.pure out)

theorem spec_bind (c : Context mir) (out : α) (k : α → Receipt β) :
    (spec c out).bind k = follow c.fails ((requests c).flatMap c.cost) (k out) := by
  rw [spec,ClassLiveReceipt.follow_bind]
  simp only [Receipt.bind,Receipt.pure,Receipt.prepend,List.nil_append]

theorem grammar_exact (base : NestedFrames.Layer) (c : Context mir) (start : c.s.state.pos = 0) :
    grammar base c = spec c (NestedFuel.grammar base c.program c.image c.p
      (NestedFuel.bracket c.program c.image c.im.base c.p) c.s) := by
  have cls : NestedFrames.BracketSpec c.im.base c.p
      (NestedFuel.bracket c.program c.image c.im.base c.p) := by
    rw [NestedFuel.bracket_exact]
    exact ClassFrames.erase_run c.program c.decoded c.im.base defaultAddress c.p
  rw [grammar,reserve_exact,NativeQuantFuel.grammar_exact _ _ c.decoded _ _ c.same _ _ cls _ start]
  rfl
end RegexRel.SourceMatch.Trust.ScopedFrames
