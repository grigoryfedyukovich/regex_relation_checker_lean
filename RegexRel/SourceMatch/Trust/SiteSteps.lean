module
public import RegexRel.SourceMatch.Trust.ClassLiveReceipt

/-! Interpret the allocation markers of the checked grammar in execution
order. The initial cursor allocation and each later operation guard the
continuation which produces the parser result. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.SiteSteps

open ClassLiveReceipt (Receipt issue follow)
open ParserAllocation (Site)
open ParserClassTimeline (Cut denied eventCuts cuts grammar finish Certificate)
open MatchRelB2MirEndpoint (defaultAddress)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open RecursiveCleanup (Event)

structure Env (mir : String) where
  im : ClassAllocation.Image mir
  p : RegexSourceLanguage.Policy
  s : ClassRoute.Ready
  limits : Site → Nat
  bytes : Nat

variable {mir : String} {files : PublicPin.Files}

def Env.cost (c : Env mir) := eventCuts c.im defaultAddress c.p c.s c.bytes

def Env.fails (c : Env mir) := denied c.limits c.bytes

def Env.walk (c : Env mir) : List RecursiveCleanup.Event → (Unit → Receipt α) → Receipt α
  | [], k => k ()
  | e :: es, k => (follow c.fails (c.cost e) (.pure ())).bind (fun _ => c.walk es k)

theorem Env.walk_exact (c : Env mir) (xs : List RecursiveCleanup.Event) (k : Unit → Receipt α) :
    c.walk xs k = follow c.fails (xs.flatMap c.cost) (k ()) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [walk,ClassLiveReceipt.follow_bind,List.flatMap_cons,ClassLiveReceipt.follow_append]
    simp only [Receipt.bind,Receipt.pure,Receipt.prepend,List.nil_append,ih]

abbrev Answer := Option (ParserCleanup.Result Parsed)

def enter (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) : Receipt Answer :=
  issue (denied limits bytes) (.parser ⟨.cursorCollect,text.length⟩) fun _ =>
    let im := ParserClassAllocation.classImage c.base
    let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text width
    let env : Env _ := ⟨im,cfg.policy,s,limits,bytes⟩
    let root := c.base.base.base
    let traced := grammar root.recursive im defaultAddress cfg.policy s
    env.walk traced.events fun _ => .pure (finish root.parserExit im s traced.output)

theorem enter_exact (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) :
    let im := ParserClassAllocation.classImage c.base
    let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text width
    let root := c.base.base.base
    let traced := grammar root.recursive im defaultAddress cfg.policy s
    enter c limits bytes cfg text width = follow (denied limits bytes) (cuts im cfg s bytes traced)
      (.pure (finish root.parserExit im s traced.output)) := by
  dsimp only
  have count : (ClassRoute.boot (ParserClassAllocation.classImage c.base).base.base.norm.classes.sh.esc.cls
      text width).state.entries.length = text.length := by
    rw [ClassRoute.Ready.entries,Parse.count,ClassRoute.boot_exact]
    exact String.length_toList
  simp only [enter,cuts,follow,count,Env.walk_exact,Env.fails,Env.cost]

def lower (r : Receipt Answer) : Option ParserClassTimeline.Receipt :=
  match r.output with
  | .error cut => some ⟨.error cut,r.admitted⟩
  | .ok out => out.map (fun x => ⟨.ok x,r.admitted⟩)

def run (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (cfg : NativeConfig) (text : String) : Option ParserClassTimeline.Receipt :=
  if width : text.utf8ByteSize < 2^64 then lower (enter c limits bytes cfg text width) else none

theorem run_exact (c : Certificate files) (limits : Site → Nat) (bytes : Nat)
    (cfg : NativeConfig) (text : String) :
    run c limits bytes cfg text = ParserClassTimeline.run c limits bytes cfg text := by
  unfold run ParserClassTimeline.run
  split
  · rw [enter_exact,ClassLiveReceipt.follow_find]
    dsimp only
    split
    · rename_i flag; rw [flag]; rfl
    · rename_i flag; rw [flag]; simp only [lower,Receipt.prepend,Receipt.pure,List.append_nil]
      generalize finish _ _ _ _ = x
      cases x <;> rfl
  · rfl

end RegexRel.SourceMatch.Trust.SiteSteps
