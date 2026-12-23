module
public import RegexRel.SourceMatch.Trust.JournalAtom
public import RegexRel.SourceMatch.Trust.SiteMatch

/-! Journal the parser allocation trace. Cursor refusal bypasses the
trace producer. Otherwise each operation controls the next call. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.JournalLayer
open Journal (Receipt Context issue)
open SiteSteps (Env)
open RecursiveCleanup (Event)
open ClassLiveReceipt (follow)
open MatchRelG3RawNfa (NativeConfig)
open ParserAllocation (Site)
open ParserClassTimeline (Cut denied)
open MatchRelB2MirEndpoint (defaultAddress)
open SiteMatch (Certificate reference)
variable {mir : String} {files : PublicPin.Files}

def collect (c : Env mir) (parents : List Context) : List RecursiveCleanup.Event → (Unit → Receipt α) → Receipt α
  | [], k => k ()
  | e :: es, k => JournalAtom.charge c parents e (fun _ => collect c parents es k)

theorem collect_exact (c : Env mir) (parents : List Context) (es : List RecursiveCleanup.Event)
    (k : Unit → Receipt α) :
    (collect c parents es k).erase = follow c.fails (es.flatMap c.cost) (k ()).erase := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [collect,JournalAtom.charge_exact,List.flatMap_cons,ClassLiveReceipt.follow_append,ih]

def dispatch (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (w : text.utf8ByteSize < 2^64) (k : Unit → Receipt α) : Receipt α :=
  issue (denied limits bytes) [] (.parser ⟨.cursorCollect,text.length⟩) fun _ =>
    let im := ParserClassAllocation.classImage c.parser.base
    let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text w
    let env : Env _ := ⟨im,cfg.policy,s,limits,bytes⟩
    let traced := ParserClassTimeline.grammar c.frame.base.base.recursive im defaultAddress cfg.policy s
    collect env [] traced.events k

theorem dispatched (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (w : text.utf8ByteSize < 2^64) (k : Unit → Receipt α) :
    (dispatch c limits bytes cfg text w k).erase =
      follow (denied limits bytes) (reference c bytes cfg text w) (k ()).erase := by
  let im := ParserClassAllocation.classImage c.parser.base
  let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text w
  have count : s.state.entries.length = text.length := by
    rw [s.entries,Parse.count]
    unfold s
    rw [ClassRoute.boot_exact]
    exact String.length_toList
  rw [dispatch,reference,ParserClassTimeline.cuts]
  dsimp only
  erw [count]
  simp only [follow,issue,ClassLiveReceipt.issue]
  split
  · rfl
  · rw [Receipt.erase_prepend,collect_exact]
    rfl

theorem cursor_stop (c : Certificate files) (limits : Site → Nat) (bytes : Nat) (cfg : NativeConfig)
    (text : String) (w : text.utf8ByteSize < 2^64) (k : Unit → Receipt α)
    (short : limits .cursorCollect < text.length) :
    dispatch c limits bytes cfg text w k =
      ⟨[],.error ⟨.parser ⟨.cursorCollect,text.length⟩,[.cursor]⟩⟩ := by
  simp [dispatch,issue,denied,short,Journal.context]
end RegexRel.SourceMatch.Trust.JournalLayer
