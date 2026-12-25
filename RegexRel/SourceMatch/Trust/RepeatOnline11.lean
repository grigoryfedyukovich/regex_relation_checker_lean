module

public import RegexRel.SourceMatch.Trust.RepeatReached11
public import RegexRel.SourceMatch.Trust.OnlineParser

/-! Install the checked braced continuation in the scoped cursor parser.
The successful atom returned by the preceding call supplies the only
body and position available to the repeat continuation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RepeatCaller11

open OnlineCuts (Plan Layer Scope after hold charge observe done)
open SourceMatch.Resource.FrontendLifetime.Grammar (Pending repeatBox indexBytes)
open RustParserRecursive (Parsed Sequence)
open RustAstAdapter (Expr)
open RegexSourceLanguage (Policy)
open MatchRelG3RawNfa (NativeConfig)
open ParserSites (Result)

def Program.continueAtom {rows : List String} (cert : Program rows) (cursor : CursorRoute.Image mir)
    (p : Policy) (s : ClassRoute.Ready) (x : Parsed) : Result (Expr × Nat) :=
  if OnlineCursorSteps.read cursor s x.next = some '{' then
    (cert.nativeRepeatAt p s.state.input x.expr x.next).getD (.error (ClassEntrySpans.abortAt s x.next))
  else OnlineCursorRepeat.repeatAt cursor.lexical.parser.base.quant cursor p s x.expr x.next

theorem Program.continue_atom_exact {rows : List String} (cert : Program rows)
    (im : ClassAllocation.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (fuel start : Nat) (scope : Scope) (x : Parsed) (bytes : Nat)
    (arrived : ((OnlineCuts.cursorLayer im.base.base p s
      (ClassLivePublicationRun.classPlan im p s) fuel).atom start scope).result = .ok (.ok (x,bytes))) :
    let cursor := im.base.base.norm.classes.sh.esc.cls.cursor
    cert.continueAtom cursor p s x =
      OnlineCursorRepeat.repeatAt cursor.lexical.parser.base.quant cursor p s x.expr x.next := by
  dsimp only
  rw [Program.continueAtom, OnlineCursorSteps.read_exact]
  split
  · rename_i opening
    rw [cert.native_reached_exact im p s fuel start scope x bytes arrived opening]
    rfl
  · rfl

def Program.cursorConcat {rows : List String} (cert : Program rows) (cursor : CursorRoute.Image mir)
    (p : Policy) (s : ClassRoute.Ready) (g : Layer) (v : Pending) (i : Nat) : Plan Sequence :=
  if OnlineCursorSteps.stopsConcat cursor s i then
    hold (.finalizing i v) (done .concatEnd i v.retained fun _ => ⟨[],i⟩)
  else
    after (hold (.concat i v) (g.atom i)) fun x bytes =>
    after (hold (.concat i v) (charge .repeat i bytes fun _ =>
      (cert.continueAtom cursor p s x).map
        fun (body,j) => (body,j,bytes + repeatBox x.next j))) fun (body,j,kept) _ =>
    after (observe (.concatPush v kept) j (v.pushPeak kept)
      fun _ => g.concat (v.push kept) j) fun tail total =>
      done .concatReturn i total fun _ => ⟨body :: tail.expressions,tail.next⟩

theorem Program.cursor_concat_exact {rows : List String} (cert : Program rows)
    (im : ClassAllocation.Image mir) (p : Policy) (s : ClassRoute.Ready) (fuel : Nat)
    (v : Pending) (i : Nat) :
    let cursor := im.base.base.norm.classes.sh.esc.cls.cursor
    let g := OnlineCuts.cursorLayer im.base.base p s (ClassLivePublicationRun.classPlan im p s) fuel
    cert.cursorConcat cursor p s g v i = OnlineCuts.cursorConcat cursor p s g v i := by
  dsimp only
  funext scope
  rw [Program.cursorConcat, OnlineCuts.cursorConcat]
  split
  · rfl
  · let atomScope := scope.push (.concat i v)
    let g := OnlineCuts.cursorLayer im.base.base p s (ClassLivePublicationRun.classPlan im p s) fuel
    cases arrived : (g.atom i atomScope).result with
    | error refusal =>
      simp only [after, hold, OnlineCuts.chain, show
        ((OnlineCuts.cursorLayer im.base.base p s
          (ClassLivePublicationRun.classPlan im p s) fuel).atom i (scope.push (.concat i v))).result =
          .error refusal from arrived]
    | ok output =>
      cases output with
      | error fault =>
        simp only [after, hold, OnlineCuts.chain, show
          ((OnlineCuts.cursorLayer im.base.base p s
            (ClassLivePublicationRun.classPlan im p s) fuel).atom i (scope.push (.concat i v))).result =
            .ok (.error fault) from arrived]
      | ok payload =>
        rcases payload with ⟨x,bytes⟩
        simp only [after, hold, OnlineCuts.chain, show
          ((OnlineCuts.cursorLayer im.base.base p s
            (ClassLivePublicationRun.classPlan im p s) fuel).atom i (scope.push (.concat i v))).result =
            .ok (.ok (x,bytes)) from arrived]
        rw [cert.continue_atom_exact im p s fuel i atomScope x bytes arrived]

/-- Only the repeat continuation changes. Each new concat layer gets
its atom, alternates and recursive calls from the same cursor layer. -/
def Program.cursorLayer {rows : List String} (cert : Program rows)
    (im : ClassAllocation.Image mir) (p : Policy) (s : ClassRoute.Ready) : Nat → Layer
  | 0 => OnlineCuts.cursorLayer im.base.base p s (ClassLivePublicationRun.classPlan im p s) 0
  | fuel + 1 =>
    let prev := cert.cursorLayer im p s fuel
    let cursor := im.base.base.norm.classes.sh.esc.cls.cursor
    ⟨OnlineCuts.cursorAtom im.base.base p s (ClassLivePublicationRun.classPlan im p s) prev.alt,
      cert.cursorConcat cursor p s prev, OnlineCuts.cursorBranches cursor s prev, OnlineCuts.cursorAlt s prev⟩

theorem Program.cursor_layer_exact {rows : List String} (cert : Program rows)
    (im : ClassAllocation.Image mir) (p : Policy) (s : ClassRoute.Ready) (fuel : Nat) :
    cert.cursorLayer im p s fuel =
      OnlineCuts.cursorLayer im.base.base p s (ClassLivePublicationRun.classPlan im p s) fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel previous =>
    rw [Program.cursorLayer, OnlineCuts.cursorLayer, previous]
    dsimp only
    congr 1
    funext v i
    exact cert.cursor_concat_exact im p s fuel v i

/-- Public-parser plan with the admitted native repeat continuation. -/
def Program.plan {rows : List String} (cert : Program rows) (c : NestedParserStorage.Certificate files)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) : Plan Parsed :=
  let im := ParserClassAllocation.classImage c.base
  observe .collect 0 (2 * indexBytes text) fun _ =>
    let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text width
    let g := cert.cursorLayer im cfg.policy s (6 * (s.state.entries.length + 1))
    hold (.cursor (indexBytes text)) (after (g.alt 0) fun t bytes =>
      charge .finish t.next bytes fun _ =>
        OnlineCursorSteps.complete im.base.base.norm.classes.sh.esc.cls.cursor s t >>= ParserSites.anchor)

theorem Program.plan_exact {rows : List String} (cert : Program rows) (c : NestedParserStorage.Certificate files)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) :
    cert.plan c cfg text width = OnlineParser.plan c cfg text width := by
  simp only [Program.plan, OnlineParser.plan, cert.cursor_layer_exact]

def Program.run {rows : List String} (cert : Program rows) (c : NestedParserStorage.Certificate files)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    OnlineCuts.Ledger OnlineParser.Answer :=
  cert.plan c cfg text width ⟨room,held,[]⟩

theorem Program.run_exact {rows : List String} (cert : Program rows) (c : NestedParserStorage.Certificate files)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    cert.run c cfg text width room held = OnlineParser.run c cfg text width room held :=
  congrFun (cert.plan_exact c cfg text width) ⟨room,held,[]⟩

end RegexRel.SourceMatch.Trust.RepeatCaller11
