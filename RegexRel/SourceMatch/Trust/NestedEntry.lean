module

public import RegexRel.SourceMatch.Trust.NativeVectorFrames
public import RegexRel.SourceMatch.Trust.ClassFrames

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedEntry

open MatchRelB2MirEndpoint (defaultAddress)
open MatchRelG3RawNfa (NativeConfig)
open ParserFrames (Image)
open RegexSourceLanguage (Policy)
open NestedFrames (Brackets Receipt)
open ParserReleases (Program)

variable {mir : String}

def parseWith (program : Program) (im : Image mir) (bracket : Brackets)
    (hint : HintOwnership.Certificate mir) (p : Policy) (text : String) : Option Receipt :=
  if width : text.utf8ByteSize < 2^64 then do
    let s := ClassRoute.boot im.base.charset.norm.classes.sh.esc.cls text width
    let (answer,log) ← NativeVectorFrames.grammar program im p bracket s
    NestedFrames.complete hint log (LeafRootDiagnostics.finish program im s answer)
  else none

def parse (program : Program) (im : Image mir) (cl : ClassCleanup.Image mir)
    (hint : HintOwnership.Certificate mir) (p : Policy) (text : String) : Option Receipt :=
  parseWith program im (ClassFrames.run program cl defaultAddress p) hint p text

private theorem complete_exact (hint : HintOwnership.Certificate mir) (trace : NestedFrames.Trace)
    (out : Option (ParserCleanup.Result RustParserRecursive.Parsed)) :
    (NestedFrames.complete hint trace out).map Receipt.visible = (do
      let root ← out
      match root.output with
      | .ok _ => return ⟨root,trace.events⟩
      | .error e =>
        let hinted ← (HintOwnership.apply hint.program e).map Prod.fst
        return ⟨{root with output := .error hinted},trace.events⟩) := by
  cases out with
  | none => rfl
  | some root =>
    cases root with
    | mk answer drops =>
      cases answer with
      | ok => rfl
      | error e =>
        cases call : HintOwnership.apply hint.program e with
        | none => simp [NestedFrames.complete, RecursiveFrames.attach, call, Bind.bind]
        | some pair =>
          obtain ⟨v,released⟩ := pair
          simp [NestedFrames.complete, RecursiveFrames.attach, call, Bind.bind, Receipt.visible]

theorem parseWith_exact {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (hint : HintOwnership.Certificate mir) (cfg : NativeConfig) (bracket : Brackets)
    (classes : NestedFrames.BracketSpec cl cfg.policy bracket) (text : String) :
    (parseWith program im bracket hint cfg.policy text).map Receipt.visible = HintOwnership.parse
      hint RecursiveCleanup.canonical ParserCleanup.canonical cl cfg text := by
  unfold parseWith HintOwnership.parse
  by_cases width : text.utf8ByteSize < 2^64
  · rw [dite_eq_left width,dite_eq_left width]
    let s := ClassRoute.boot im.base.charset.norm.classes.sh.esc.cls text width
    have boot : s = ClassRoute.boot cl.base.norm.classes.sh.esc.cls text width := by
      unfold s
      rw [same]
    let layer := NestedFrames.layer program im cfg.policy s
      (NestedFrames.atom program im defaultAddress cfg.policy s (bracket s))
      (RecursiveFrames.fuel s.state.input)
    let model := ClassCleanup.grammar RecursiveCleanup.canonical cl defaultAddress cfg.policy s
    have atoms := NestedFrames.atom_exact decoded im cl same defaultAddress cfg.policy s _ (classes s)
    have erased := (NestedFrames.layer_exact decoded im defaultAddress cfg.policy s _ _ atoms
      (RecursiveFrames.fuel s.state.input)).2.2.2 s.state.pos
    have modelExact :
        (RecursiveCleanup.layerWith RecursiveCleanup.canonical (LeafFrames.cursor im) cfg.policy s.state
          (CharsetMatch.layer im.base.charset defaultAddress cfg.policy s 0)
          (ClassCleanup.atom RecursiveCleanup.canonical cl defaultAddress cfg.policy s)
          (RecursiveFrames.fuel s.state.input)).alt s.state.pos = model := by
      unfold model ClassCleanup.grammar LeafFrames.cursor RecursiveFrames.fuel
      rw [same]
    rw [modelExact] at erased
    change NestedFrames.erase (layer.alt s.state.pos) = some (NestedFrames.project model) at erased
    have grammar := NativeVectorFrames.grammar_agrees decoded im cl same cfg.policy bracket classes s
    change NativeVectorFrames.grammar program im cfg.policy bracket s = layer.alt s.state.pos at grammar
    obtain ⟨returns,ran⟩ := NestedFrames.obtain_run _ model erased
    change ((do
      let (answer,log) ← NativeVectorFrames.grammar program im cfg.policy bracket s
      NestedFrames.complete hint log (LeafRootDiagnostics.finish program im s answer))).map Receipt.visible = _
    rw [grammar,ran]
    simp only [Bind.bind,Option.bind_some]
    rw [complete_exact,LeafRootDiagnostics.finish_exact,(ParserReleases.decode_exact decoded).1,
      RecursiveFrames.outer_steps]
    have answer : (ParserFrames.raw model.output).map (fun t => (t,t.next)) =
        RecursiveCleanup.recursiveOutput model.output := by cases model.output <;> rfl
    rw [answer]
    rw [← boot, same]
    rfl
  · rw [dite_eq_right width,dite_eq_right width]
    rfl

end RegexRel.SourceMatch.Trust.NestedEntry
