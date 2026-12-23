module
public import RegexRel.SourceMatch.Trust.BranchReachability
public import RegexRel.SourceMatch.Trust.ReleaseOrigins
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchCallIdentity
open NestedFrames (Trace Answer)
open ParserFrames (Image)
open ParserReleases (Program)
open RegexSourceLanguage (Policy)
open ReleaseOrigins (keys Mark)
variable {mir : String}

theorem native_grammar_unique (code : NativeQuantSpan.Code mir) {prog : Program}
    (dec : ParserReleases.decode mir = some prog) (im : Image mir)
    (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (p : Policy) (s : ClassRoute.Ready) (start : s.state.pos = 0)
    (answer : Answer) (log : Trace)
    (ran : NativeQuantFuel.grammar code NestedFuel.empty prog im p (NestedFuel.bracket prog im cl p) s =
      some (answer,log)) : (keys log.returns).Nodup :=
  (BranchReachability.native_region code dec im cl same p s start answer log ran).1.once

theorem slot_once (code : NativeQuantSpan.Code mir) {prog : Program}
    (dec : ParserReleases.decode mir = some prog) (im : Image mir)
    (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (p : Policy) (s : ClassRoute.Ready) (start : s.state.pos = 0)
    (answer : Answer) (log : Trace)
    (ran : NativeQuantFuel.grammar code NestedFuel.empty prog im p (NestedFuel.bracket prog im cl p) s =
      some (answer,log)) (valid : NestedLedger.Aligned log) :
    ((ReleaseOrigins.tagged 0 log.returns).map Mark.slot).Nodup :=
  ReleaseOrigins.nested_once _ _
    (native_grammar_unique code dec im cl same p s start answer log ran) valid.exact.2
end RegexRel.SourceMatch.Trust.BranchCallIdentity
