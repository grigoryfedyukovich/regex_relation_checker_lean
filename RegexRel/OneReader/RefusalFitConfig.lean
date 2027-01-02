import RegexRel.OneReader.RefusalFitStore
import RegexRel.MatchJSON

namespace RegexRel.OneReader.RefusalFit

/-- Both live Config forms expose the same five fields to report code. -/
def reportConfig (cfg : MatchJSON.Settings) (tail : List Val) : Val :=
  .node "Config" ([.node (if cfg.ascii then "Ascii" else "Unicode") [],.nat cfg.cap,
    .nat cfg.timeout,.nat cfg.repeatBound,.bool cfg.dotNewline] ++ tail)

end RegexRel.OneReader.RefusalFit
