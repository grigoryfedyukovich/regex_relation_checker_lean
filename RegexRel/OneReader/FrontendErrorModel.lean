import RegexRel.OneReader.FrontendErrors
import RegexRel.MatchRelA4Unsupported

namespace RegexRel.OneReader.FrontendErrors
open MatchRelA4Unsupported (FrontendError ErrorKind errorNew pinnedFrontend)
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def kindVal : ErrorKind → Val
  | .syntax => .node "Syntax" []
  | .unsupported => .node "Unsupported" []

def hintVal : Option String → Val
  | none => absent
  | some s => present s

def encoded (e : FrontendError) : Val :=
  error (kindVal e.kind) e.message e.location.start e.location.stop (hintVal e.hint)

theorem new_model {img : Array String} (ok : newCheck img = true)
    (kind : ErrorKind) (msg : String) (loc : MatchCLI.Location) :
    construct img (kindVal kind) msg (span loc.start loc.stop) =
      some (encoded (errorNew pinnedFrontend kind id msg loc)) := by
  rw [MatchRelA4Unsupported.captured_frontend_new]
  exact new_exact ok _ _ _ _

theorem syntax_model {img : Array String} (n : newCheck img = true) (ok : syntaxCheck img = true)
    (msg : String) (loc : MatchCLI.Location) :
    syntaxError img msg (span loc.start loc.stop) =
      some (encoded (errorNew pinnedFrontend .syntax id msg loc)) := by
  rw [MatchRelA4Unsupported.captured_frontend_new]
  exact syntax_exact n ok _ _ _

theorem unsupported_model {img : Array String} (n : newCheck img = true) (ok : unsupportedCheck img = true)
    (msg : String) (loc : MatchCLI.Location) :
    unsupported img msg (span loc.start loc.stop) =
      some (encoded (errorNew pinnedFrontend .unsupported id msg loc)) := by
  rw [MatchRelA4Unsupported.captured_frontend_new]
  exact unsupported_exact n ok _ _ _

theorem hint_model {img : Array String} (ok : hintCheck img = true)
    (e : FrontendError) (msg : String) :
    withHint img (encoded e) msg =
      some (encoded (MatchRelA4Unsupported.withHint id e msg),hintVal e.hint) :=
  hint_exact ok _ _ _ _ _ _

def defaultDropped (e : FrontendError) : Val :=
  match e.hint with | none => absent | some _ => .released

theorem default_model {img : Array String} (ok : defaultHintCheck img = true) (e : FrontendError) :
    withDefault img (encoded e) =
      some (encoded (MatchRelA4Unsupported.withDefault pinnedFrontend e),defaultDropped e) := by
  obtain ⟨kind,msg,loc,hint⟩ := e
  cases hint with
  | none => exact default_missing ok _ _ _ _
  | some text => exact default_present ok _ _ _ _ _

end RegexRel.OneReader.FrontendErrors
