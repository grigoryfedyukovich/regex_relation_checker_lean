module

public import RegexRel.MatchRelB4Admission
public import RegexRel.MatchRelG1NfaConfigured

@[expose] public section
namespace RegexRel.MatchRelB4

theorem g1_admitted_iff (job : MatchConfig.Job) (config : MatchConfig.Checked) :
    TextAdmitted job config ↔ MatchRelG1Nfa.Admitted job config :=
  text_admitted_iff job config

end RegexRel.MatchRelB4
