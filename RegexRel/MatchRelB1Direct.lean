module

public import RegexRel.MatchConfig

@[expose] public section
namespace RegexRel.MatchRelB1

open RegexConfig
open MatchCLI (Request)
open MatchConfig (Job request)

/-- A typed invocation chooses a route separately from the original Match texts.
    The pair retains the route alongside the request consumed by the frontend. -/
def bindRequest (invocation : Invocation) (pattern subject : String) : Request × Selection :=
  let config := invocation.config
  (⟨sourceProfile invocation.wordMax config, pattern, subject,
      config.maxProductStates, config.timeoutMs⟩, invocation.selection)

theorem direct_request_matches_job (job : Job) (config : Config) (valid : ValidConfig config)
    (selection : Selection) :
    bindRequest ⟨config, selection, job.rs.wordMax⟩ job.pattern job.subject =
      (request job ⟨config, valid⟩, selection) := rfl

theorem direct_request_limits (invocation : Invocation) (pattern subject : String)
    (valid : ValidConfig invocation.config) :
    let (request, selection) := bindRequest invocation pattern subject
    request.policy = sourceProfile invocation.wordMax invocation.config ∧
      request.pattern = pattern ∧ request.subject = subject ∧ selection = invocation.selection ∧
      (request.cap, request.deadline) = (invocation.config.maxProductStates, invocation.config.timeoutMs) ∧
      0 < request.cap ∧ 0 < request.deadline ∧ 0 < request.policy.maxRepeat :=
  ⟨rfl, rfl, rfl, rfl, rfl, valid.2.1, valid.2.2.2, valid.2.2.1⟩

end RegexRel.MatchRelB1
