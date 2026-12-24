module

public import RegexRel.SourceRelation.Checked.InvocationCheck
public import RegexRel.SourceRelation.Checked.Release42

/-! Replay is tied to one invocation. The deterministic verdict includes the
typed answer and measured draft before publication. A valid prefix does not
itself establish delivery. The two observed channels remain separate. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Record

open Command42 SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)

set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {f : Files} {r r' : Log} {v v' : Verdict}

/-- Typed outcomes retain the library agreement, timing evidence and the
storage theorem of the corresponding public release. -/
def Decision (f : Files) (h : Host) (i : Invocation) (a : Answer) (d : Draft) (res : Result) : Prop :=
  match i.request with
  | .relation x =>
    ∃ out span, a = .relation out ∧ d = relationDraft i.cfg x h.clock span out ∧
      Release42.RelationRun f.cert memory h i.cfg i.mode x res out span
  | .matchText text input =>
    ∃ time reply, a = .matchText reply ∧
      Release42.MatchRun f.cert memory h i.cfg i.mode text input time res reply d

private theorem relation_cases (c : Certificate pin) {q : RelationModel.Request}
    {cfg : NativeConfig} {h : Host} {rule : MatchCLI.Rule} {json stats : Bool}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation q))
    (ascii : cfg.alphabet = .ascii) (clock : h.clock.valid = true) :
    ∃ res out span, Release42.RelationRun c memory h cfg (ordinary rule json stats) q res out span := by
  cases q with
  | empty => exact Release42.empty c scope ascii memory_valid clock
  | pair kind l r =>
    cases kind with
    | overlap => exact Release42.overlap c scope ascii memory_valid clock
    | inclusion => exact Release42.includes c scope ascii memory_valid clock
    | equivalence => exact Release42.equivalent c scope ascii memory_valid clock

theorem decision_of_run {h : Host} {i : Invocation} {a : Answer} {d : Draft} {res : Result}
    (scope : CommandScope i.cfg i.mode i.request)
    (ascii : ∀ q, i.request = .relation q → i.cfg.alphabet = .ascii)
    (clock : h.clock.valid = true)
    (ran : Command42.run f.cert memory h i.argv = some res)
    (shown : Presented h i.cfg i.mode res a d) :
    Decision f h i a d res := by
  rcases i with ⟨cfg,rule,json,stats,req⟩
  cases req with
  | relation q =>
    obtain ⟨other,out,span,run⟩ :=
      relation_cases f.cert (rule := rule) (json := json) (stats := stats) (q := q)
        (cfg := cfg) scope (ascii q rfl) clock
    have eq := Option.some.inj (run.run.symm.trans ran)
    subst other
    exact ⟨out,span,Option.some.inj (shown.result.symm.trans run.presented.result),
      Option.some.inj (shown.draft.symm.trans run.presented.draft),run⟩
  | matchText text input =>
    rcases Release42.match f.cert memory (cfg := cfg) (rule := rule) (json := json)
        (stats := stats) (text := text) (input := input) scope clock with
      ⟨_,_,denied⟩ | ⟨other,reply,draft,run⟩
    · have absurd := denied.run.symm.trans ran
      contradiction
    · have eq := Option.some.inj (run.run.symm.trans ran)
      subst other
      have same := Option.some.inj (shown.draft.symm.trans run.presented.draft)
      subst draft
      exact ⟨_,reply,Option.some.inj (shown.result.symm.trans run.presented.result),run⟩

def Log.service (r : Log) := host r.clock r.receipt

structure Verified (f : Files) (r : Log) (v : Verdict) (res : Result) : Prop where
  files : Bound f
  digests : r.digests = manifest
  argv : r.argv = v.invocation.argv
  clock : r.clock.valid = true
  run : Command42.run f.cert memory r.service r.argv = some res
  decision : Decision f r.service v.invocation v.reply v.result res
  presented : Presented r.service v.invocation.cfg v.invocation.mode res v.reply v.result
  receipt : possible v r.receipt = true
  written : res.delivery = delivery v r.receipt
  stdout : r.stdout = res.delivery.stdout
  stderr : r.stderr = res.delivery.stderr
  exit : res.delivery.exit = some r.exit
  delivered : res.decision = if res.delivery.complete then some v.reply else none

/-- Every accepted observation has an execution under the same checked
images, arguments and raw clock. Even a failed write has to match both
prefixes and the recorded signed status. -/
theorem sound (ok : check f r = some v) :
    r.argv = v.invocation.argv ∧ BytePrefix r.stdout v.stdout ∧ BytePrefix r.stderr v.stderr ∧
    ∃ res, Verified f r v res := by
  obtain ⟨digests,clock,prediction,possible,out,err,exit⟩ := check_iff.mp ok
  obtain ⟨parsed,work⟩ := predicted prediction
  obtain ⟨argv,scope,ascii⟩ := decode_sound parsed
  have same : Command42.analyze f.cert memory r.service v.invocation.cfg v.invocation.request =
      some (v.reply,v.result) := by
    cases h : v.invocation.request <;> rw [h] at work <;> exact work
  obtain ⟨res,ran,shown⟩ := runAt_complete f.cert (host := r.service)
    (snap := .defaults) (raw := RegexConfig.defaults) (.inl ⟨rfl,rfl,rfl⟩) scope
    (by simp [ordinary,headerFor,HeaderAccepted]) same
  have decision := decision_of_run (f := f) (i := v.invocation) (h := r.service) scope ascii clock ran shown
  have receipt : res.delivery = delivery v r.receipt := shown.writes.receipt
  rw [← receipt] at out err exit
  refine ⟨argv,?_,?_,res,files_bound f,digests,argv,clock,?_,decision,shown,
    possible,receipt,out,err,exit,shown.decision⟩
  · rw [out]
    exact shown.writes.out
  · rw [err]
    exact shown.writes.err
  · rw [argv]
    exact ran

theorem unique (a : check f r = some v) (b : check f r' = some v')
    (argv : r.argv = r'.argv) (clock : r.clock = r'.clock)
    (length : r.stdout.size = r'.stdout.size) : r.stdout = r'.stdout ∧ v = v' := by
  have ha := (check_iff.mp a).2.2.1
  rw [argv,clock] at ha
  have eq := Option.some.inj (ha.symm.trans (check_iff.mp b).2.2.1)
  subst v'
  obtain ⟨_,⟨_,p⟩,_⟩ := sound a
  obtain ⟨_,⟨_,q⟩,_⟩ := sound b
  exact ⟨ByteArray.append_inj_left (p.trans q.symm) length,rfl⟩

end RegexRel.SourceRelation.Checked.Record
