module

public import RegexRel.RelationEvidence.WireBoundary
public import RegexRel.RelationEvidence.Observations
public import RegexRel.RelationEvidence.PrefixIntegrity
public import RegexRel.RelationEvidence.Decisions
public import RegexRel.RelationEvidence.StopEvidence
public import RegexRel.RelationEvidence.ProcessClaim

/-! Release theorem for an untrusted byte file and proposed process.
The language claim always concerns the original request. A separate field
states what was printed, including the compact marker exception. -/
@[expose] public section
namespace RegexRel.RelationEvidence

open SourceRelation SourceRelation.Checked SourceMatch
open SourceDelivery (Launch Authority Account)
open Decisions (Session Meaning Claim readDecision)
open RustSearchMachine RustSearchStorage RustSearchInit
open RustNfaBackend (project)
open StopEvidence (Final LateAt Unknown refused state)

namespace Outcome

variable {s : Decisions.Source} {file : ByteArray}

def Late (e : Session s file) : Prop :=
  let i := s.input e.graph
  Stop.timedOut e.result.reason = true ∧
  ∃ pre z, Final s.context i file e.result pre z ∧ LateAt z e.result ∧
    (recordStep i z).elapsed = some (i.clock (state z).observations) ∧
    e.result.after.observations = (state z).observations + 1 ∧
    (∀ k, k < (state z).observations → i.clock k < i.deadline) ∧
    i.deadline ≤ i.clock (state z).observations

def Capacity (e : Session s file) : Prop :=
  let i := s.input e.graph
  (∀ k, k < e.result.after.observations → i.clock k < i.deadline) ∧
  ∃ parent later, e.result.reason = .stateLimit parent later ∧
    ∃ pre fuel st letter node key,
      Final s.context i file e.result pre (.edges fuel parent (letter :: later) st) ∧
      nodeAt st.store parent = some node ∧ step e.graph.query i.profile node.key letter = some key ∧
      key ∉ st.store.visited ∧ st.store.visited = allocatedKeys st.store ∧
      st.store.nodes.length = i.cap ∧ e.result.after = refused st key ∧
      e.result.after.store.visited.length = i.cap + 1 ∧
      ∀ row ∈ pre, row.nodes.length ≤ i.cap ∧ row.visited = row.nodes.map Prod.fst

theorem incompatible (e : Session s file) (late : Late e) : ¬ Capacity e := by
  rintro ⟨_,_,_,stop,_⟩
  have h := late.1
  rw [stop] at h
  contradiction

def Decided (e : Session s file) (answer : Claim) : Prop :=
  let reply := project e.graph.profile e.result
  e.fits ∧ Meaning s.context.policy s.context.request answer ∧
  reply.verdict = some (answer.verdict s.context.request) ∧
  (answer.verdict s.context.request = true ↔
    RelationModel.Request.holds s.context.policy s.context.request) ∧
  match answer with
  | .found word direction =>
    reply.witness.map RustSearchWitness.decode = some word ∧ reply.relation = some direction
  | .exhausted => reply.witness = none ∧ reply.relation = none

theorem decided_iff (e : Session s file) (answer : Claim) :
    readDecision s file = some answer ↔ Decided e answer := by
  constructor
  · intro yes
    obtain ⟨fits,meaning⟩ := e.exact.mp yes
    have phase := Decisions.classify_iff.mp (e.returned.symm.trans yes)
    have pol := (RelationModel.prepared_found_polarity _ _ _ e.built).trans
      (RelationModel.parsed_polarity e.read)
    refine ⟨fits,meaning,?_,Decisions.checked_verdict yes,?_⟩
    · cases answer <;> cases h : e.result.reason <;>
        simp [Decisions.Session.phase,terminal,snapshot,h,project,Claim.verdict,Claim.phase,pol] at phase ⊢
    · cases answer with
      | found word direction => exact (Decisions.found_projection _ _ _ _).mp phase
      | exhausted =>
        cases h : e.result.reason <;>
          simp [Decisions.Session.phase,terminal,snapshot,h,project,Claim.phase] at phase ⊢
  · intro ok
    exact e.exact.mpr ⟨ok.1,ok.2.1⟩

theorem stop_iff (e : Session s file) :
    readDecision s file = none ↔
    Unknown (s.input e.graph) e.result ∧ (Late e ∨ Capacity e) := by
  constructor
  · intro no
    have notdef := mt e.definitive.mp (e.undecided.mp no)
    have branches : Stop.timedOut e.result.reason = true ∨
        ∃ parent later, e.result.reason = .stateLimit parent later := by
      cases h : e.result.reason <;> simp [RustSearchResources.Definitive,h,Stop.timedOut] at notdef ⊢
    rcases branches with late | ⟨parent,later,stop⟩
    · obtain ⟨absent,cut⟩ := StopEvidence.file_first_late e.accepted late
      exact ⟨absent,.inl ⟨late,cut⟩⟩
    · obtain ⟨absent,early,cut⟩ := StopEvidence.file_capacity e.accepted stop
      exact ⟨absent,.inr ⟨early,parent,later,stop,cut⟩⟩
  · exact fun ok => e.undecided.mpr ok.1.2.2.2

/-- The same accepted bytes recover all local rows. Every stored key has
a realizing word. An alternative clock can preserve these rows precisely
when all their recorded polls agree, in which case the report is fixed. -/
def Prefix (e : Session s file) : Prop :=
  let i := s.input e.graph
  let h := (expected s.context i).header
  ∃ rows, file = WireBoundary.pack h rows ∧
    (Wire.header h).length + 14 * rows.length ≤ file.size ∧
    rows.length ≤ s.context.limits.records ∧ file.size ≤ s.context.limits.bytes ∧
    check i rows = some e.result ∧
    (∀ pre row rest, rows = pre ++ row :: rest →
      PrefixIntegrity.ordinal row = if rest = [] then none else some pre.length) ∧
    (∀ row ∈ rows, ∀ id key incoming, row.nodes[id]? = some (key,incoming) →
      ∃ word actual, RustSearchWitness.execute e.graph.query i.profile word = some actual ∧
        keyData e.graph.query actual = key ∧ word.length ≤ id) ∧
    (∀ clock result, check {i with clock} rows = some result ↔
      Observations.Matches clock rows ∧ result = e.result)

theorem prefix_proof (e : Session s file) : Prefix e := by
  obtain ⟨rows,wire,ok,size,count,bound⟩ := WireBoundary.accepted_cost e.accepted
  refine ⟨rows,wire,size,count,bound,ok,?_,?_,Observations.check_again ok⟩
  · intro pre row rest eq
    rw [eq] at ok
    exact PrefixIntegrity.row_ordinal ok
  · intro row member id key incoming cell
    exact PrefixIntegrity.reachable_node ok member cell

end Outcome

open Resource.LiveStorage (Policy)

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin} {p : Policy}
    {a : Authority} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {io : Emit.Service} {raw : List ClockSites.Reading}
    {file : ByteArray} {claim : MatchCLI.Process} {l : Launch} {pk : CommandTrace.Packet}
    {fmt : MatchRelG3CliEndpoint.Format I S}

/-- The graph reserve comes from the same parsed pair as the account.
The source checker parses and prepares from the request independently. -/
def decisionSource (a : Authority) (l : Launch) (pk : CommandTrace.Packet)
    (q : RegexScalarCodec.QueryInput) : Decisions.Source :=
  ⟨SourceDelivery.evidence a l.val,FrontendStorage.reserve q,l.val.cfg.cap.toNat,
    l.val.cfg.deadline.toNat,pk.clock.clock⟩

def Explains (a : Authority) (l : Launch) (pk : CommandTrace.Packet) (file : ByteArray) : Prop :=
  ∃ q, ∃ e : Session (decisionSource a l pk q) file,
    e.parsed = q ∧ e.graph = pk.result.built ∧
    pk.result.reply = project e.graph.profile e.result ∧
    (∀ answer, readDecision (decisionSource a l pk q) file = some answer ↔ Outcome.Decided e answer) ∧
    (readDecision (decisionSource a l pk q) file = none ↔
      Unknown ((decisionSource a l pk q).input e.graph) e.result ∧
        (Outcome.Late e ∨ Outcome.Capacity e)) ∧
    (Outcome.Late e → ¬ Outcome.Capacity e) ∧ Outcome.Prefix e

theorem explains (account : Account pg p a svc argv fs fmt io raw file claim l pk) :
    Explains a l pk file := by
  obtain ⟨_,_,_,_,_,_,_,q,b,timed,_,_,built,_,parsed,prepared,_,_,bytes,_,_,_,_,_,reply,_⟩ :=
    account
  let s := decisionSource a l pk q
  have wide : 1 ≤ s.context.policy.wordMax := by
    change 1 ≤ MatchRelG3CliEndpoint.wordMax
    decide
  have bounded : s.context.policy.maxRepeat ≤ s.context.policy.wordMax :=
    MatchRelG3CliEndpoint.unsigned_bound l.val.cfg.repeatLimit
  let e : Session s file := ⟨q,b,timed.worker,wide,bounded,parsed,prepared,bytes⟩
  exact ⟨q,e,rfl,built.symm,reply,Outcome.decided_iff e,Outcome.stop_iff e,Outcome.incompatible e,
    Outcome.prefix_proof e⟩

/-- A successful check is equivalent to a qualified ordinary process on
the same arguments and readings, evidence of its exact language decision
or first resource stop, and a complete receipt for this attempted write.
The canonical account normalizes the write service to success. The actual
service need only match the one output attempted, including the channel. -/
theorem delivered_process_agrees
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (fmt : MatchRelG3CliEndpoint.Format I S) :
    ProcessClaim.check pg p a svc argv fs io raw file claim = true ↔
    ∃ launch packet, Account pg p a svc argv fs fmt Emit.good raw file claim launch packet ∧
      Explains a launch packet file ∧
      SourceDelivery.Formats (Observed.configure (SourceDelivery.base pin Emit.good launch)
        packet.clock) packet.result claim.out ∧
      (io (Emit.body launch.val.fields.options.json) claim.out).fault = none ∧
      (io (Emit.body launch.val.fields.options.json) claim.out).bytes claim.out = claim.out := by
  rw [ProcessClaim.account_iff clap fmt]
  constructor
  · rintro ⟨launch,packet,account,receipt⟩
    have start := account.1
    have made := account.2.1
    have known : SourceDelivery.verify pg p a svc argv fs Emit.good raw file = some claim :=
      SourceDelivery.producer_consumer.mpr
        ⟨packet,launch,start,made,account.2.2.1,account.2.2.2.1⟩
    exact ⟨launch,packet,account,explains account,
      (SourceDelivery.output_channels known made start).2.2.2.2,receipt⟩
  · rintro ⟨launch,packet,account,_,_,receipt⟩
    exact ⟨launch,packet,account,receipt⟩

/-- Even with different services, authorities, argv and clock inputs, a
single accepted file fixes its language problem and resource parameters.
Format flags and absolute time are supplied outside the wire. -/
theorem same_problem {other : Authority} {l' : Launch} {pk' : CommandTrace.Packet}
    (one : Explains a l pk file) (two : Explains other l' pk' file) :
    l.val.fields.request = l'.val.fields.request ∧ a.grammarRevision = other.grammarRevision ∧
    l.val.cfg.policy = l'.val.cfg.policy ∧ pk.result.built.query = pk'.result.built.query ∧
    a.pins = other.pins ∧ l.val.cfg.cap.toNat = l'.val.cfg.cap.toNat ∧
    l.val.cfg.deadline.toNat = l'.val.cfg.deadline.toNat := by
  obtain ⟨_,u,_,g,_⟩ := one
  obtain ⟨_,v,_,h,_⟩ := two
  rw [← g,← h]
  exact WireBoundary.bindings u.accepted v.accepted

end RegexRel.RelationEvidence
