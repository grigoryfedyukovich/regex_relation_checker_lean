module

public import RegexRel.SourceRelation.Checked.SourceDelivery

/-! Check a complete claimed process against independently verified wire
evidence and the receipt of the one attempted body write. The proposed
exit code and both byte strings are untrusted. The service is a pure
receipt oracle, never an instruction to send the proposed bytes.
The executable path does not call a producer or execute a search. -/

@[expose] public section
namespace RegexRel.RelationEvidence.ProcessClaim

open SourceRelation SourceRelation.Checked SourceMatch
open SourceDelivery (Authority Launch session base)
open Resource.LiveStorage (Policy)
open Emit (Receipt body)

def agrees (expected claim : MatchCLI.Process) : Bool :=
  decide (expected.code = claim.code) && decide (expected.err = claim.err) &&
    decide (expected.out = claim.out)

theorem agrees_iff {expected claim : MatchCLI.Process} :
    agrees expected claim = true ↔ expected = claim := by
  cases expected
  cases claim
  simp [agrees,and_assoc,and_comm]

/-- A short count at or above the frame size represents a complete
write. An abort always precludes the claimed process exit. -/
def full (size : Nat) : Receipt → Bool
  | .delivered => true
  | .short n => decide (size ≤ n)
  | .abort _ _ => false

theorem full_iff (bytes : ByteArray) (r : Receipt) :
    full bytes.size r = true ↔ r.fault = none ∧ r.bytes bytes = bytes := by
  rw [Delivery.full_iff_count]
  cases r <;> simp [full,Delivery.count,Receipt.fault]

/-- Reject a mismatch before consulting the service. The site and the
buffer sent to the oracle come from the trusted launch and reader. -/
def receipt (io : Emit.Service) (json : Bool) (expected claim : MatchCLI.Process) : Bool :=
  if agrees expected claim then full expected.out.size (io (body json) expected.out)
  else false

theorem receipt_iff (io : Emit.Service) (json : Bool) (expected claim : MatchCLI.Process) :
    receipt io json expected claim = true ↔ expected = claim ∧
      (io (body json) claim.out).fault = none ∧
      (io (body json) claim.out).bytes claim.out = claim.out := by
  rw [receipt]
  split
  · rename_i yes
    obtain rfl := agrees_iff.mp yes
    simp only [true_and,full_iff]
  · rename_i no
    rw [agrees_iff] at no
    simp only [Bool.false_eq_true,no,false_and]

def check {pin : Canonical.Capture} (pg : CommandTrace.Program pin) (p : Policy)
    (a : Authority) (svc : Startup.Services) (argv : List String)
    (fs : MatchRelG3ConfigFile.Services I S) (io : Emit.Service) (raw : List ClockSites.Reading)
    (file : ByteArray) (claim : MatchCLI.Process) : Bool :=
  match SourceDelivery.verify pg p a svc argv fs io raw file with
  | none => false
  | some expected =>
    match session pg svc argv fs with
    | none => false
    | some launch => receipt io launch.val.fields.options.json expected claim

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin} {p : Policy}
  {svc : Startup.Services} {argv : List String} {fs : MatchRelG3ConfigFile.Services I S}
  {io : Emit.Service} {raw : List ClockSites.Reading} {file other : ByteArray}
  {claim alt : MatchCLI.Process} {a : Authority} {l : Launch} {pk : CommandTrace.Packet}

theorem check_iff :
    check pg p a svc argv fs io raw file claim = true ↔
    SourceDelivery.verify pg p a svc argv fs io raw file = some claim ∧
    ∃ start, session pg svc argv fs = some start ∧
      (io (body start.val.fields.options.json) claim.out).fault = none ∧
      (io (body start.val.fields.options.json) claim.out).bytes claim.out = claim.out := by
  unfold check
  cases SourceDelivery.verify pg p a svc argv fs io raw file with
  | none => simp
  | some actual =>
    cases session pg svc argv fs <;> simp [receipt_iff]

theorem verified (ok : check pg p a svc argv fs io raw file claim = true) :
    SourceDelivery.verify pg p a svc argv fs io raw file = some claim :=
  (check_iff.mp ok).1

theorem service_iff
    (known : SourceDelivery.verify pg p a svc argv fs io raw file = some claim)
    (start : session pg svc argv fs = some l) :
    check pg p a svc argv fs io raw file claim = true ↔
      (io (body l.val.fields.options.json) claim.out).fault = none ∧
      (io (body l.val.fields.options.json) claim.out).bytes claim.out = claim.out := by
  simp only [check,known,start,receipt_iff,true_and]

theorem observed_iff
    (known : SourceDelivery.verify pg p a svc argv fs io raw file = some claim)
    (made : SourceDelivery.run pg p a svc argv fs io raw = some pk)
    (start : session pg svc argv fs = some l) :
    check pg p a svc argv fs io raw file claim = true ↔
    Emit.observe pk.result.trace = some claim := by
  have bytes := (SourceDelivery.output_channels known made start).2.2.1
  rw [service_iff known start,SourceDelivery.delivered_iff known made start,bytes]

/-- Both directions concern the exact packet on this launch, evidence,
clock stream and service. No condition is placed on other service calls. -/
theorem delivered_iff :
    check pg p a svc argv fs io raw file claim = true ↔
    ∃ packet launch, session pg svc argv fs = some launch ∧
      SourceDelivery.run pg p a svc argv fs io raw = some packet ∧
      file = packet.file ∧ claim = packet.proposed (base pin io launch).options ∧
      Emit.observe packet.result.trace = some claim := by
  constructor
  · intro ok
    have known := verified ok
    obtain ⟨packet,start,launched,made,wire,answer⟩ := SourceDelivery.producer_consumer.mp known
    exact ⟨packet,start,launched,made,wire,answer,(observed_iff known made launched).mp ok⟩
  · rintro ⟨packet,start,launched,made,wire,answer,seen⟩
    have known : SourceDelivery.verify pg p a svc argv fs io raw file = some claim :=
      SourceDelivery.producer_consumer.mpr ⟨packet,start,launched,made,wire,answer⟩
    exact (observed_iff known made launched).mpr seen

theorem complete
    (made : SourceDelivery.run pg p a svc argv fs io raw = some pk)
    (start : session pg svc argv fs = some l)
    (delivered : Emit.observe pk.result.trace = some (pk.proposed (base pin io l).options)) :
    check pg p a svc argv fs io raw pk.file (pk.proposed (base pin io l).options) = true :=
  delivered_iff.mpr ⟨pk,l,start,made,rfl,rfl,delivered⟩

theorem unique (left : check pg p a svc argv fs io raw file claim = true)
    (right : check pg p a svc argv fs io raw other alt = true) :
    file = other ∧ claim = alt :=
  SourceDelivery.unique (verified left) (verified right)

theorem replay_iff (ok : check pg p a svc argv fs io raw file claim = true) :
    check pg p a svc argv fs io raw other alt = true ↔ file = other ∧ claim = alt := by
  refine ⟨unique ok,?_⟩
  rintro ⟨rfl,rfl⟩
  exact ok

theorem reject_change (ok : check pg p a svc argv fs io raw file claim = true)
    (changed : file ≠ other ∨ claim.out ≠ alt.out ∨ claim.err ≠ alt.err ∨ claim.code ≠ alt.code) :
    check pg p a svc argv fs io raw other alt = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨rfl,rfl⟩ := unique ok yes
  simp at changed

/-- Verified wire data determine the proposed output before any service
receipt is read. Only the final acceptance test depends on the write. -/
theorem oracle_independent (next : Emit.Service) :
    SourceDelivery.verify pg p a svc argv fs io raw file =
      SourceDelivery.verify pg p a svc argv fs next raw file := by
  unfold SourceDelivery.verify
  cases session pg svc argv fs <;> rfl

theorem change_oracle (ok : check pg p a svc argv fs io raw file claim = true)
    (start : session pg svc argv fs = some l) (next : Emit.Service) :
    check pg p a svc argv fs next raw file claim = true ↔
      (next (body l.val.fields.options.json) claim.out).fault = none ∧
      (next (body l.val.fields.options.json) claim.out).bytes claim.out = claim.out :=
  service_iff ((oracle_independent _).trans (verified ok)) start

theorem reject_abort {why : Emit.Fault} {n : Nat}
    (start : session pg svc argv fs = some l)
    (bad : io (body l.val.fields.options.json) claim.out = .abort why n) :
    check pg p a svc argv fs io raw file claim = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := ((service_iff (verified ok) start).mp ok).1
  rw [bad] at h
  contradiction

theorem reject_short {n : Nat}
    (start : session pg svc argv fs = some l)
    (short : io (body l.val.fields.options.json) claim.out = .short n)
    (small : n < claim.out.size) :
    check pg p a svc argv fs io raw file claim = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := (full_iff _ _).mpr ((service_iff (verified ok) start).mp ok)
  rw [short,full,decide_eq_true_eq] at h
  exact Nat.not_le_of_gt small h

/-- Transfer the complete analysis specification from the always-delivered
reference execution. The actual service need only satisfy the condition
for this one buffer at its actual site. The actual trace is described by
delivered_iff, even for a saturated short-count receipt. -/
theorem account_iff
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (fmt : MatchRelG3CliEndpoint.Format I S) :
    check pg p a svc argv fs io raw file claim = true ↔
    ∃ launch packet, SourceDelivery.Account pg p a svc argv fs fmt Emit.good raw file claim
      launch packet ∧
      (io (body launch.val.fields.options.json) claim.out).fault = none ∧
      (io (body launch.val.fields.options.json) claim.out).bytes claim.out = claim.out := by
  constructor
  · intro ok
    have exactRead := (verified ok)
    rw [oracle_independent Emit.good] at exactRead
    obtain ⟨launch,packet,account⟩ :=
      SourceDelivery.canonical_process_complete clap fmt (fun _ _ => rfl) exactRead
    exact ⟨launch,packet,account,(service_iff (verified ok) account.1).mp ok⟩
  · rintro ⟨launch,packet,account,sent⟩
    have reference : SourceDelivery.verify pg p a svc argv fs Emit.good raw file = some claim :=
      SourceDelivery.producer_consumer.mpr
        ⟨packet,launch,account.1,account.2.1,account.2.2.1,account.2.2.2.1⟩
    rw [oracle_independent io] at reference
    exact (service_iff reference account.1).mpr sent

theorem channel_iff (ok : check pg p a svc argv fs io raw file claim = true)
    (candidate : MatchCLI.Process) :
    check pg p a svc argv fs io raw file candidate = true ↔
      candidate.code = claim.code ∧ candidate.out = claim.out ∧ candidate.err = ByteArray.empty := by
  obtain ⟨pk,l,start,made,_⟩ := delivered_iff.mp ok
  have silent := (SourceDelivery.output_channels (verified ok) made start).2.1
  rw [replay_iff ok,← silent]
  cases claim
  cases candidate
  simp only [true_and,MatchCLI.Process.mk.injEq]
  exact ⟨fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩,
    fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩

/-- Byte-for-byte process fidelity and witness fidelity need separate
statements. Original compact mode may substitute timing text inside the
word. A receipt of precisely those bytes still authenticates the process. -/
theorem compact_iff (ok : check pg p a svc argv fs io raw file claim = true)
    (made : SourceDelivery.run pg p a svc argv fs io raw = some pk)
    (start : session pg svc argv fs = some l)
    (text : l.val.fields.options.json = false) (brief : l.val.fields.options.stats = false)
    (known : pk.result.reply.verdict.isSome = true) {word : String}
    (found : pk.result.reply.witness = some word) :
    claim.out = MatchCLI.utf (Rendering.heading pk.result.request pk.result.reply) ↔
      MatchText.Absent MatchText.slot word.toList :=
  (((SourceDelivery.output_channels (verified ok) made start).2.2.2.2).2.2
    text brief known).2 word found

theorem reject_literal_when_patched
    (ok : check pg p a svc argv fs io raw file claim = true)
    (made : SourceDelivery.run pg p a svc argv fs io raw = some pk)
    (start : session pg svc argv fs = some l)
    (text : l.val.fields.options.json = false) (brief : l.val.fields.options.stats = false)
    (known : pk.result.reply.verdict.isSome = true) {word : String}
    (found : pk.result.reply.witness = some word)
    (collision : ¬MatchText.Absent MatchText.slot word.toList) :
    check pg p a svc argv fs io raw file
      {claim with out := MatchCLI.utf (Rendering.heading pk.result.request pk.result.reply)} = false :=
  reject_change ok (.inr (.inl (fun eq =>
    collision ((compact_iff ok made start text brief known found).mp eq))))

/-! Changing the direction of an equivalence witness necessarily changes
the serialized bytes. The separating prefix precedes the timing slot in
text mode. JSON compares the actual relation value after the complete
quoted witness, so a direction-like substring inside it is immaterial. -/

open MatchJSON (Text lit quoted stringField Phases Settings)
open MatchCLI (utf)
open RustNfaBackend (BackendReport)
open RegexAbsenceCertificate (Prepared)
open RelationModel (Request)

def reversed (r : BackendReport) : BackendReport :=
  { r with relation := match r.relation with
      | some .leftOnly => some .rightOnly
      | some .rightOnly => some .leftOnly
      | tag => tag }

def Directed (r : BackendReport) :=
  r.relation = some .leftOnly ∨ r.relation = some .rightOnly

def tag (r : BackendReport) := (r.relation.map Rendering.tagName).getD "counterexample"

def beforeTag (x : Request) (verdict : Option Bool) (word : String) : Text :=
  Rendering.lead.text ++ (stringField (Rendering.name x)).text ++ lit "\n  \"verdict\": " ++
    (stringField (Rendering.verdict verdict)).text ++ lit "\n  \"witness\": {\n    \"value\": " ++
    (stringField word).text ++ lit "\n    \"relation\": "

theorem json_direction (x : Request) (s : Settings) (b : Prepared) (r : BackendReport)
    (t : Phases) (ms : Nat) {word : String} (has : r.witness = some word) :
    ∃ tail : Text, Rendering.prettyJSON x s b r t ms =
      beforeTag x r.verdict word ++ (quoted (tag r) ++ tail) := by
  have field : ∃ post : Text, (Rendering.witnessFields r).text =
      lit "\n  \"witness\": {\n    \"value\": " ++ ((stringField word).text ++
      (lit "\n    \"relation\": " ++ (quoted (tag r) ++ post))) := by
    simp only [Rendering.witnessFields,has,Rendering.join,MatchJSON.cat,
      stringField,MatchJSON.fixed,tag,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨_,h⟩ := field
  simp only [Rendering.prettyJSON,MatchJSON.assembled,Rendering.prefixJSON,Rendering.join,
    MatchJSON.cat,MatchJSON.fixed,h,beforeTag,List.append_assoc]
  exact ⟨_,rfl⟩

theorem text_direction (x : Request) (s : Settings) (b : Prepared) (r : BackendReport)
    (stats : Bool) (t : Phases) (ms : Nat) {word : String} (has : r.witness = some word) :
    ∃ tail : Text, Rendering.text x s b r stats t ms =
      (lit (Rendering.verdict r.verdict) ++ ['\n']) ++
        (lit (Rendering.witnessLine x r.relation) ++ tail) := by
  have heading : ∃ post, Rendering.heading x r = RenderSites.lead x r ++ post := by
    simp only [Rendering.heading,has,RenderSites.lead,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨post,h⟩ := heading
  have draft : ∃ part, RenderSites.before x s b r stats = RenderSites.lead x r ++ part := by
    unfold RenderSites.before
    rw [h]
    split
    · simp only [List.append_assoc]
      exact ⟨_,rfl⟩
    · exact ⟨post,rfl⟩
  obtain ⟨part,d⟩ := draft
  change ∃ tail : Text, MatchText.finishText t ms (RenderSites.before x s b r stats) = _
  rw [d,MatchText.finishText,MatchText.skip_replace (RenderSites.lead_clear x r)]
  exact ⟨_,List.append_assoc _ _ _⟩

theorem labels_apart (left right : String) (r : BackendReport) (side : Directed r) :
    let label := Rendering.witnessLine (.pair .equivalence left right)
    MatchJSON.apart (lit (label r.relation)) (lit (label (reversed r).relation)) = true := by
  rcases side with side|side <;> simp only [reversed,side,Rendering.witnessLine] <;> decide +kernel

theorem tags_differ (r : BackendReport) (side : Directed r) : tag r ≠ tag (reversed r) := by
  rcases side with side|side <;> simp only [tag,reversed,side,Option.map_some,Option.getD_some]
    <;> decide +kernel

theorem direction_ne (left right : String) (s : Settings) (b : Prepared) (r : BackendReport)
    (json stats : Bool) (t : Phases) (ms : Nat) {word : String}
    (found : r.witness = some word) (side : Directed r) :
    let render := fun out => Rendering.bytes (.pair .equivalence left right) s b out json stats t ms
    render r ≠ render (reversed r) := by
  let x := Request.pair .equivalence left right
  have also : (reversed r).witness = some word := found
  have keep : (reversed r).verdict = r.verdict := rfl
  dsimp only
  intro eq
  cases json with
  | true =>
    obtain ⟨u,h⟩ := json_direction x s b r t ms found
    obtain ⟨v,g⟩ := json_direction x s b (reversed r) t ms also
    change utf (Rendering.prettyJSON x s b r t ms) =
      utf (Rendering.prettyJSON x s b (reversed r) t ms) at eq
    rw [MatchCLI.utf_inj,h,g,keep,List.append_cancel_left_eq,MatchJSON.quoted_split] at eq
    exact tags_differ r side eq.1
  | false =>
    obtain ⟨u,h⟩ := text_direction x s b r stats t ms found
    obtain ⟨v,g⟩ := text_direction x s b (reversed r) stats t ms also
    change utf (Rendering.text x s b r stats t ms) =
      utf (Rendering.text x s b (reversed r) stats t ms) at eq
    rw [MatchCLI.utf_inj,h,g,keep,List.append_cancel_left_eq] at eq
    exact MatchJSON.clash (labels_apart left right r side) u v eq

theorem reject_direction (ok : check pg p a svc argv fs io raw file claim = true)
    (made : SourceDelivery.run pg p a svc argv fs io raw = some pk)
    (start : session pg svc argv fs = some l) {left right word : String}
    (query : pk.result.request = .pair .equivalence left right)
    (found : pk.result.reply.witness = some word) (side : Directed pk.result.reply) :
    let env := Observed.configure (base pin io l) pk.clock
    let wrong := Canonical.output env pk.result.request pk.result.built (reversed pk.result.reply)
    check pg p a svc argv fs io raw file {claim with out := wrong} = false := by
  have same := (SourceDelivery.output_channels (verified ok) made start).2.2.2.1
  refine reject_change ok (.inr (.inl ?_))
  dsimp only
  rw [same,query]
  exact direction_ne _ _ _ _ _ _ _ _ _ found side

end RegexRel.RelationEvidence.ProcessClaim
