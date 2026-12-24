module

public import RegexRel.SourceRelation.Checked.GuardRelease

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Relation42

open SourceMatch
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (Operand QueryInput)
open RegexSourceLanguage (PatternLanguage Policy)
open RegexWitnessCertificate (TagMeaning)
open RelationModel (Request Fit)
open RustNfaBackend (BackendReport project replayTag)
open RustSearchDriver (DriverTrace Report)
open RustSearchExpand (ObservationSupply PrefixTrace poll)
open RustSearchFound (RelationTag witnessLanguage)
open RustSearchInit (State)
open RustSearchMachine (Query Profile Key step meaning semanticBad)
open RustSearchOrder (Shortlex)
open RustSearchStorage (Node StoreWF forCap allocatedKeys nodeAt)
open RustSearchWitness (encode reconstruct)

set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

/-- A reported tag selects the indicated side of the original source languages. -/
def SourceSide (p : Policy) (x : Request) (word : List Scalar) (tag : RelationTag) : Prop :=
  match x, tag with
  | .empty t, .accepted => word ∈ PatternLanguage p t.toList
  | .pair .overlap left right, .overlap =>
      word ∈ PatternLanguage p left.toList ∧ word ∈ PatternLanguage p right.toList
  | .pair .inclusion left right, .leftOnly
  | .pair .equivalence left right, .leftOnly =>
      word ∈ PatternLanguage p left.toList ∧ word ∉ PatternLanguage p right.toList
  | .pair .equivalence left right, .rightOnly =>
      word ∉ PatternLanguage p left.toList ∧ word ∈ PatternLanguage p right.toList
  | _, _ => False

private theorem side_exact {cfg : NativeConfig} {x : Request} {q : QueryInput}
    (parsed : RelationModel.parse cfg.policy x = .ok q) (word : List Scalar) (tag : RelationTag) :
    TagMeaning q word tag ↔ SourceSide cfg.policy x word tag := by
  have wide : 1 ≤ cfg.policy.wordMax := by
    change 1 ≤ (2^64 - 1 : Nat)
    decide
  have repeats : cfg.policy.maxRepeat ≤ cfg.policy.wordMax := by
    have bound := cfg.repeatLimit.toNat_lt
    change cfg.repeatLimit.toNat ≤ 2^64 - 1
    omega
  have language := fun t a h =>
    (RustParserSound.parse_sound_and_admissible cfg.policy t a wide repeats h).2.2.2
  cases x with
  | empty t =>
    cases h : RustParserAnchors.checkedWhole cfg.policy t with
    | error => simp [RelationModel.parse,h] at parsed
    | ok first =>
      simp [RelationModel.parse,h] at parsed
      subst q
      cases tag <;> simp [TagMeaning, Operand.ast, SourceSide, language _ _ h]
  | pair k l r =>
    cases h : RustParserAnchors.checkedWhole cfg.policy l with
    | error => simp [RelationModel.parse,h] at parsed
    | ok first =>
      cases j : RustParserAnchors.checkedWhole cfg.policy r with
      | error => simp [RelationModel.parse,h,j] at parsed
      | ok second =>
        simp [RelationModel.parse,h,j] at parsed
        subst q
        cases k <;> cases tag <;>
          simp [TagMeaning, Operand.ast, SourceSide, language _ _ h, language _ _ j]

private theorem trace_witness {query : Query} {profile : Profile query} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : State query} {report : Report query}
    (trace : DriverTrace profile cap deadline clock before next report) {word : List Scalar}
    (found : report.reason = .found word) : word ∈ witnessLanguage query profile := by
  induction trace with
  | @found before active next actual node visit read rebuilt bad =>
    cases RustSearchDriver.Stop.found.inj found
    obtain ⟨other,rebuild,computed⟩ :=
      RustSearchWitness.reconstruct_path profile active.store visit.ready.parents visit.ready.edges next node read
    cases Option.some.inj (rebuild.symm.trans rebuilt)
    obtain ⟨key,ran,_,meaningExact⟩ := RustSearchFound.execute_semantic query profile word
    cases Option.some.inj (computed.symm.trans ran)
    change semanticBad query profile (RustSearchFound.queryEvaluation query profile word) = true
    simpa only [meaningExact] using bad
  | advance _ _ _ _ _ _ ih => exact ih found
  | exhausted | headTimeout | expansionTimeout | stateLimit => contradiction

private theorem certified_projection {mir cli : String} {pipeline : Pipeline.Program mir}
    {image : ByteWitness.Image mir cli} {header : ByteArray} {args : List String}
    {x : Request} {worker : NativeConfig} {q : QueryInput} {b : Prepared}
    {events : List Clock.Event} {seen : Observed.Run b} {reply : BackendReport}
    (cert : AnalysisSearch.Certified pipeline image header args x worker q b events seen reply) :
    reply = project b.profile seen.timed.worker := by
  obtain ⟨_,trace⟩ := cert.driver
  obtain ⟨buffer,raw,validation,bytes,drafted,ran,returned,_⟩ := cert.validation
  have exactBytes := ByteWitness.fetch_exact image trace
  cases Option.some.inj (bytes.symm.trans exactBytes)
  have valid := fun word found => trace_witness trace (word := word) found
  have exactDraft := AnalysisSearch.draft_exact pipeline.base.worker trace valid
  cases Option.some.inj (drafted.symm.trans exactDraft)
  rw [ByteWitness.validate_exact,AnalysisValidatorFormat.validate_exact] at ran
  have plain : OriginalValidation.execute image.caller.caller.returns.validator b
      (project b.profile seen.timed.worker) = some validation := by
    cases h : seen.timed.worker.reason <;>
      simpa [ByteWitness.withWitness,project,h,ByteWitness.Buffer.ofText] using ran
  have done : OriginalValidation.validate image.caller.caller.returns.validator b
      (project b.profile seen.timed.worker) = some (.ok reply) := by
    simp [OriginalValidation.validate,plain,returned]
  rw [OriginalValidation.validate_exact,WitnessReplay.validate_prepared_exact,
    ReportReturn.validate_return_stable (validation_projects b.profile seen.timed.worker valid)] at done
  exact (Except.ok.inj (Option.some.inj done)).symm

private theorem scan_run {query : Query} {profile : Profile query} {cap head deadline : Nat}
    {clock : ObservationSupply} {before : State query} {letters : List Scalar}
    {result : RustSearchExpand.Result query}
    (scan : PrefixTrace profile cap head deadline clock before letters result) :
    RustSearchExpand.run profile cap head deadline clock letters before = some result := by
  induction scan with
  | done => rfl
  | timeout _ _ _ expired => simp [RustSearchExpand.run,expired]
  | limit early attempted => simp [RustSearchExpand.run,early,attempted]
  | duplicate early attempted _ ih => simp [RustSearchExpand.run,early,attempted,ih]
  | enqueue early attempted _ ih => simp [RustSearchExpand.run,early,attempted,ih]

/-- The refused edge inserts its fresh key in visited and leaves the arena
and queue at their previous contents. -/
def RefusedEdge {query : Query} (profile : Profile query) (head : Nat) (after : State query) : Prop :=
  ∃ (before : State query) (letter : Scalar) (node : Node query) (key : Key query),
    nodeAt before.store head = some node ∧ step query profile node.key letter = some key ∧
    key ∉ before.store.visited ∧
    after = ⟨{before.store with visited := before.store.visited ++ [key]},
      before.generated + 1,before.observations + 1⟩

private theorem attempted_limit {query : Query} {profile : Profile query} {cap head : Nat}
    {before after : State query} {letter : Scalar}
    (attempted : RustSearchSuccessor.attempt profile cap (poll before) head letter = some (.limit after)) :
    RefusedEdge profile head after := by
  cases read : nodeAt before.store head with
  | none => simp [RustSearchSuccessor.attempt,poll,read] at attempted
  | some node =>
    cases moved : step query profile node.key letter with
    | none => simp [RustSearchSuccessor.attempt,poll,read,moved] at attempted
    | some key =>
      by_cases seen : key ∈ before.store.visited
      · have inserted := (RustSearchStorage.visited_insert_contract (forCap cap) before.store key).1 seen
        simp [RustSearchSuccessor.attempt,poll,read,moved,inserted] at attempted
      · by_cases room : before.store.visited.length < (forCap cap).visited
        · have inserted := (RustSearchStorage.visited_insert_contract (forCap cap) before.store key).2.1 seen room
          simp only [RustSearchSuccessor.attempt,poll,read,moved,inserted,Bind.bind,Option.bind_some,
            ↓reduceIte] at attempted
          split at attempted
          · exact ⟨before,letter,node,key,read,moved,seen,
              (RustSearchSuccessor.Attempt.limit.inj (Option.some.inj attempted)).symm⟩
          · obtain ⟨allocation,_,done⟩ := Option.bind_eq_some_iff.mp attempted
            obtain ⟨queued,_,done⟩ := Option.bind_eq_some_iff.mp done
            cases done
        · have inserted := (RustSearchStorage.visited_insert_contract (forCap cap) before.store key).2.2
            seen (Nat.le_of_not_gt room)
          simp [RustSearchSuccessor.attempt,poll,read,moved,inserted] at attempted

private def RefusedScan {query : Query} (profile : Profile query) (head : Nat) :
    RustSearchExpand.Result query → Prop
  | .limit after _ => RefusedEdge profile head after
  | _ => True

private theorem scan_refused_edge {query : Query} {profile : Profile query} {cap head deadline : Nat}
    {clock : ObservationSupply} {before : State query} {letters : List Scalar}
    {result : RustSearchExpand.Result query}
    (scan : PrefixTrace profile cap head deadline clock before letters result) :
    RefusedScan profile head result := by
  induction scan with
  | done | timeout => trivial
  | limit _ attempted => exact attempted_limit attempted
  | duplicate _ _ _ ih | enqueue _ _ _ ih => exact ih

/-- At the first failed allocation the store contains the full arena and
exactly one pending key. The failed edge identifies the attempted insertion. -/
structure CapacityCut {query : Query} (profile : Profile query) (cap head : Nat)
    (after : State query) : Prop where
  full : after.store.nodes.length = cap
  extra : after.store.visited.length = cap + 1
  pending : ∃ key, StoreWF (forCap cap) after.store (some key) ∧ key ∉ allocatedKeys after.store
  edge : RefusedEdge profile head after

private theorem driver_capacity {query : Query} {profile : Profile query} {cap deadline next : Nat}
    {clock : ObservationSupply} {before : State query} {report : Report query}
    (trace : DriverTrace profile cap deadline clock before next report) {head : Nat} {suffix : List Scalar}
    (stop : report.reason = .stateLimit head suffix) : CapacityCut profile cap head report.after := by
  induction trace with
  | @stateLimit before active after index rest node labels visit fetched _ scan =>
    obtain ⟨rfl,rfl⟩ := RustSearchDriver.Stop.stateLimit.inj stop
    let letters := RustSearchExpand.representatives labels
    obtain ⟨actual,ran,account⟩ := RustSearchExpand.expand_prefix_invariant profile cap index deadline
      (active.generated + letters.length) clock letters active node visit.ready fetched (Nat.le_refl _)
    have same := Option.some.inj (ran.symm.trans (scan_run scan))
    subst actual
    obtain ⟨⟨key,pending⟩,_,_,_,_,_,_,full⟩ := account
    exact ⟨full,RustSearchResources.pending_at_cap pending full,⟨key,pending,pending.pendingNew key rfl⟩,
      scan_refused_edge scan⟩
  | advance _ _ _ _ _ _ ih => exact ih stop
  | exhausted | found | headTimeout | expansionTimeout => contradiction

private theorem witness_text (text : Option String) (word : List Scalar) :
    text = some (encode word) ↔ text.map RustSearchWitness.decode = some word := by
  cases text with
  | none => simp
  | some value =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl
      exact (RustSearchWitness.encode_decode_witness word).1
    · intro h
      have restored : encode (RustSearchWitness.decode value) = value := by
        simp [encode,RustSearchWitness.decode,List.map_map,Function.comp_def]
      exact restored.symm.trans (congrArg encode h)

/-- The public reply, its witness and validator, and its first worker stop
are tied to a single execution and the independently supplied clock. -/
structure Canonical42 (cfg : NativeConfig) (x : Request) (q : QueryInput) (b : Prepared)
    (ms : Nat) (clock : ObservationSupply) (seen : Observed.Run b) (reply : BackendReport) : Prop where
  verdict : RelationModel.Complete cfg.policy x b cfg.cap.toNat (cfg.deadline.toNat - ms) clock reply
  projection : reply = project b.profile seen.timed.worker
  witness : ∀ word tag, (reply.witness = some (encode word) ∧ reply.relation = some tag) ↔
    Fit b.profile cfg.cap.toNat (cfg.deadline.toNat - ms) clock ∧
    word ∈ Request.target cfg.policy x ∧
    (∀ other ∈ Request.target cfg.policy x, Shortlex word other) ∧ SourceSide cfg.policy x word tag
  firstStop : PollPrefix clock (cfg.deadline.toNat - ms) 0 seen.timed.worker.after.observations
    (Stop.timedOut seen.timed.worker.reason)
  timeout : reply.status = .timeout ↔ Stop.timedOut seen.timed.worker.reason = true
  stateLimit : reply.status = .stateLimit ↔ ∃ head suffix, seen.timed.worker.reason = .stateLimit head suffix
  capacity : ∀ head suffix, seen.timed.worker.reason = .stateLimit head suffix →
    CapacityCut b.profile cfg.cap.toNat head seen.timed.worker.after
  replay : ∀ word, seen.timed.worker.reason = .found word →
    ∃ head node, nodeAt seen.timed.worker.after.store head = some node ∧
      reconstruct seen.timed.worker.after.store head = some word ∧
      RustSearchWitness.execute b.query b.profile word = some node.key
  validation : ∃ replay : WitnessReplay.Trace, replay.result = .ok reply ∧
    ∀ word, seen.timed.worker.reason = .found word → OriginalValidation.Classification q (encode word) replay

theorem canonical_of_certified {mir cli : String} {pipeline : Pipeline.Program mir}
    {image : ByteWitness.Image mir cli} {header : ByteArray} {args : List String}
    {cfg worker : NativeConfig} {x : Request} {q : QueryInput} {b : Prepared} {ms : Nat}
    {clock : ObservationSupply} {events : List Clock.Event} {seen : Observed.Run b} {reply : BackendReport}
    (remaining : Guarded.remaining cfg ms = some worker)
    (cert : AnalysisSearch.Certified pipeline image header args x worker q b events seen reply)
    (meaning : RelationModel.Complete cfg.policy x b cfg.cap.toNat (cfg.deadline.toNat - ms) clock reply)
    (reads : ∀ i < seen.timed.worker.after.observations, seen.timed.trace.clock i = clock i)
    (parsed : RelationModel.parse cfg.policy x = .ok q) :
    Canonical42 cfg x q b ms clock seen reply := by
  obtain ⟨_,deadline,cap,policy,_⟩ := Guarded.remaining_some remaining
  have projection := certified_projection cert
  have fit := cert.original.definitive.symm.trans meaning.definitive
  rw [cap,deadline] at fit
  have first := cert.firstStop
  rw [deadline] at first
  obtain ⟨initial,trace⟩ := cert.driver
  refine ⟨meaning,projection,?_,?_,?_,?_,?_,?_,?_⟩
  · intro word tag
    have certificate := cert.certificate word tag
    rw [cap,deadline,policy,fit,side_exact parsed] at certificate
    simpa only [witness_text] using certificate
  · refine ⟨first.1,?_,?_⟩
    · intro i start early
      rw [← reads i (Nat.lt_of_lt_of_le early (Nat.sub_le ..))]
      exact first.2.1 i start early
    · intro expired
      obtain ⟨nonempty,late⟩ := first.2.2 expired
      exact ⟨nonempty,by rwa [← reads _ (by omega)]⟩
  · rw [projection]
    cases stop : seen.timed.worker.reason <;> simp [project,Stop.timedOut,stop]
  · rw [projection]
    cases stop : seen.timed.worker.reason <;> simp [project,stop]
  · intro head suffix stop
    rw [← cap]
    exact driver_capacity trace stop
  · intro word found
    obtain ⟨node,read,_,built,ran⟩ := AnalysisSearch.found_node trace found
    exact ⟨_,node,read,built,ran⟩
  · obtain ⟨_,_,validation,_,_,_,returned,classified⟩ := cert.validation
    exact ⟨validation,returned,classified⟩

variable {cfg : NativeConfig} {x : Request} {q : QueryInput} {b : Prepared} {ms : Nat}
  {clock : ObservationSupply} {seen : Observed.Run b} {reply : BackendReport}

theorem Canonical42.first_timeout (cw : Canonical42 cfg x q b ms clock seen reply)
    (expired : reply.status = .timeout) :
    0 < seen.timed.worker.after.observations ∧
    (∀ i < seen.timed.worker.after.observations - 1, clock i < cfg.deadline.toNat - ms) ∧
    cfg.deadline.toNat - ms ≤ clock (seen.timed.worker.after.observations - 1) ∧
    reply.verdict = none ∧ reply.witness = none ∧ reply.relation = none := by
  have outOfTime := cw.timeout.mp expired
  obtain ⟨positive,late⟩ := cw.firstStop.2.2 outOfTime
  have timely := cw.firstStop.2.1
  rw [outOfTime] at timely
  refine ⟨positive,fun i lt => timely i (Nat.zero_le _) lt,late,?_⟩
  rw [cw.projection]
  cases stop : seen.timed.worker.reason <;> simp [project,Stop.timedOut,stop] at outOfTime ⊢

theorem Canonical42.first_capacity (cw : Canonical42 cfg x q b ms clock seen reply)
    (refused : reply.status = .stateLimit) :
    (∀ i < seen.timed.worker.after.observations, clock i < cfg.deadline.toNat - ms) ∧
    reply.verdict = none ∧ reply.witness = none ∧ reply.relation = none ∧
    ∃ head suffix, seen.timed.worker.reason = .stateLimit head suffix ∧
      CapacityCut b.profile cfg.cap.toNat head seen.timed.worker.after := by
  obtain ⟨head,suffix,stop⟩ := cw.stateLimit.mp refused
  have timely := cw.firstStop.2.1
  rw [stop] at timely
  refine ⟨fun i lt => timely i (Nat.zero_le _) (by simpa [Stop.timedOut] using lt),?_,
    ?_,?_,head,suffix,stop,cw.capacity head suffix stop⟩ <;> simp [cw.projection,project,stop]

theorem Canonical42.empty_word {text : String}
    (cw : Canonical42 cfg (.empty text) q b ms clock seen reply) (word : List Scalar) :
    (reply.witness = some (encode word) ∧ reply.relation = some .accepted) ↔
      Fit b.profile cfg.cap.toNat (cfg.deadline.toNat - ms) clock ∧
      word ∈ PatternLanguage cfg.policy text.toList ∧
      ∀ other ∈ PatternLanguage cfg.policy text.toList, Shortlex word other := by
  rw [cw.witness]
  simp only [Request.target,SourceSide]
  tauto

theorem Canonical42.overlap_word {left right : String}
    (cw : Canonical42 cfg (.pair .overlap left right) q b ms clock seen reply) (word : List Scalar) :
    (reply.witness = some (encode word) ∧ reply.relation = some .overlap) ↔
      Fit b.profile cfg.cap.toNat (cfg.deadline.toNat - ms) clock ∧
      word ∈ PatternLanguage cfg.policy left.toList ∧ word ∈ PatternLanguage cfg.policy right.toList ∧
      ∀ other ∈ Request.target cfg.policy (.pair .overlap left right), Shortlex word other := by
  rw [cw.witness]
  simp only [Request.target,RustNfaBackend.relationLanguage,SourceSide]
  tauto

theorem Canonical42.inclusion_word {left right : String}
    (cw : Canonical42 cfg (.pair .inclusion left right) q b ms clock seen reply) (word : List Scalar) :
    (reply.witness = some (encode word) ∧ reply.relation = some .leftOnly) ↔
      Fit b.profile cfg.cap.toNat (cfg.deadline.toNat - ms) clock ∧
      word ∈ PatternLanguage cfg.policy left.toList ∧ word ∉ PatternLanguage cfg.policy right.toList ∧
      ∀ other ∈ Request.target cfg.policy (.pair .inclusion left right), Shortlex word other := by
  rw [cw.witness]
  simp only [Request.target,RustNfaBackend.relationLanguage,SourceSide]
  tauto

theorem Canonical42.equivalent_word {left right : String}
    (cw : Canonical42 cfg (.pair .equivalence left right) q b ms clock seen reply)
    (word : List Scalar) (tag : RelationTag) :
    (reply.witness = some (encode word) ∧ reply.relation = some tag) ↔
      Fit b.profile cfg.cap.toNat (cfg.deadline.toNat - ms) clock ∧
      (∀ other ∈ Request.target cfg.policy (.pair .equivalence left right), Shortlex word other) ∧
      ((tag = .leftOnly ∧ word ∈ PatternLanguage cfg.policy left.toList ∧
          word ∉ PatternLanguage cfg.policy right.toList) ∨
       (tag = .rightOnly ∧ word ∉ PatternLanguage cfg.policy left.toList ∧
          word ∈ PatternLanguage cfg.policy right.toList)) := by
  rw [cw.witness]
  cases tag <;> simp [Request.target,RustNfaBackend.relationLanguage,SourceSide] <;> tauto

end RegexRel.SourceRelation.Checked.Relation42
