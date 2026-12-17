module

public import RegexRel.RegexCanonicalCertificate

@[expose] public section

namespace RegexRel.RegexCertificateAdequacy

open RustSearchMachine (Query Key Profile Valid start step dead)
open RustSearchStorage (Store Node nodeAt allocatedKeys)
open RustSearchInit (State rootStore)
open RustSearchExpand (ObservationSupply)
open RustSearchDriver (Report)

def exhaustedKeys (query : Query) (state : State query) : List (Key query) :=
  let allocated := allocatedKeys state.store
  if dead query ∈ allocated then allocated else dead query :: allocated

theorem exhausted_keys_exact {query : Query} (state : State query) (key : Key query) :
    key ∈ exhaustedKeys query state ↔ RustSearchExhausted.InRegion state key := by
  unfold exhaustedKeys RustSearchExhausted.InRegion
  by_cases included : dead query ∈ allocatedKeys state.store
  · simp only [ite_eq_left included]
    exact ⟨Or.inr, fun both => both.elim (fun same => same.symm ▸ included) id⟩
  · simp [included]

theorem complete_exhausted_region {query : Query} (profile : Profile query) (cap deadline wordLimit : Nat)
    (clock : ObservationSupply) (report : Report query)
    (positive : 0 < cap) (counts : cap * RustSearchResources.fanout query ≤ wordLimit)
    (ran : RustSearchDriver.run profile cap deadline clock = some report) (exhausted : report.reason = .exhausted) :
    RustSearchRegion.checkCover profile (exhaustedKeys query report.after) = true ∧
      (exhaustedKeys query report.after).all (RegexAbsenceCertificate.safeKey query) = true := by
  obtain ⟨actual, initial, observed, _, ⟨root, initialized⟩, trace⟩ :=
    RustSearchDriver.run_with_trace profile cap deadline (RustSearchResources.fanout query) wordLimit clock positive
      counts (RustSearchResources.outgoing_bound query)
  have sameResult := Option.some.inj (observed.symm.trans ran)
  subst actual
  have emptyWord (id : Nat) (word : List Scalar) (known : RustSearchWitness.reconstruct initial.store id = some word) :
      word = [] := by
    rw [initialized] at known
    have fitting := RustSearchCoverage.reconstructed_allocated _ id word known
    have zero : id = 0 := by simpa [rootStore] using fitting
    subst id
    simpa [RustSearchWitness.reconstruct, rootStore, RustSearchWitness.walk, nodeAt] using known.symm
  have ordered : RustSearchCoverage.DepthOrdered initial.store := by
    intro id other first later _ firstRead laterRead
    rw [emptyWord id first firstRead, emptyWord other later laterRead]
  have layer : RustSearchCoverage.NextLayer initial.store 0 := by
    intro word _ id known rebuilt
    rw [emptyWord id known rebuilt]
    exact Nat.zero_le _
  have expanded : RustSearchCoverage.ExpandedBefore profile initial.store 0 := by
    intro id node word impossible
    omega
  have rejected : RustSearchFound.RejectedBefore profile initial.store 0 := by
    intro id node impossible
    omega
  have cut := RustSearchExhausted.observe_exhaustion trace exhausted ordered layer expanded rejected
  have present : 0 < initial.store.nodes.length := by simp [initialized, rootStore]
  let rootNode : Node query := ⟨root, none⟩
  have rawRoot : nodeAt initial.store 0 = some rootNode := by simp [initialized, rootStore, nodeAt, rootNode]
  have finalRoot := (cut.preserved.2 0 present).trans rawRoot
  have rootKey := cut.ready.edges.initialized _ finalRoot
  let keys := exhaustedKeys query report.after
  have exactKeys (key : Key query) : key ∈ keys ↔ RustSearchExhausted.InRegion report.after key :=
    exhausted_keys_exact report.after key
  have admitted (key : Key query) (inside : key ∈ keys) : Valid query key := by
    rcases (exactKeys key).mp inside with rfl | seen
    · cases query <;> simp [dead, Valid, RustNfaSubset.Canonical]
    · exact cut.ready.store.admitted key ((cut.ready.store.synchronized key).mpr (.inl seen))
  have unique : keys.Nodup := by
    unfold keys exhaustedKeys
    dsimp only
    split
    · exact cut.ready.store.uniqueNodes
    next unseen => exact List.nodup_cons.mpr ⟨unseen, cut.ready.store.uniqueNodes⟩
  have checked : RustSearchRegion.checkCover profile keys = true := by
    apply (RustSearchRegion.checkCover_iff_closed profile keys).mpr
    refine ⟨admitted, unique, ⟨root, ?_, rootKey⟩, (exactKeys (dead query)).mpr (.inl rfl), ?_⟩
    · exact (exactKeys root).mpr (.inr (List.mem_map.mpr ⟨rootNode, List.mem_of_getElem? finalRoot, rfl⟩))
    · intro key seen letter
      obtain ⟨destination, successful, _, _⟩ := RustSearchMachine.key_step_correct query profile key
        (admitted key seen) letter
      exact ⟨destination, (exactKeys destination).mpr
        (RustSearchExhausted.region_closed cut ((exactKeys key).mp seen) letter successful), successful⟩
  have safe : keys.all (RegexAbsenceCertificate.safeKey query) = true := by
    apply List.all_eq_true.mpr
    intro key member
    have notWitness := RustSearchExhausted.region_rejects cut (admitted key member) ((exactKeys key).mp member)
    simp [RegexAbsenceCertificate.safeKey, RustSearchMachine.queryBad_correct query profile key (admitted key member), notWitness]
  exact ⟨checked, safe⟩

def encodeKey : (query : Query) → Key query → RegexAbsenceCertificate.EncodedKey
  | .single _, key => .single key
  | .product .., (left, right) => .paired left right

@[simp] theorem decode_key_roundtrip (query : Query) (key : Key query) :
    RegexAbsenceCertificate.decodeKey query (encodeKey query key) = some key := by
  cases query with
  | single => rfl
  | product =>
    obtain ⟨left, right⟩ := key
    rfl

theorem read_region_roundtrip (query : Query) (keys : List (Key query)) :
    (keys.map (encodeKey query)).mapM (RegexAbsenceCertificate.decodeKey query) = some keys := by
  induction keys with
  | nil => rfl
  | cons first rest ih => simp [ih]

open RustSearchStorage (queuePop queuePush nodeAppend visitedInsert forCap)
open RustSearchSuccessor (Attempt attempt)
open RustSearchExpand (poll)

private def attemptState {query : Query} : Attempt query → State query
  | .duplicate state | .queued _ state | .limit state => state

private theorem attempt_layout {query : Query} (profile : Profile query) (cap parent : Nat)
    (before : State query) (scalar : Scalar) (result : Attempt query)
    (computed : attempt profile cap before parent scalar = some result) :
    (attemptState result).observations = before.observations ∧
      ∃ extra, (attemptState result).store.nodes = before.store.nodes ++ extra := by
  unfold attempt at computed
  dsimp only at computed
  obtain ⟨node, _, remaining⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨key, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨⟨fresh, visited⟩, inserted, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  have insertedNodes : visited.nodes = before.store.nodes := by
    unfold visitedInsert at inserted
    split at inserted
    · cases inserted
      rfl
    · split at inserted
      · cases inserted
        rfl
      · contradiction
  cases fresh with
  | false =>
    obtain rfl := (Option.some.inj remaining).symm
    exact ⟨rfl, [], by simp [attemptState]⟩
  | true =>
    change (if cap ≤ visited.nodes.length then
        some (Attempt.limit {before with store := visited, generated := before.generated + 1})
      else do
        let (id, recorded) ← nodeAppend (forCap cap) visited ⟨key, some (parent, scalar)⟩
        let pending ← queuePush (forCap cap) recorded id
        some (Attempt.queued id {before with store := pending, generated := before.generated + 1})) =
      some result at remaining
    by_cases full : cap ≤ visited.nodes.length
    · rw [ite_eq_left full] at remaining
      obtain rfl := (Option.some.inj remaining).symm
      exact ⟨rfl, [], by simpa [attemptState] using insertedNodes⟩
    · rw [ite_eq_right full] at remaining
      obtain ⟨⟨id, recorded⟩, appended, remaining⟩ := Option.bind_eq_some_iff.mp remaining
      obtain ⟨pending, pushed, exact⟩ := Option.bind_eq_some_iff.mp remaining
      obtain rfl := (Option.some.inj exact).symm
      have added : recorded.nodes = visited.nodes ++ [⟨key, some (parent, scalar)⟩] := by
        unfold nodeAppend at appended
        split at appended
        · cases appended
          rfl
        · contradiction
      have pushedNodes : pending.nodes = recorded.nodes := by
        unfold queuePush at pushed
        split at pushed
        · cases pushed
          rfl
        · contradiction
      exact ⟨rfl, _, by change pending.nodes = _; rw [pushedNodes, added, insertedNodes]⟩

private theorem scan_complete_layout {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (word : List Scalar) (before after : State query)
    (completed : RustSearchExpand.run profile cap parent deadline clock word before = some (.complete after)) :
    after.observations = before.observations + word.length ∧
      (∃ extra, after.store.nodes = before.store.nodes ++ extra) ∧
      ∀ replacement : ObservationSupply, (∀ i < after.observations, replacement i = clock i) →
        RustSearchExpand.run profile cap parent deadline replacement word before = some (.complete after) := by
  induction word generalizing before with
  | nil =>
    cases completed
    exact ⟨by simp, ⟨[], by simp⟩, fun _ _ => rfl⟩
  | cons scalar rest ih =>
    rw [RustSearchExpand.run] at completed
    split at completed
    · simp at completed
    next timely =>
      obtain ⟨attempted, moved, continued⟩ := Option.bind_eq_some_iff.mp completed
      obtain ⟨clockNext, extra, preserved⟩ := attempt_layout profile cap parent (poll before) scalar attempted moved
      have more (middle : State query)
          (sameMoves : attemptState attempted = middle)
          (fits : RustSearchExpand.run profile cap parent deadline clock rest middle = some (.complete after)) :
          after.observations = before.observations + (scalar :: rest).length ∧
            (∃ tail, after.store.nodes = before.store.nodes ++ tail) ∧
            ∀ target : ObservationSupply, (∀ i < after.observations, target i = clock i) →
              ¬ deadline ≤ target before.observations ∧
              RustSearchExpand.run profile cap parent deadline target rest middle = some (.complete after) := by
        obtain ⟨exactClock, later, replay⟩ := ih middle fits
        rw [sameMoves] at clockNext preserved
        have observations : middle.observations = before.observations + 1 := clockNext
        refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
        · obtain ⟨suffix, same⟩ := later
          exact ⟨extra ++ suffix, by simpa [preserved, poll, List.append_assoc] using same⟩
        · intro target stable
          have observed := stable before.observations (by omega)
          exact ⟨by simpa [observed] using timely, replay target stable⟩
      cases attempted with
      | limit state => simp at continued
      | duplicate middle =>
        obtain ⟨observations, extra, stable⟩ := more middle rfl continued
        refine ⟨observations, extra, ?_⟩
        intro replacement same
        obtain ⟨early, restReplay⟩ := stable replacement same
        simp only [RustSearchExpand.run, ite_eq_right early, moved, bind, Option.bind, restReplay]
      | queued id middle =>
        obtain ⟨observations, extra, stable⟩ := more middle rfl continued
        refine ⟨observations, extra, ?_⟩
        intro replacement same
        obtain ⟨early, restReplay⟩ := stable replacement same
        simp only [RustSearchExpand.run, ite_eq_right early, moved, bind, Option.bind, restReplay]

private theorem expansion_complete_layout {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (before after : State query)
    (completed : RustSearchExpand.expand profile cap parent deadline clock before = some (.complete after)) :
    before.observations ≤ after.observations ∧
      (∃ extra, after.store.nodes = before.store.nodes ++ extra) ∧
      ∀ replacement : ObservationSupply, (∀ i < after.observations, replacement i = clock i) →
        RustSearchExpand.expand profile cap parent deadline replacement before = some (.complete after) := by
  obtain ⟨node, selected, remaining⟩ := Option.bind_eq_some_iff.mp completed
  obtain ⟨labels, exported, trace⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨exactClock, layout, stable⟩ := scan_complete_layout profile cap parent deadline clock _ _ _ trace
  refine ⟨by omega, layout, ?_⟩
  intro replacement agrees
  simp [RustSearchExpand.expand, selected, exported, stable replacement agrees]

private theorem popped_nodes {query : Query} (before after : Store query) (id : Nat)
    (taken : queuePop before = some (id, after)) : after.nodes = before.nodes := by
  unfold queuePop at taken
  split at taken
  · contradiction
  · cases taken
    rfl

private theorem matching_entry_prefix {query : Query} (before after : State query)
    (extended : ∃ extra, after.store.nodes = before.store.nodes ++ extra) :
    RegexCanonicalCertificate.entries before = (RegexCanonicalCertificate.entries after).take before.store.nodes.length := by
  obtain ⟨extra, exact⟩ := extended
  simp [RegexCanonicalCertificate.entries, exact, List.take_left']

private theorem found_cut_from_drive {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (fuel : Nat) (before after : State query) (word : List Scalar)
    (found : RustSearchDriver.drive profile cap deadline clock fuel before = some ⟨.found word, after⟩) :
    (∃ extra, after.store.nodes = before.store.nodes ++ extra) ∧ before.observations < after.observations ∧
    ∀ replacement : ObservationSupply, (∀ i < after.observations, replacement i = clock i) →
      ∃ id, RegexCanonicalCertificate.checkCut profile cap deadline replacement
        (RegexCanonicalCertificate.entries after) id word fuel before = some after := by
  induction fuel generalizing before with
  | zero =>
    rw [RustSearchDriver.drive] at found
    split at found <;> simp at found
  | succ fuel ih =>
    rw [RustSearchDriver.drive] at found
    cases queued : queuePop before.store with
    | none => simp [queued] at found
    | some packet =>
      obtain ⟨id, popped⟩ := packet
      simp only [queued] at found
      have sameQueue := popped_nodes before.store popped id queued
      let scanned := poll {before with store := popped}
      have observed : scanned.observations = before.observations + 1 := rfl
      have sameNodes : scanned.store.nodes = before.store.nodes := sameQueue
      change (if deadline ≤ clock before.observations then _ else _) = _ at found
      split at found
      · simp [pure] at found
      next timely =>
        obtain ⟨node, known, remaining⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨bad, tag, remaining⟩ := Option.bind_eq_some_iff.mp remaining
        have known : nodeAt scanned.store id = some node := known
        cases bad with
        | true =>
          simp only [ite_true] at remaining
          obtain ⟨actual, spelled, exact⟩ := Option.bind_eq_some_iff.mp remaining
          have reportEq := Option.some.inj exact
          have wordEq := RustSearchDriver.Stop.found.inj (congrArg (fun r : Report query => r.reason) reportEq)
          have stateEq := congrArg (fun r : Report query => r.after) reportEq
          change actual = word at wordEq
          change scanned = after at stateEq
          subst actual
          have goes : before.observations < after.observations := by rw [← stateEq, observed]; omega
          have wordRead : RustSearchWitness.reconstruct scanned.store id = some word := spelled
          have appended : ∃ extra, after.store.nodes = before.store.nodes ++ extra :=
            ⟨[], by simpa [← stateEq] using sameNodes⟩
          have shape := matching_entry_prefix before after appended
          refine ⟨appended, goes, ?_⟩
          intro replacement same
          have passes : ¬ deadline ≤ replacement before.observations := by
            rw [same _ goes]
            exact timely
          refine ⟨id, ?_⟩
          rw [RegexCanonicalCertificate.checkCut, ite_eq_left shape]
          simp only [queued, bind, Option.bind, ite_eq_right passes]
          rw [known]
          dsimp only
          rw [tag]
          change (if True ∧ RustSearchWitness.reconstruct scanned.store id = some word ∧
              RegexCanonicalCertificate.entries scanned = RegexCanonicalCertificate.entries after
            then some scanned else none) = some after
          rw [wordRead, stateEq]
          simp
        | false =>
          simp only [Bool.false_eq_true, ite_false] at remaining
          obtain ⟨expanded, computed, continuation⟩ := Option.bind_eq_some_iff.mp remaining
          cases expanded with
          | timeout state suffix => simp at continuation
          | limit state suffix => simp at continuation
          | complete middle =>
            have moves : RustSearchExpand.expand profile cap id deadline clock scanned = some (.complete middle) :=
              computed
            obtain ⟨moreClock, moreNodes, sameScan⟩ := expansion_complete_layout profile cap id deadline clock scanned
              middle moves
            obtain ⟨furtherNodes, finishClock, accepted⟩ := ih middle continuation
            obtain ⟨first, firstExtra⟩ := moreNodes
            obtain ⟨second, secondExtra⟩ := furtherNodes
            have appended : ∃ extra, after.store.nodes = before.store.nodes ++ extra :=
              ⟨first ++ second, by rw [secondExtra, firstExtra, sameNodes, List.append_assoc]⟩
            have goes : before.observations < after.observations := by omega
            have shape := matching_entry_prefix before after appended
            refine ⟨appended, goes, ?_⟩
            intro replacement same
            have passes : ¬ deadline ≤ replacement before.observations := by rw [same _ goes]; exact timely
            have stable := sameScan replacement (fun i fits => same i (fits.trans finishClock))
            obtain ⟨cutoff, verified⟩ := accepted replacement same
            refine ⟨cutoff, ?_⟩
            rw [RegexCanonicalCertificate.checkCut, ite_eq_left shape]
            simp [queued, passes, scanned, known, tag, stable, verified]

def snapshot (clock : ObservationSupply) (length : Nat) : List Nat :=
  List.ofFn (fun i : Fin length => clock i.val)

theorem prefix_from_found_run {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (word : List Scalar) (after : State query)
    (ran : RustSearchDriver.run profile cap deadline clock = some ⟨.found word, after⟩) :
    ∃ id, RegexCanonicalCertificate.checkPrefix profile cap deadline
      (RegexCanonicalCertificate.suppliedClock deadline (snapshot clock after.observations))
      (RegexCanonicalCertificate.entries after) id word = some after := by
  obtain ⟨initial, initialized, completed⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, replay⟩ := found_cut_from_drive profile cap deadline clock cap initial after word completed
  have intact (i : Nat) (inside : i < after.observations) :
      RegexCanonicalCertificate.suppliedClock deadline (snapshot clock after.observations) i = clock i := by
    simp [RegexCanonicalCertificate.suppliedClock, snapshot, inside]
  obtain ⟨id, accepted⟩ := replay _ intact
  exact ⟨id, by simp [RegexCanonicalCertificate.checkPrefix, initialized, accepted]⟩

open RegexScalarCodec (Input InputFits encodeInput decode_encode_input)
open RustNfaArena (Resources)

private def closedBudget {query : Query} (keys : List (Key query)) (inputBytes : Nat) :
    RegexAbsenceCertificate.Budget :=
  ⟨inputBytes, keys.length, 8,
    ⟨RustCostedResources.certificateBytes 8 keys,
      RustCostedExecution.coverControlLimit keys,
      RustCostedResources.checkerScratch query⟩⟩

theorem exhausted_run_certificate (resources : Resources) (input : Input) (wellFormed : InputFits input)
    (sameWord : resources.wordMax = input.wordMax) (prepared : RegexAbsenceCertificate.Prepared)
    (compiled : RegexAbsenceCertificate.prepare resources input.query = some prepared)
    (clock : ObservationSupply) (report : Report prepared.query)
    (arithmetic : input.config.maxProductStates * RustSearchResources.fanout prepared.query ≤ resources.wordMax)
    (ran : RustSearchDriver.run prepared.profile input.config.maxProductStates input.config.timeoutMs clock = some report)
    (condition : report.reason = .exhausted) :
    ∃ budget certificate, RegexAbsenceCertificate.verify resources (encodeInput input) budget certificate = some input ∧
      certificate.input = encodeInput input ∧ certificate.verdict = RegexAbsenceCertificate.absenceVerdict input.query := by
  let keys := exhaustedKeys prepared.query report.after
  let budget := closedBudget keys (encodeInput input).length
  let certificate : RegexAbsenceCertificate.Certificate :=
    ⟨encodeInput input, RegexAbsenceCertificate.absenceVerdict input.query, keys.map (encodeKey prepared.query)⟩
  have positive : 0 < input.config.maxProductStates := wellFormed.2.1.1.2.1
  obtain ⟨cover, noWitness⟩ := complete_exhausted_region prepared.profile input.config.maxProductStates
    input.config.timeoutMs resources.wordMax clock report positive arithmetic ran condition
  have certified : RegexAbsenceCertificate.checkRegion prepared.profile budget.wordBytes keys budget.checker = true := by
    exact (RegexAbsenceCertificate.check_region_iff _ _ _ _).mpr
      ⟨Nat.zero_lt_succ 7, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
        (RustSearchRegion.checkCover_iff prepared.profile keys).mp cover, noWitness⟩
  refine ⟨budget, certificate, ?_, rfl, rfl⟩
  have transmitted := read_region_roundtrip prepared.query keys
  simp only [List.mapM_map] at transmitted
  have decoded := decode_encode_input input wellFormed
  simp [RegexAbsenceCertificate.verify, certificate, budget, closedBudget, decoded, sameWord,
    compiled, transmitted]
  exact certified

def encodeNode (query : Query) (entry : RegexCanonicalCertificate.Entry query) : RegexCanonicalCertificate.EncodedNode :=
  ⟨encodeKey query entry.1, entry.2⟩

theorem read_nodes_roundtrip (query : Query) (entries : List (RegexCanonicalCertificate.Entry query)) :
    (entries.map (encodeNode query)).mapM (RegexCanonicalCertificate.decodeEntry query) = some entries := by
  induction entries with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨key, incoming⟩ := first
    simp [encodeNode, RegexCanonicalCertificate.decodeEntry, ih]

private def wonReport (input : Input) (query : Query) (word : List Scalar) (tag : RustSearchFound.RelationTag) :
    RegexWitnessCertificate.Certificate :=
  ⟨encodeInput input, .decided, some (RustNfaBackend.foundVerdict query),
    some (RegexWitnessCertificate.encodeWord word), some tag⟩

theorem found_run_certificate (resources : Resources) (input : Input) (wellFormed : InputFits input)
    (sameWord : resources.wordMax = input.wordMax) (order : input.order = .scalarShortlex)
    (prepared : RegexAbsenceCertificate.Prepared)
    (compiled : RegexAbsenceCertificate.prepare resources input.query = some prepared)
    (clock : ObservationSupply) (word : List Scalar) (after : State prepared.query)
    (arithmetic : input.config.maxProductStates * RustSearchResources.fanout prepared.query ≤ resources.wordMax)
    (ran : RustSearchDriver.run prepared.profile input.config.maxProductStates input.config.timeoutMs clock =
      some ⟨.found word, after⟩) :
    ∃ budget certificate tag,
      RegexCanonicalCertificate.verify resources (encodeInput input) budget certificate = some ⟨input, word, tag⟩ ∧
      certificate.found.input = encodeInput input ∧
      certificate.found.verdict = some (RustNfaBackend.foundVerdict prepared.query) ∧
      certificate.found.witness = some (RegexWitnessCertificate.encodeWord word) ∧
      (RustNfaBackend.project prepared.profile ⟨.found word, after⟩).witness = some (RustSearchWitness.encode word) ∧
      certificate.found.relation = (RustNfaBackend.project prepared.profile ⟨.found word, after⟩).relation := by
  have positive : 0 < input.config.maxProductStates := wellFormed.2.1.1.2.1
  obtain ⟨_, _, foundTag, _, _⟩ := RustSearchFound.run_found_minimum prepared.profile input.config.maxProductStates
    input.config.timeoutMs (RustSearchResources.fanout prepared.query) resources.wordMax clock positive arithmetic
    (RustSearchResources.outgoing_bound prepared.query) ⟨.found word, after⟩ word ran rfl
  rw [← RustNfaBackend.tag_replay_exact] at foundTag
  obtain ⟨tag, reproduced⟩ := Option.isSome_iff_exists.mp foundTag
  obtain ⟨cutoff, verifiedPrefix⟩ := prefix_from_found_run prepared.profile input.config.maxProductStates
    input.config.timeoutMs clock word after ran
  let report := wonReport input prepared.query word tag
  let nodes := (RegexCanonicalCertificate.entries after).map (encodeNode prepared.query)
  let recorded := snapshot clock after.observations
  let certificate : RegexCanonicalCertificate.Certificate := ⟨report, nodes, cutoff, recorded⟩
  let reportBudget : RegexWitnessCertificate.Budget :=
    ⟨(encodeInput input).length, (RegexWitnessCertificate.encodeWord word).length, word.length⟩
  let budget : RegexCanonicalCertificate.Budget :=
    ⟨reportBudget, nodes.length, recorded.length, input.config.maxProductStates * RustSearchResources.fanout prepared.query⟩
  have decoded := decode_encode_input input wellFormed
  have checked : RegexWitnessCertificate.verifySearch resources (encodeInput input) reportBudget report =
      some ⟨input, word, tag⟩ := by
    simp [RegexWitnessCertificate.verifySearch, reportBudget, report, wonReport, decoded, sameWord, compiled,
      RegexWitnessCertificate.read_word_roundtrip, reproduced]
  have transmitted := read_nodes_roundtrip prepared.query (RegexCanonicalCertificate.entries after)
  simp only [List.mapM_map] at transmitted
  refine ⟨budget, certificate, tag, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp [RegexCanonicalCertificate.verify, budget, certificate, checked, order, compiled, nodes, transmitted,
      positive, arithmetic, recorded, verifiedPrefix]
  · simp [certificate, report, wonReport, RustNfaBackend.project, reproduced]

theorem canonical_certificates_agree (request : RegexScalarCodec.QueryInput) (a b : List Scalar)
    (aMember : a ∈ RegexAbsenceCertificate.counterexampleLanguage request)
    (bMember : b ∈ RegexAbsenceCertificate.counterexampleLanguage request)
    (aMinimum : ∀ word ∈ RegexAbsenceCertificate.counterexampleLanguage request, RustSearchOrder.Shortlex a word)
    (bMinimum : ∀ word ∈ RegexAbsenceCertificate.counterexampleLanguage request, RustSearchOrder.Shortlex b word) :
    a = b :=
  RustSearchOrder.Shortlex.antisymm (aMinimum b bMember) (bMinimum a aMember)

theorem definitive_run_has_certificate (resources : Resources) (input : Input) (wellFormed : InputFits input)
    (sameWord : resources.wordMax = input.wordMax) (order : input.order = .scalarShortlex)
    (prepared : RegexAbsenceCertificate.Prepared)
    (compiled : RegexAbsenceCertificate.prepare resources input.query = some prepared)
    (clock : ObservationSupply) (report : Report prepared.query)
    (arithmetic : input.config.maxProductStates * RustSearchResources.fanout prepared.query ≤ resources.wordMax)
    (ran : RustSearchDriver.run prepared.profile input.config.maxProductStates input.config.timeoutMs clock = some report) :
    (report.reason = .exhausted →
      ∃ budget certificate, RegexAbsenceCertificate.verify resources (encodeInput input) budget certificate = some input ∧
        certificate.verdict = RegexAbsenceCertificate.absenceVerdict input.query) ∧
    (∀ word, report.reason = .found word →
      ∃ budget certificate tag,
        RegexCanonicalCertificate.verify resources (encodeInput input) budget certificate = some ⟨input, word, tag⟩ ∧
        certificate.found.witness = some (RegexWitnessCertificate.encodeWord word) ∧
        certificate.found.relation = (RustNfaBackend.project prepared.profile report).relation) := by
  constructor
  · intro exhausted
    obtain ⟨budget, certificate, checked, _, agrees⟩ :=
      exhausted_run_certificate resources input wellFormed sameWord prepared compiled clock report arithmetic ran exhausted
    exact ⟨budget, certificate, checked, agrees⟩
  · intro word found
    have exactReport : report = ⟨.found word, report.after⟩ := by cases report; simp_all
    rw [exactReport] at ran ⊢
    obtain ⟨budget, certificate, tag, verified, _, _, sameWord, _, sameTag⟩ :=
      found_run_certificate resources input wellFormed sameWord order prepared compiled clock word report.after arithmetic ran
    exact ⟨budget, certificate, tag, verified, sameWord, sameTag⟩

theorem exact_match_run_certificate (resources : Resources) (input : Input) (wellFormed : InputFits input)
    (sameWord : resources.wordMax = input.wordMax) (operand : RegexScalarCodec.Operand)
    (one : input.query = .single operand) (compiled : RustNfaBackend.Compiled)
    (prepared : RegexAbsenceCertificate.compileOperand resources operand.ast = some compiled)
    (clock : ObservationSupply) (word : List Scalar) (report : RustNfaMatch.Report) (answer : Bool)
    (ran : RustNfaMatch.run compiled.nfa compiled.side.capacity input.config.maxProductStates input.config.timeoutMs
      clock word = some report) (decided : report.stop = .decided answer) :
    ∃ budget certificate, RegexWitnessCertificate.verifyMatch resources (encodeInput input)
        (RegexWitnessCertificate.encodeWord word) budget certificate = some ⟨input, operand, word, answer⟩ ∧
      certificate.reported.verdict = some answer ∧
      certificate.reported.witness = (RustNfaMatch.witness word report).map RegexWitnessCertificate.encodeWord ∧
      certificate.reported.relation = RegexWitnessCertificate.matchTag answer := by
  obtain ⟨_, _, _, _, _, meaning⟩ := RustNfaMatch.match_input_contract compiled.side.wellFormed
    compiled.side.reserved ran
  obtain ⟨actual, matched, exact⟩ := RustNfaStep.matches_correct compiled.side.wellFormed compiled.side.capacity
    compiled.side.reserved word
  have replies : answer = actual := Bool.eq_iff_iff.mpr ((meaning answer decided).1.trans exact.symm)
  have checked : RustNfaStep.«matches» compiled.nfa compiled.side.capacity word = some answer :=
    replies.symm ▸ matched
  let bytes := RegexWitnessCertificate.encodeWord word
  let result : RegexWitnessCertificate.Certificate :=
    ⟨encodeInput input, .decided, some answer, RegexWitnessCertificate.matchWitness answer bytes,
      RegexWitnessCertificate.matchTag answer⟩
  let certificate : RegexWitnessCertificate.MatchCertificate := ⟨result, bytes⟩
  let budget : RegexWitnessCertificate.Budget := ⟨(encodeInput input).length, bytes.length, word.length⟩
  have decoded := decode_encode_input input wellFormed
  have accepted := RegexWitnessCertificate.read_word_roundtrip word
  refine ⟨budget, certificate, ?_, rfl, ?_, rfl⟩
  · simp [RegexWitnessCertificate.verifyMatch, result, certificate, budget, decoded, sameWord, one,
      prepared, bytes, accepted, checked]
  · cases answer <;> simp [certificate, result, bytes, RegexWitnessCertificate.matchWitness,
      RustNfaMatch.witness, decided]

theorem inconclusive_report_refused (resources : Resources) (expected : List UInt8)
    (budget : RegexWitnessCertificate.Budget) (certificate : RegexWitnessCertificate.Certificate)
    (notDefinitive : certificate.status = .timeout ∨ certificate.status = .stateLimit) :
    RegexWitnessCertificate.verifySearch resources expected budget certificate = none := by
  apply RegexWitnessCertificate.inconclusive_search_rejected
  intro decided
  rw [decided] at notDefinitive
  simp at notDefinitive

end RegexRel.RegexCertificateAdequacy
