module

public import RegexRel.SourceMatch.Trust.Match42

/-! The timed Match worker owns one subset between iterations, a table, and
one cloned key per table entry. An insertion can also hold the successor
subset and both bucket arrays between allocation and commit. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch SourceMatch.Trust
open LiveBuild (Plan)
open RunWorker (Cut Owner Schedule Running Resume)
open MatchRelA4Matches (Methods)
open MatchRelC3Timed (Invocation)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Nfa NfaWF Resources)
open RustNfaSubset (Canonical)
open Timed (Output)

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def matchWorkerSlots (cap : Nat) : Nat := max 4 (2 * max 1 cap)

def matchWorkerJournalBytes (bytes states cap : Nat) : Nat :=
  8 * states * (max 1 cap + 2) + 64 * matchWorkerSlots cap + bytes + 11

/-- The call workspace covers closure and target collection while the
timed worker retains its table, keys and current subset. -/
def matchWorkerBytes (bytes states cap : Nat) : Nat :=
  matchWorkerJournalBytes bytes states cap + 34 * states

theorem matchWorkerBytes_mono {b b' n n' k k' : Nat} (hb : b ≤ b') (hn : n ≤ n')
    (hk : k ≤ k') : matchWorkerBytes b n k ≤ matchWorkerBytes b' n' k' := by
  have cap : max 1 k ≤ max 1 k' := max_le_max le_rfl hk
  have slot : matchWorkerSlots k ≤ matchWorkerSlots k' :=
    max_le_max le_rfl (Nat.mul_le_mul_left _ cap)
  have widths := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hn) (Nat.add_le_add_right cap 2)
  have tables := Nat.mul_le_mul_left 64 slot
  have scratch := Nat.mul_le_mul_left 34 hn
  unfold matchWorkerBytes matchWorkerJournalBytes
  omega

theorem matchWorkerBytes_width {bytes states cap : Nat} (b : bytes ≤ 2 * 2^20)
    (n : states ≤ 2^20) (k : cap ≤ 2^20) : matchWorkerBytes bytes states cap < 2^63 :=
  (matchWorkerBytes_mono b n k).trans_lt (by decide)

private def ownerBytes (owners : List Owner) : Nat := (owners.map Owner.bytes).sum

@[simp] private theorem ownerBytes_nil : ownerBytes [] = 0 := rfl

@[simp] private theorem ownerBytes_cons (o : Owner) (os : List Owner) :
    ownerBytes (o :: os) = o.bytes + ownerBytes os := rfl

@[simp] private theorem ownerBytes_append (l r : List Owner) :
    ownerBytes (l ++ r) = ownerBytes l + ownerBytes r := by
  simp [ownerBytes]

private theorem perm_bytes {l r : List Owner} (h : l.Perm r) : ownerBytes l = ownerBytes r :=
  (h.map Owner.bytes).sum_eq

private def keysFit (states : Nat) (keys : List Owner) : Prop :=
  ∀ owner ∈ keys, ∃ cursor key, owner = .key cursor key ∧ key.length ≤ states

private theorem keys_fit_cons {states cursor : Nat} {key : RustNfaMatch.Key} {keys : List Owner}
    (len : key.length ≤ states) (fit : keysFit states keys) :
    keysFit states (.key cursor key :: keys) := by
  intro o mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact ⟨_,_,rfl,len⟩
  · exact fit o h

private theorem keys_bytes {states : Nat} {keys : List Owner} (fit : keysFit states keys) :
    ownerBytes keys ≤ 8 * states * keys.length := by
  induction keys with
  | nil => simp
  | cons o os ih =>
    obtain ⟨_, key, rfl, h⟩ := fit o (by simp)
    have smaller := ih fun a ha => fit a (List.mem_cons_of_mem _ ha)
    simp only [ownerBytes_cons, Owner.bytes, List.length_cons, Nat.mul_succ]
    omega

private def bucket (table : Seen.Table) : List Owner :=
  if table.capacity = 0 then [] else [.table table.capacity]

private theorem bucket_bytes (table : Seen.Table) : ownerBytes (bucket table) = 32 * table.capacity := by
  by_cases zero : table.capacity = 0 <;> simp [bucket, zero, Owner.bytes]

private theorem perm_bucket_cons (table : Seen.Table) (o : Owner) (os : List Owner) :
    (o :: bucket table ++ os).Perm (bucket table ++ o :: os) := List.perm_middle.symm

private theorem bucket_erase (table : Seen.Table) {fixed : List Owner}
    {own : List Owner} (placed : own.Perm (bucket table ++ fixed)) :
    ((bucket table).foldl List.erase own).Perm fixed := by
  by_cases zero : table.capacity = 0
  · simpa [bucket, zero] using placed
  · simp only [bucket, zero, ↓reduceIte, List.singleton_append, List.foldl_cons, List.foldl_nil] at placed ⊢
    simpa using placed.erase (.table table.capacity)

private theorem reserve_perm {table : Seen.Table} {own fixed : List Owner}
    (placed : own.Perm (bucket table ++ fixed)) (full : ¬ table.rows.length < table.capacity)
    (site : RunWorker.Site) :
    (Cut.applyOwners own ⟨site,own,[.table (max 4 (2 * table.capacity))],bucket table⟩).Perm
      (bucket (Seen.reserveOne Public.collisions table) ++ fixed) := by
  have pos : max 4 (2 * table.capacity) ≠ 0 := by omega
  simpa [Cut.applyOwners, bucket, Seen.reserveOne, full, pos] using
    (bucket_erase table placed).cons (.table (max 4 (2 * table.capacity)))

private def WorkerCuts (bound : Nat) {own : List Owner} (s : Schedule α own) : Prop :=
  ∀ cut ∈ s.plan.reference, cut.liveBytes ≤ bound

private theorem worker_cut_done (own : List Owner) (value : Option α) (b : Nat) :
    WorkerCuts b (Schedule.done (owners := own) value) := by
  simp [WorkerCuts, Schedule.plan, Plan.reference]

private theorem worker_cut_issue {own : List Owner} {a d : List Owner} {site : RunWorker.Site}
    {next : Unit → Schedule α (Cut.applyOwners own ⟨site,own,a,d⟩)} {bound : Nat}
    (here : ownerBytes own + ownerBytes a ≤ bound) (later : WorkerCuts bound (next ())) :
    WorkerCuts bound (.issue site a d next : Schedule α own) := by
  intro cut mem
  change cut ∈ ⟨site,own,a,d⟩ :: (next ()).plan.reference at mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact here
  · exact later cut h

private theorem worker_cut_map {own : List Owner} {s : Schedule α own} (f : α → β)
    {b : Nat} (h : WorkerCuts b s) : WorkerCuts b (s.map f) := by
  induction s with
  | @done own value => exact worker_cut_done own (value.map f) b
  | @issue own site a d next ih =>
    apply worker_cut_issue
    · exact h ⟨site,own,a,d⟩ (by simp [Schedule.plan, Plan.reference])
    · exact ih () (fun cut mem => h cut (List.mem_cons_of_mem _ mem))

private def WorkerPayload (input : String) (out : Output Seen.Table) : Prop :=
  (out.live.report.witness = none ∨ out.live.report.witness = some input) ∧
    (out.live.report.relation = none ∨ out.live.report.relation = some "in_language")

private def WorkerProof (x : Invocation) {own : List Owner} (s : Schedule (Output Seen.Table) own) : Prop :=
  WorkerCuts (matchWorkerJournalBytes x.subject.utf8ByteSize x.graph.states.length x.cap) s ∧
    s.EndsWith (fun _ => WorkerPayload x.subject)

private theorem worker_done (x : Invocation) (own : List Owner) :
    WorkerProof x (Schedule.done (owners := own) none) :=
  ⟨worker_cut_done own none _, trivial⟩

private theorem worker_issue {x : Invocation} {own : List Owner} {a d : List Owner}
    {site : RunWorker.Site} {next : Unit → Schedule (Output Seen.Table) (Cut.applyOwners own ⟨site,own,a,d⟩)}
    (here : ownerBytes own + ownerBytes a ≤ matchWorkerJournalBytes x.subject.utf8ByteSize
      x.graph.states.length x.cap) (later : WorkerProof x (next ())) :
    WorkerProof x (.issue site a d next : Schedule (Output Seen.Table) own) :=
  ⟨worker_cut_issue here later.1, later.2⟩

private theorem worker_close {x : Invocation} {own : List Owner} (out : Output Seen.Table)
    (bytes : ownerBytes own ≤ matchWorkerJournalBytes x.subject.utf8ByteSize x.graph.states.length x.cap)
    (payload : WorkerPayload x.subject out) : WorkerProof x (RunWorker.close own out) :=
  worker_issue (by simpa using bytes) ⟨worker_cut_done _ (some out) _, payload⟩

private theorem canonical_key_fit {n : Nat} {key : RustNfaMatch.Key}
    (wf : Canonical n key) : key.length ≤ n :=
  MatchRelA4ArrayReach.vector_fits (wf.1.imp Nat.ne_of_lt) wf.2

private theorem cap_bucket {x : Invocation} {table : Seen.Table}
    (valid : Seen.Valid Public.collisions table) (cnt : table.rows.length ≤ max 1 x.cap) :
    table.capacity ≤ matchWorkerSlots x.cap :=
  valid.2.2.trans (max_le_max le_rfl (Nat.mul_le_mul_left 2 cnt))

private theorem staged_bytes {x : Invocation} {own keys subsets : List Owner} {table : Seen.Table}
    (placed : own.Perm (bucket table ++ subsets ++ keys))
    (keyBound : keysFit x.graph.states.length keys) (keyCount : keys.length ≤ max 1 x.cap)
    (subsetBound : ownerBytes subsets ≤ 8 * x.graph.states.length * 2)
    (tableBound : table.capacity ≤ matchWorkerSlots x.cap) :
    ownerBytes own ≤ 8 * x.graph.states.length * (max 1 x.cap + 2) + 32 * matchWorkerSlots x.cap := by
  rw [perm_bytes placed, ownerBytes_append, ownerBytes_append, bucket_bytes, Nat.mul_add]
  have kb := (keys_bytes keyBound).trans (Nat.mul_le_mul_left _ keyCount)
  have tb := Nat.mul_le_mul_left 32 tableBound
  omega

private theorem reserve_worker {x : Invocation} {table : Seen.Table} {own keys subsets : List Owner}
    (site : RunWorker.Site) (placed : own.Perm (bucket table ++ subsets ++ keys))
    (valid : Seen.Valid Public.collisions table) (count : table.rows.length ≤ max 1 x.cap)
    (keyBound : keysFit x.graph.states.length keys) (keyCount : keys.length ≤ max 1 x.cap)
    (subsetBound : ownerBytes subsets ≤ 8 * x.graph.states.length * 2)
    (next : (owners : List Owner) → Schedule (Output Seen.Table) owners)
    (continuation : ∀ owners, owners.Perm (bucket (Seen.reserveOne Public.collisions table) ++ subsets ++ keys) →
      WorkerProof x (next owners)) :
    WorkerProof x (RunWorker.reserveTable site table own next) := by
  rw [RunWorker.reserveTable]
  by_cases spare : table.rows.length < table.capacity
  · rw [ite_eq_left spare]
    exact continuation own (by simpa [Seen.reserveOne, spare] using placed)
  · rw [ite_eq_right spare]
    apply worker_issue
    · have old := staged_bytes placed keyBound keyCount subsetBound (cap_bucket valid count)
      obtain ⟨valid', _, len, _, _⟩ := Seen.reserve_exact Public.collisions table valid
      have new := cap_bucket (x := x) valid' (len.symm ▸ count)
      simp only [Seen.reserveOne, spare, ↓reduceIte] at new
      have t := Nat.mul_le_mul_left 32 new
      simp only [ownerBytes_cons, ownerBytes_nil, Owner.bytes, Nat.add_zero, matchWorkerJournalBytes]
      omega
    · apply continuation
      simpa only [bucket, List.append_assoc] using
        (reserve_perm (fixed := subsets ++ keys) (by simpa only [List.append_assoc] using placed) spare site)

private def WorkerState (x : Invocation) (own : List Owner) (s : Running) : Prop :=
  Canonical x.graph.states.length s.subset ∧ Seen.Valid Public.collisions s.seen ∧
    s.seen.rows.length ≤ max 1 x.cap ∧
    ∃ keys, keysFit x.graph.states.length keys ∧ keys.length = s.seen.rows.length ∧
      own.Perm (bucket s.seen ++ [RunWorker.subsetOwner x s.cursor] ++ keys)

private theorem worker_eof (m : Methods) (x : Invocation) (offset : Nat) (s : Running)
    (own : List Owner) (well : WorkerState x own s) : WorkerProof x (RunWorker.eof m x offset s own) := by
  obtain ⟨_,valid,count,keys,keyFit,eq,placed⟩ := well
  have old := staged_bytes placed keyFit (eq.trans_le count)
    (by simp [RunWorker.subsetOwner, Owner.bytes, Nat.mul_succ]) (cap_bucket valid count)
  unfold RunWorker.eof
  dsimp only
  cases m.accept x.graph s.subset with
  | none => exact worker_done ..
  | some accept =>
    cases accept
    · exact worker_close _ (by unfold matchWorkerJournalBytes; omega) ⟨Or.inl rfl,Or.inl rfl⟩
    · apply worker_issue
      · simp only [ownerBytes_cons, ownerBytes_nil, Owner.bytes, Nat.add_zero, matchWorkerJournalBytes]
        omega
      · apply worker_issue
        · change x.subject.utf8ByteSize + ownerBytes own + 11 ≤ _
          unfold matchWorkerJournalBytes
          omega
        · apply worker_close _ _ ⟨Or.inr rfl,Or.inr rfl⟩
          change 11 + (x.subject.utf8ByteSize + ownerBytes own) ≤ _
          unfold matchWorkerJournalBytes
          omega

private theorem worker_commit {x : Invocation} {s : Running} {key : RustNfaMatch.Key}
    {own keys : List Owner} {table : Seen.Table} (ch : Scalar) (sample : Nat) (installed : Bool)
    (valid : Seen.Valid Public.collisions table) (count : table.rows.length ≤ max 1 x.cap)
    (keyFit : keysFit x.graph.states.length keys) (keyCount : keys.length = table.rows.length)
    (ordered : Canonical x.graph.states.length key)
    (placed : own.Perm (bucket table ++ [RunWorker.subsetOwner x (s.cursor + 1), RunWorker.subsetOwner x s.cursor] ++ keys))
    (next : Resume) (continues : ∀ own st, WorkerState x own st → WorkerProof x (next own st)) :
    WorkerProof x (RunWorker.commit x s ch sample key installed table own next) := by
  have old := staged_bytes placed keyFit (keyCount.trans_le count)
    (by simp [RunWorker.subsetOwner, Owner.bytes, Nat.mul_succ]) (cap_bucket valid count)
  unfold RunWorker.commit
  apply worker_issue
  · simp only [ownerBytes_nil, Nat.add_zero, matchWorkerJournalBytes]
    omega
  · have atCommit : (Cut.applyOwners own ⟨.release,own,[],[RunWorker.subsetOwner x s.cursor]⟩).Perm
        (bucket table ++ [RunWorker.subsetOwner x (s.cursor + 1)] ++ keys) := by
      have different : ¬ (RunWorker.subsetOwner x (s.cursor + 1) == RunWorker.subsetOwner x s.cursor) = true := by
        simp [RunWorker.subsetOwner]
      have h := placed.erase (RunWorker.subsetOwner x s.cursor)
      by_cases z : table.capacity = 0
      · simpa [Cut.applyOwners, bucket, z, List.erase_cons_tail different] using h
      · have d : ¬ (Owner.table table.capacity == RunWorker.subsetOwner x s.cursor) = true := by
          simp [RunWorker.subsetOwner]
        simpa [Cut.applyOwners, bucket, z, List.erase_cons_tail d, List.erase_cons_tail different] using h
    have cont := continues _ {s with subset := key, seen := table, cursor := s.cursor + 1}
      ⟨ordered, valid, count, keys, keyFit, keyCount, atCommit⟩
    exact ⟨worker_cut_map _ cont.1, Schedule.ends_map _ cont.2 (fun _ _ h => h)⟩

private theorem worker_retain {x : Invocation} {offset : Nat} {s : Running} {key : RustNfaMatch.Key}
    (ch : Scalar) (sample : Nat) {own keys : List Owner}
    (valid : Seen.Valid Public.collisions s.seen) (count : s.seen.rows.length ≤ max 1 x.cap)
    (keyFit : keysFit x.graph.states.length keys) (keyCount : keys.length = s.seen.rows.length)
    (ordered : Canonical x.graph.states.length key)
    (placed : own.Perm (bucket s.seen ++ [RunWorker.subsetOwner x (s.cursor + 1), RunWorker.subsetOwner x s.cursor] ++ keys))
    (next : Resume) (continues : ∀ own st, WorkerState x own st → WorkerProof x (next own st)) :
    WorkerProof x (RunWorker.retain x offset s ch sample key own next) := by
  let subsets := [RunWorker.subsetOwner x (s.cursor + 1), RunWorker.subsetOwner x s.cursor]
  have subsetFit : ownerBytes subsets ≤ 8 * x.graph.states.length * 2 := by
    simp [subsets, RunWorker.subsetOwner, Owner.bytes, Nat.mul_succ]
  have current := staged_bytes placed keyFit (keyCount.trans_le count) subsetFit (cap_bucket valid count)
  unfold RunWorker.retain
  by_cases hit : Seen.has Public.collisions s.seen key = true
  · rw [ite_eq_left (show RunWorker.seen.contains s.seen key = true from hit)]
    exact worker_commit ch sample false valid count keyFit keyCount ordered placed next continues
  · rw [ite_eq_right (show ¬ RunWorker.seen.contains s.seen key = true from hit)]
    by_cases full : x.cap ≤ s.seen.rows.length
    · rw [ite_eq_left (show x.cap ≤ RunWorker.seen.len s.seen from full)]
      exact worker_close _ (by unfold matchWorkerJournalBytes; omega) ⟨Or.inl rfl,Or.inl rfl⟩
    · rw [ite_eq_right (show ¬ x.cap ≤ RunWorker.seen.len s.seen from full)]
      let k := Owner.key (s.cursor + 1) key
      have more : s.seen.rows.length + 1 ≤ max 1 x.cap := by omega
      have placed' : (k :: own).Perm (bucket s.seen ++ subsets ++ k :: keys) := by
        rw [List.append_assoc, ← List.append_assoc (bucket s.seen) subsets]
        exact (placed.cons k).trans List.perm_middle.symm
      have keysFit' : keysFit x.graph.states.length (k :: keys) :=
        keys_fit_cons (canonical_key_fit ordered) keyFit
      have keyCount' : (k :: keys).length ≤ max 1 x.cap := by simp [keyCount, more]
      apply worker_issue
      · have h := staged_bytes placed' keysFit' keyCount' subsetFit (cap_bucket valid count)
        change k.bytes + ownerBytes own ≤ _ at h
        change ownerBytes own + (k.bytes + 0) ≤ _
        unfold matchWorkerJournalBytes
        omega
      · apply reserve_worker .growTable placed' valid count keysFit' keyCount' subsetFit
        intro owners perm
        have absent : key ∉ Seen.project s.seen := by
          intro mem
          exact hit (by simp [Seen.has_exact _ _ valid,mem])
        obtain ⟨valid', _, _, len, cap⟩ := Seen.add_fresh valid absent
        have addEq : (RunWorker.seen.insert s.seen (RunWorker.seen.cloneKey key)).2 =
            (Seen.add Public.collisions s.seen key).2 := by
          simp [RunWorker.seen, Seen.calls, Seen.copyVec_eq]
        dsimp only
        rw [addEq]
        apply worker_commit ch sample true valid' (len.symm ▸ more) keysFit' _ ordered _ next continues
        · simp [keyCount, len]
        · simpa only [bucket, cap, subsets] using perm

private theorem worker_attempt {m : Methods} {x : Invocation} {offset : Nat}
    {s : Running} {own : List Owner}
    (rs : Resources) (wf : NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (agree : MatchRelC3Timed.CallsAgree m x.graph x.slots)
    (ch : Scalar) (well : WorkerState x own s) (next : Resume)
    (continues : ∀ own st, WorkerState x own st → WorkerProof x (next own st)) :
    WorkerProof x (RunWorker.attempt m x offset s ch own next) := by
  obtain ⟨ordered,valid,count,keys,fit,len,perm⟩ := well
  have old := staged_bytes perm fit (len.trans_le count)
    (by simp [RunWorker.subsetOwner, Owner.bytes, Nat.mul_succ]) (cap_bucket valid count)
  unfold RunWorker.attempt
  dsimp only
  split
  · exact worker_close _ (by unfold matchWorkerJournalBytes; omega) ⟨Or.inl rfl,Or.inl rfl⟩
  · split
    · exact worker_done ..
    · let subset := RunWorker.subsetOwner x (s.cursor + 1)
      have placed' : (subset :: own).Perm
          (bucket s.seen ++ [subset, RunWorker.subsetOwner x s.cursor] ++ keys) := by
        rw [List.append_assoc] at perm ⊢
        exact (perm.cons subset).trans (perm_bucket_cons s.seen subset _)
      have total := staged_bytes placed' fit (len.trans_le count)
        (by simp [subset, RunWorker.subsetOwner, Owner.bytes, Nat.mul_succ])
        (cap_bucket valid count)
      apply worker_issue
      · change subset.bytes + ownerBytes own ≤ _ at total
        change ownerBytes own + (subset.bytes + 0) ≤ _
        unfold matchWorkerJournalBytes
        omega
      · obtain ⟨_, key, ran, nextOrdered, _, _⟩ :=
          RustNfaStep.step_contract wf x.slots room s.subset ch ordered
        rw [agree.advance s.subset ch ordered, ran]
        exact worker_retain (offset := offset)
          (s := {s with generated := (Timed.addOne s.generated).1, reads := s.reads + 1})
          ch _ valid count fit len nextOrdered placed' next continues

private theorem worker_drive (m : Methods) (x : Invocation)
    (rs : Resources) (wf : NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (agree : MatchRelC3Timed.CallsAgree m x.graph x.slots)
    (fuel offset : Nat) (own : List Owner) (state : Running) (well : WorkerState x own state) :
    WorkerProof x (RunWorker.drive m x fuel offset own state) := by
  induction fuel generalizing offset own state with
  | zero => exact worker_done ..
  | succ fuel ih =>
    rw [RunWorker.drive]
    cases ScalarRoute.read x.subject.toUTF8 offset with
    | none => exact worker_done ..
    | some item =>
      cases item with
      | none => exact worker_eof m x offset state own well
      | some item =>
        obtain ⟨ch,after⟩ := item
        exact worker_attempt rs wf room agree ch well _ (ih after)

private theorem worker_start (m : Methods) (x : Invocation)
    (rs : Resources) (wf : NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (agree : MatchRelC3Timed.CallsAgree m x.graph x.slots) : WorkerProof x (RunWorker.start m x) := by
  unfold RunWorker.start
  apply worker_issue
  · simp only [ownerBytes_cons, ownerBytes_nil, RunWorker.subsetOwner, Owner.bytes, Nat.add_zero,
      Nat.zero_add, matchWorkerJournalBytes, Nat.mul_succ]
    omega
  · obtain ⟨key, ran, ordered, _⟩ := RustNfaStep.startSubset_contract wf x.slots room
    rw [agree.start, ran]
    let subset := RunWorker.subsetOwner x 0
    let k := Owner.key 0 key
    have len := canonical_key_fit ordered
    apply worker_issue
    · change (subset.bytes + 0) + (k.bytes + 0) ≤ _
      simp only [subset, k, RunWorker.subsetOwner, Owner.bytes, Nat.add_zero, matchWorkerJournalBytes,
        Nat.mul_succ]
      omega
    · let new := RunWorker.seen.new
      have valid : Seen.Valid Public.collisions new := (Seen.laws Public.collisions).newValid
      have keyFit : keysFit x.graph.states.length [k] :=
        keys_fit_cons len (by simp [keysFit])
      have count : ([k] : List Owner).length ≤ max 1 x.cap := by simp
      have placed : [k,subset].Perm (bucket new ++ [subset] ++ [k]) := by
        change [k,subset].Perm [subset,k]
        exact List.Perm.swap _ _ _
      have subsetBound : ownerBytes [subset] ≤ 8 * x.graph.states.length * 2 := by
        simp [subset, RunWorker.subsetOwner, Owner.bytes, Nat.mul_succ]
      apply reserve_worker .initialTable placed valid (by change 0 ≤ _; omega) keyFit count subsetBound
      intro owners p
      have absent : key ∉ Seen.project new := by simp [new, RunWorker.seen, Seen.calls, Seen.project,
        MatchRelC3Seen.bucketProject]
      obtain ⟨valid', _, _, n, cap⟩ := Seen.add_fresh valid absent
      have addEq : (RunWorker.seen.insert new (RunWorker.seen.cloneKey key)).2 =
          (Seen.add Public.collisions new key).2 := by
        simp [RunWorker.seen, Seen.calls, Seen.copyVec_eq]
      change WorkerProof x (RunWorker.drive m x _ 0 owners ⟨key, (RunWorker.seen.insert new (RunWorker.seen.cloneKey key)).2, 0, 0, 0⟩)
      rw [addEq]
      apply worker_drive m x rs wf room agree
      refine ⟨ordered, valid', ?_, [k], keyFit, ?_, ?_⟩
      · change (Seen.add Public.collisions new key).2.rows.length ≤ _
        rw [n]
        change 1 ≤ _
        omega
      · exact n.symm
      · simpa only [bucket, cap] using p

private theorem worker_end {own : List Owner} {s : Schedule α own} {post : List Owner → α → Prop}
    (ends : s.EndsWith post) {out : α} (ran : s.plan.result = some out) :
    ∃ owners, post owners out := by
  induction s with
  | @done own value =>
    cases ran
    exact ⟨own,ends⟩
  | issue site a d next ih =>
    exact ih () ends ran

variable {files : PublicPin.Files}

private theorem checked_worker (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Nfa) (input : String) (wf : NfaWF rs g) :
    WorkerProof (Public.invocation rs time.worker cfg g input)
      (RunWorker.start (ForwardMatch.methods c) (Public.invocation rs time.worker cfg g input)) := by
  apply worker_start _ _ rs wf wf.stateSlots
  rw [ForwardMatch.methods_exact]
  exact EdgeRoute.methods_agree _ _ _

/-- All timed worker cuts, including overlap during a rehash, are bounded by
the UTF-8 length of the subject, the actual graph size and the caller cap. -/
theorem match_worker_cuts (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Nfa) (input : String) (wf : NfaWF rs g) :
    ∀ cut (_visit : cut ∈ (RunWorker.plan c rs time cfg g input).reference),
      cut.liveBytes + 34 * g.states.length ≤ matchWorkerBytes input.utf8ByteSize g.states.length cfg.cap.toNat := by
  intro cut mem
  exact Nat.add_le_add_right ((checked_worker c rs time cfg g input wf).1 cut mem) _

/-- The only payload copies that survive timed search are a copy of the
subject and the captured constant relation, each optional. -/
theorem match_worker_payload (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (g : Nfa) (input : String) (wf : NfaWF rs g)
    {out : ForwardMatch.Worker} (ran : (RunWorker.plan c rs time cfg g input).result = some out) :
    (out.live.report.witness = none ∨ out.live.report.witness = some input) ∧
      (out.live.report.relation = none ∨ out.live.report.relation = some "in_language") :=
  (worker_end (checked_worker c rs time cfg g input wf).2 ran).choose_spec

end RegexRel.SourceRelation.Checked.Peak
