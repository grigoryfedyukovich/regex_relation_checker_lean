import RegexRel.OneReader.RelationActualNodes

namespace RegexRel.OneReader.RelationActualNodes
open RustSearchMachine (Query Key)
open RustSearchStorage (Node nodeAt)
open RelationReconstruct (world vec charVals checkedIndex tagged pushed nextFrame parent_step
    text finish_returns)
open SourceRelation.Search (collectReversed sourceReconstruct)
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false
private theorem tag_ready {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} (h : indexFrame encode st id rev s)
    (t : Nat) : indexFrame encode st id rev (tagged s t) := by
  rcases h with ⟨⟨h1,h17,h2,h3⟩,h4⟩
  simp [indexFrame,LoopFrame,tagged,Store.set,h1,h17,h2,h3,h4]

private theorem prefix_index {s t : Store} {P : Store → Prop}
    (step : advance world RelationReconstruct.code[1] s = some (2,t)) (rest : Returns world RelationReconstruct.code 2 t P) :
    Returns world RelationReconstruct.code 1 s P :=
  Returns.back (by rfl) (by decide) step rest

private theorem prefix_tag {s t : Store} {pc : Nat} {P : Store → Prop}
    (step : advance world RelationReconstruct.code[2] s = some (pc,t)) (rest : Returns world RelationReconstruct.code pc t P) :
    Returns world RelationReconstruct.code 2 s P :=
  Returns.back (by rfl) (by decide) step rest

private theorem prefix_push {s t : Store} {P : Store → Prop}
    (step : advance world RelationReconstruct.code[3] s = some (4,t)) (rest : Returns world RelationReconstruct.code 4 t P) :
    Returns world RelationReconstruct.code 3 s P :=
  Returns.back (by rfl) (by decide) step rest

private theorem prefix_parent {s t : Store} {P : Store → Prop}
    (step : advance world RelationReconstruct.code[4] s = some (1,t)) (rest : Returns world RelationReconstruct.code 1 t P) :
    Returns world RelationReconstruct.code 4 s P :=
  Returns.back (by rfl) (by decide) step rest

theorem loop_exact {q : Query} (encode : Key q → Val) (st : RustSearchStorage.Store q)
    (gas : Nat) (id : Nat) (rev word : List Scalar) (s : Store)
    (h : LoopFrame encode st id rev s)
    (success : collectReversed st gas id rev = some word) :
    Returns world RelationReconstruct.code 1 s (fun t => t 0 = text word) := by
  induction gas generalizing id rev s with
  | zero => simp [collectReversed] at success
  | succ gas ih =>
    cases found : nodeAt st id with
    | none => simp [collectReversed,found] at success
    | some n =>
      let indexed := checkedIndex s id st.nodes.length
      have ready : indexFrame encode st id rev indexed := index_ready h
      apply prefix_index (index_step h found)
      cases incoming : n.incoming with
      | none =>
        have root : id = 0 ∧ rev.reverse = word := by
          simpa [collectReversed,found,incoming] using success
        have edge : advance world RelationReconstruct.code[2] indexed = some (5,tagged indexed 0) := by
          simpa [incoming] using tag_step ready found
        apply prefix_tag edge
        rw [← root.2]
        exact finish_returns ((tag_ready ready 0).1.2.2.2)
      | some p =>
        obtain ⟨parent,c⟩ := p
        have cont : parent < id ∧ collectReversed st gas parent (rev ++ [c]) = some word := by
          simpa [collectReversed,found,incoming] using success
        have edge : advance world RelationReconstruct.code[2] indexed = some (3,tagged indexed 1) := by
          simpa [incoming] using tag_step ready found
        let taggedStore := tagged indexed 1
        let pushedStore := pushed taggedStore parent c rev
        have tr : indexFrame encode st id rev taggedStore := tag_ready ready 1
        apply prefix_tag edge
        apply prefix_push (push_step tr found incoming)
        have moved : pushedStore 8 = .nat parent := by simp [pushedStore,pushed,Store.set]
        apply prefix_parent (parent_step moved)
        exact ih parent (rev ++ [c]) (nextFrame pushedStore parent) (parent_ready tr parent c) cont.2


/-- The raw node vector received through the actual BFS reference is
sufficient for the original reconstruction body. Its parent tuple tag
is not rewritten. The model's parent invariant supplies existence. -/
theorem raw_success {q : Query} {img : Array String}
    (gate : RelationReconstruct.body.check img = true)
    (encode : Key q → Val) (st : RustSearchStorage.Store q) (id : Nat)
    (word : List Scalar) (reconstructed : sourceReconstruct st id = some word)
    (s : Store) (r : Val) (read : RelationSearch.deref s r = some (nodesVal encode st)) :
    ∃ fuel, ∀ extra, RelationSearch.reconstructRaw img s r id (fuel+extra) = some (text word) := by
  let start := RelationSearch.rawReconstructFrame (nodesVal encode st) id
  have initialized : advance world RelationReconstruct.code[0] start = some (1,start.set 3 (vec [])) := rfl
  have ready : LoopFrame encode st id [] (start.set 3 (vec [])) := by
    simp [LoopFrame,start,RelationSearch.rawReconstructFrame,Store.set]
  have reached := loop_exact encode st st.nodes.length id [] word (start.set 3 (vec [])) ready reconstructed
  have whole : Returns world RelationReconstruct.code 0 start (fun t => t 0 = text word) :=
    Returns.back (by rfl) (by decide) initialized reached
  obtain ⟨fuel,out,returned,all⟩ := whole
  refine ⟨fuel,fun extra => ?_⟩
  have compiled : compile RelationReconstruct.capture.text = some RelationReconstruct.code :=
    RelationReconstruct.body.compiled gate
  simp [RelationSearch.reconstructRaw,gate,read,compiled]
  exact ⟨out, all extra, returned⟩

theorem raw_total {q : Query} {img : Array String}
    (gate : RelationReconstruct.body.check img = true)
    (encode : Key q → Val) (st : RustSearchStorage.Store q)
    (parents : RustSearchWitness.ParentWF st) (id : Nat) (inRange : id < st.nodes.length)
    (s : Store) (r : Val) (read : RelationSearch.deref s r = some (nodesVal encode st)) :
    ∃ word fuel, RustSearchWitness.reconstruct st id = some word ∧
      RustSearchWitness.Chain st id word ∧ word.length ≤ id ∧
      ∀ extra, RelationSearch.reconstructRaw img s r id (fuel+extra) =
        some (.str (RustSearchWitness.encode word)) := by
  obtain ⟨word,old,chain,bound⟩ := RustSearchWitness.reconstruct_admitted st parents id inRange
  have source : sourceReconstruct st id = some word :=
    (SourceRelation.Search.source_reconstruct_exact st id).trans old
  obtain ⟨fuel,ran⟩ := raw_success gate encode st id word source s r read
  exact ⟨word,fuel,old,chain,bound,ran⟩

end RegexRel.OneReader.RelationActualNodes
