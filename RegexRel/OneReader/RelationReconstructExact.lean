import RegexRel.OneReader.RelationReconstructFinish

namespace RegexRel.OneReader.RelationReconstruct
open RustSearchMachine (Query Key)
open RustSearchStorage (Node nodeAt)
open SourceRelation.Search (collectReversed sourceReconstruct)
set_option maxRecDepth 16000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
private theorem tag_ready {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} (h : indexFrame encode st id rev s)
    (t : Nat) : indexFrame encode st id rev (tagged s t) := by
  rcases h with ⟨⟨h1,h17,h2,h3⟩,h4⟩
  simp [indexFrame,LoopFrame,tagged,Store.set,h1,h17,h2,h3,h4]

private theorem prefix_index {s t : Store} {P : Store → Prop}
    (step : advance world code[1] s = some (2,t)) (rest : Returns world code 2 t P) :
    Returns world code 1 s P :=
  Returns.back (by rfl) (by decide) step rest

private theorem prefix_tag {s t : Store} {pc : Nat} {P : Store → Prop}
    (step : advance world code[2] s = some (pc,t)) (rest : Returns world code pc t P) :
    Returns world code 2 s P :=
  Returns.back (by rfl) (by decide) step rest

private theorem prefix_push {s t : Store} {P : Store → Prop}
    (step : advance world code[3] s = some (4,t)) (rest : Returns world code 4 t P) :
    Returns world code 3 s P :=
  Returns.back (by rfl) (by decide) step rest

private theorem prefix_parent {s t : Store} {P : Store → Prop}
    (step : advance world code[4] s = some (1,t)) (rest : Returns world code 1 t P) :
    Returns world code 4 s P :=
  Returns.back (by rfl) (by decide) step rest

theorem loop_exact {q : Query} (encode : Key q → Val) (st : RustSearchStorage.Store q)
    (gas : Nat) (id : Nat) (rev word : List Scalar) (s : Store)
    (h : LoopFrame encode st id rev s)
    (success : collectReversed st gas id rev = some word) :
    Returns world code 1 s (fun t => t 0 = text word) := by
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
        have edge : advance world code[2] indexed = some (5,tagged indexed 0) := by
          simpa [incoming] using tag_step ready found
        apply prefix_tag edge
        rw [← root.2]
        exact finish_returns ((tag_ready ready 0).1.2.2.2)
      | some p =>
        obtain ⟨parent,c⟩ := p
        have cont : parent < id ∧ collectReversed st gas parent (rev ++ [c]) = some word := by
          simpa [collectReversed,found,incoming] using success
        have edge : advance world code[2] indexed = some (3,tagged indexed 1) := by
          simpa [incoming] using tag_step ready found
        let taggedStore := tagged indexed 1
        let pushedStore := pushed taggedStore parent c rev
        have tr : indexFrame encode st id rev taggedStore := tag_ready ready 1
        apply prefix_tag edge
        apply prefix_push (push_step tr found incoming)
        have moved : pushedStore 8 = .nat parent := by simp [pushedStore,pushed,Store.set]
        apply prefix_parent (parent_step moved)
        exact ih parent (rev ++ [c]) (nextFrame pushedStore parent) (parent_ready tr parent c) cont.2

/-- Actual full interpreter execution on every successful source parent chain.
The existing ParentWF theorem below discharges this structural success
premise from the invariant maintained by the search, rather than assuming
a witness supplied by a caller. -/
theorem exact_success {q : Query} {img : Array String}
    (gate : body.check img = true) (encode : Key q → Val) (st : RustSearchStorage.Store q)
    (id : Nat) (word : List Scalar) (reconstructed : sourceReconstruct st id = some word) :
    ∃ fuel, ∀ extra, invoke img encode st id (fuel + extra) = some (text word) := by
  let s := start encode st id
  have init : advance world code[0] s = some (1,s.set 3 (vec [])) := rfl
  have ready : LoopFrame encode st id [] (s.set 3 (vec [])) := by
    simp [LoopFrame,s,start,Store.set]
  have later := loop_exact encode st st.nodes.length id [] word (s.set 3 (vec [])) ready reconstructed
  have whole : Returns world code 0 s (fun t => t 0 = text word) :=
    Returns.back (by rfl) (by decide) init later
  obtain ⟨fuel,out,returned,all⟩ := whole
  refine ⟨fuel,fun extra => ?_⟩
  have compiled : compile capture.text = some code := body.compiled gate
  unfold invoke
  rw [if_pos gate,compiled]
  change (run world code (fuel + extra) 0 s).map (· 0) = _
  rw [all extra]
  simp [returned]

theorem source_total {q : Query} {img : Array String} (gate : body.check img = true)
    (encode : Key q → Val) (st : RustSearchStorage.Store q)
    (parents : RustSearchWitness.ParentWF st) (id : Nat) (inRange : id < st.nodes.length) :
    ∃ word fuel, RustSearchWitness.reconstruct st id = some word ∧
      RustSearchWitness.Chain st id word ∧ word.length ≤ id ∧
      ∀ extra, invoke img encode st id (fuel + extra) = some (.str (RustSearchWitness.encode word)) := by
  obtain ⟨word,old,chain,bound⟩ := RustSearchWitness.reconstruct_admitted st parents id inRange
  have source : sourceReconstruct st id = some word := (SourceRelation.Search.source_reconstruct_exact st id).trans old
  obtain ⟨fuel,ran⟩ := exact_success gate encode st id word source
  exact ⟨word,fuel,old,chain,bound,ran⟩

theorem refused {q : Query} {img : Array String} (bad : body.check img = false)
    (encode : Key q → Val) (st : RustSearchStorage.Store q) (id fuel : Nat) :
    invoke img encode st id fuel = none := by simp [invoke,bad]

end RegexRel.OneReader.RelationReconstruct
