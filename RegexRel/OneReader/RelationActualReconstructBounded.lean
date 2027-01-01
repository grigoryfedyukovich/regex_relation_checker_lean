import RegexRel.OneReader.RelationActualReconstruct
import RegexRel.OneReader.MatchPathRun

/-! A uniform fuel bound for the exact native parent walk, in addition to
its existing existential termination theorem. Both searches can reserve
four blocks per allocated node plus four, without an oracle for the witness. -/
namespace RegexRel.OneReader.RelationActualNodes
open RustSearchMachine (Query Key)
open RustSearchStorage (Node nodeAt)
open RelationReconstruct (world vec charVals checkedIndex tagged pushed nextFrame parent_step text finish5 finish6 finish7 finish8
  finish5_step finish6_step finish7_step finish8_step)
open MatchSizeBuilderCalls (run_advance)
open SourceRelation.Search (collectReversed sourceReconstruct)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

private theorem finish_bounded {s : Store} {rev : List Scalar} (h : s 3 = vec rev) (extra : Nat) :
    (run world RelationReconstruct.code (5+extra) 5 s).map (· 0) = some (text rev.reverse) := by
  have ref : finish5 s 13 = .ref 3 [] := by simp [finish5,Store.set]
  have v : finish5 s 3 = vec rev := by simp [finish5,Store.set,h]
  have v' : finish6 (finish5 s) rev 3 = vec rev.reverse := by simp [finish6,Store.set]
  have v'' : finish7 (finish6 (finish5 s) rev) rev 15 = .node "IntoChars" (charVals rev.reverse) := by simp [finish7,Store.set]
  rw [show 5+extra = (4+extra)+1 by omega,run_advance (by rfl) (finish5_step s),
    show 4+extra = (3+extra)+1 by omega,run_advance (by rfl) (finish6_step ref v),
    show 3+extra = (2+extra)+1 by omega,run_advance (by rfl) (finish7_step v'),
    show 2+extra = (1+extra)+1 by omega,run_advance (by rfl) (finish8_step v'')]
  rw [show 1+extra=extra+1 by omega]
  rfl

private theorem tagged_ready {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} (h : indexFrame encode st id rev s) (t : Nat) :
    indexFrame encode st id rev (tagged s t) := by
  rcases h with ⟨⟨h1,h17,h2,h3⟩,h4⟩
  simp [indexFrame,LoopFrame,tagged,Store.set,h1,h17,h2,h3,h4]

theorem loop_bounded {q : Query} (encode : Key q → Val) (st : RustSearchStorage.Store q)
    (gas id : Nat) (rev word : List Scalar) (s : Store) (h : LoopFrame encode st id rev s)
    (success : collectReversed st gas id rev = some word) (extra : Nat) :
    (run world RelationReconstruct.code (4*gas+3+extra) 1 s).map (· 0) = some (text word) := by
  induction gas generalizing id rev s with
  | zero => simp [collectReversed] at success
  | succ gas ih =>
    cases found : nodeAt st id with
    | none => simp [collectReversed,found] at success
    | some n =>
      let indexed := checkedIndex s id st.nodes.length
      have ready : indexFrame encode st id rev indexed := index_ready h
      rw [show 4*(gas+1)+3+extra = (4*gas+6+extra)+1 by omega,run_advance (by rfl) (index_step h found)]
      cases incoming : n.incoming with
      | none =>
        have root : id = 0 ∧ rev.reverse = word := by simpa [collectReversed,found,incoming] using success
        have edge : advance world RelationReconstruct.code[2] indexed = some (5,tagged indexed 0) := by simpa [incoming] using tag_step ready found
        rw [show 4*gas+6+extra = (5+(4*gas+extra))+1 by omega,run_advance (by rfl) edge]
        rw [← root.2]
        exact finish_bounded (tagged_ready ready 0).1.2.2.2 (4*gas+extra)
      | some p =>
        obtain ⟨parent,c⟩ := p
        have cont : parent < id ∧ collectReversed st gas parent (rev ++ [c]) = some word := by simpa [collectReversed,found,incoming] using success
        have edge : advance world RelationReconstruct.code[2] indexed = some (3,tagged indexed 1) := by simpa [incoming] using tag_step ready found
        let taggedStore := tagged indexed 1
        let pushedStore := pushed taggedStore parent c rev
        have tr : indexFrame encode st id rev taggedStore := tagged_ready ready 1
        have moved : pushedStore 8 = .nat parent := by simp [pushedStore,pushed,Store.set]
        rw [show 4*gas+6+extra = (4*gas+5+extra)+1 by omega,run_advance (by rfl) edge,
          show 4*gas+5+extra = (4*gas+4+extra)+1 by omega,run_advance (by rfl) (push_step tr found incoming),
          show 4*gas+4+extra = (4*gas+3+extra)+1 by omega,run_advance (by rfl) (parent_step moved)]
        exact ih parent (rev ++ [c]) (nextFrame pushedStore parent) (parent_ready tr parent c) cont.2

/-- Actual native raw reconstruction terminates with a bound uniform in its
source witness and the length of the parent vector. -/
theorem raw_bounded {q : Query} {img : Array String} (gate : RelationReconstruct.body.check img = true)
    (encode : Key q → Val) (st : RustSearchStorage.Store q) (id : Nat) (word : List Scalar)
    (source : RustSearchWitness.reconstruct st id = some word) (s : Store) (r : Val)
    (read : RelationSearch.deref s r = some (nodesVal encode st)) (fuel : Nat)
    (enough : 4*st.nodes.length+4 ≤ fuel) :
    RelationSearch.reconstructRaw img s r id fuel = some (text word) := by
  let start := RelationSearch.rawReconstructFrame (nodesVal encode st) id
  have initialized : advance world RelationReconstruct.code[0] start = some (1,start.set 3 (vec [])) := rfl
  have ready : LoopFrame encode st id [] (start.set 3 (vec [])) := by simp [LoopFrame,start,RelationSearch.rawReconstructFrame,Store.set]
  have reconstructed : sourceReconstruct st id = some word := (SourceRelation.Search.source_reconstruct_exact st id).trans source
  have compiled : compile RelationReconstruct.capture.text = some RelationReconstruct.code := RelationReconstruct.body.compiled gate
  simp only [RelationSearch.reconstructRaw,gate,ite_true,read,compiled,Option.bind_some]
  change (run world RelationReconstruct.code fuel 0 start).map (· 0) = _
  have eq : fuel = (4*st.nodes.length+3+(fuel-(4*st.nodes.length+4)))+1 := by omega
  rw [eq,run_advance (by rfl) initialized]
  exact loop_bounded encode st st.nodes.length id [] word _ ready reconstructed _

/-- The existing ParentWF invariant discharges source reconstruction success
at any in-range head; the caller supplies only the uniform fuel budget. -/
theorem raw_bounded_total {q : Query} {img : Array String} (gate : RelationReconstruct.body.check img = true)
    (encode : Key q → Val) (st : RustSearchStorage.Store q) (parents : RustSearchWitness.ParentWF st)
    (id : Nat) (inside : id < st.nodes.length) (s : Store) (r : Val)
    (read : RelationSearch.deref s r = some (nodesVal encode st)) (fuel : Nat)
    (enough : 4*st.nodes.length+4 ≤ fuel) :
    ∃ word, RustSearchWitness.reconstruct st id = some word ∧ RustSearchWitness.Chain st id word ∧ word.length ≤ id ∧
      RelationSearch.reconstructRaw img s r id fuel = some (.str (RustSearchWitness.encode word)) := by
  obtain ⟨word,source,chain,small⟩ := RustSearchWitness.reconstruct_admitted st parents id inside
  exact ⟨word,source,chain,small,raw_bounded gate encode st id word source s r read fuel enough⟩

end RegexRel.OneReader.RelationActualNodes
