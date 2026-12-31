import RegexRel.OneReader.NfaClosureRun

/-! The three loops of epsilon closure, with the seed cursor, stack and
epsilon-edge cursor as separate invariants. -/
namespace RegexRel.OneReader.NfaClosure

open RustNfaArena (Nfa State)
open RustNfaClosure (Worklist)
open NfaMatches (encoded)
open NfaStep (packedMarks)

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set, ne]
@[local simp] private theorem releasesOther (s : Store) {k : Nat} (v : Val) (ne : 48 ≠ k) :
    releases (s.set k v) = releases s := by simp [releases, ne]
@[local simp] private theorem releasesRecord (s : Store) (v : Val) :
    releases (record s v) = releases s ++ [v] := by simp [releases, record]
@[local simp] private theorem recordReads (s : Store) {k : Nat} (v : Val) (ne : k ≠ 48) :
    record s v k = s k := by simp [record, ne]

private theorem sub_append (v : Val) (first last : List Nat) :
    sub v (first ++ last) = (sub v first).bind (sub · last) := by
  induction first generalizing v with
  | nil => rfl
  | cons _ _ ih => cases v <;> simp [sub, ih, Option.bind_assoc]

/-- Closure reads only the first Nfa field and the first field of each
State. The remaining fields are retained unchanged in the captured run. -/
structure EpsilonView where
  rowTail : State → List Val
  graphTail : List Val

def EpsilonView.row (view : EpsilonView) (row : State) : Val :=
  .node "State" (encoded row.epsilon :: view.rowTail row)

def EpsilonView.graph (view : EpsilonView) (g : Nfa) : Val :=
  .node "Nfa" (.node "slice" (g.states.map view.row) :: view.graphTail)

def EpsilonView.enter (view : EpsilonView) (g : Nfa) (seedPacket : Val) (s : Store) : Store :=
  ((s.set 47 (view.graph g)).set 1 graphRef).set 2 seedPacket

private theorem read_row {graph : EpsilonView} {g : Nfa} {origin : Nat} {row : State} (found : g.states[origin]? = some row) :
    sub (graph.graph g) [0, origin] = some (graph.row row) := by
  simp [EpsilonView.graph, sub, found]

private theorem read_edge {graph : EpsilonView} {g : Nfa} {origin : Nat} {row : State} (found : g.states[origin]? = some row)
    {pre tail : List Nat} {target : Nat} (edges : row.epsilon = pre ++ target :: tail) :
    sub (graph.graph g) [0, origin, 0, pre.length] = some (.nat target) := by
  change sub (graph.graph g) ([0, origin] ++ [0, pre.length]) = _
  rw [sub_append, read_row found]
  simp [EpsilonView.row, encoded, sub, edges]

private theorem set_mark {marks : List Bool} {id : Nat} {old : Bool} (found : marks[id]? = some old) :
    put (.bool true) (packedMarks marks) [id] = some (packedMarks (marks.set id true)) := by
  simp [packedMarks, put, found]

private structure Fixed (graphView : EpsilonView) (g : Nfa) (log : List Val) (s : Store) : Prop where
  receiver : s 1 = graphRef
  graph : s 47 = graphView.graph g
  history : releases s = log

private def Within (slots budget pc : Nat) (s : Store) (P : Store → Prop) : Prop :=
  ∃ t, P t ∧ run (world slots callbackCode) code budget pc s = some t

private theorem Within.back {slots pc s next t P fuel} {c : Code}
    (atPc : code[pc]? = some c) (live : c.last ≠ .ret)
    (moved : advance (world slots callbackCode) c s = some (next, t))
    (rest : Within slots fuel next t P) :
    Within slots (fuel + 1) pc s P := by
  obtain ⟨final, post, ran⟩ := rest
  simp only [advance, Option.bind_eq_some_iff] at moved
  obtain ⟨m, body, nextStep⟩ := moved
  exact ⟨final, post, by simp [run, atPc, live, body, nextStep, ran]⟩

private theorem Within.widen {slots fuel fuel' pc s P}
    (enough : fuel ≤ fuel') (proved : Within slots fuel pc s P) : Within slots fuel' pc s P := by
  obtain ⟨final, post, ran⟩ := proved
  obtain ⟨left, rfl⟩ := Nat.le.dest enough
  exact ⟨final, post, run_add_fuel ran left⟩

section ServiceEquations
variable (slots : Nat) (s : Store) (v : Val) (i : Nat) (data : List Val)

@[local simp] private theorem noneTag : (world slots callbackCode).tagNumber "None" = 0 := rfl
@[local simp] private theorem someTag : (world slots callbackCode).tagNumber "Some" = 1 := rfl
@[local simp] private theorem callbackConst : (world slots callbackCode).const closureConst = some (collected "closure") := rfl
@[local simp] private theorem callLen : (world slots callbackCode).call lenName [v] s =
    (slice s v).map (fun (_,_,xs) => (.nat xs.length, s)) := rfl
@[local simp] private theorem callMarks (b : Bool) : (world slots callbackCode).call marksName [.bool b,.nat i] s =
    some (packedMarks (List.replicate i b), s) := rfl
@[local simp] private theorem callStack : (world slots callbackCode).call stackName [] s = some (encoded [], s) := rfl
@[local simp] private theorem callIntoSeeds : (world slots callbackCode).call initSeedsName [v] s = intoSeeds s v := rfl
@[local simp] private theorem callNextSeed : (world slots callbackCode).call nextSeedName [v] s = nextSeed s v := rfl
@[local simp] private theorem callIntoEdges : (world slots callbackCode).call initEdgesName [v] s = intoEdges s v := rfl
@[local simp] private theorem callNextEdge : (world slots callbackCode).call nextEdgeName [v] s = nextEdge s v := rfl
@[local simp] private theorem callState : (world slots callbackCode).call stateName [v,.nat i] s = indexRef s v i := rfl
@[local simp] private theorem callMark : (world slots callbackCode).call markName [v,.nat i] s = indexRef s v i := rfl
@[local simp] private theorem callMarkMut : (world slots callbackCode).call markMutName [v,.nat i] s = indexRef s v i := rfl
@[local simp] private theorem callPush : (world slots callbackCode).call pushName [.ref 6 [],.nat i] s = push slots s i := rfl
@[local simp] private theorem callPop : (world slots callbackCode).call popName [.ref 6 []] s = pop s := rfl
@[local simp] private theorem callMarkIter : (world slots callbackCode).call markIterName [.node "slice" data] s =
    some (.node "MarksIter" data,s) := rfl
@[local simp] private theorem callEnumerate : (world slots callbackCode).call enumerateName [.node "MarksIter" data] s =
    some (.node "EnumeratedMarks" data,s) := rfl
@[local simp] private theorem callFilter : (world slots callbackCode).call filterName
    [.node "EnumeratedMarks" data, .node "closure" []] s = some (.node "FilterMarks" data,s) := rfl
@[local simp] private theorem callCollect : (world slots callbackCode).call collectName [.node "FilterMarks" data] s =
    collect callbackCode s data := rfl
@[local simp] private theorem callDropSeed : (world slots callbackCode).call "@drop" [.ref 8 [],v] s =
    some (unitValue,record s v) := rfl
@[local simp] private theorem callDropStack : (world slots callbackCode).call "@drop" [.ref 6 [],v] s =
    some (unitValue,record s v) := rfl
end ServiceEquations

attribute [local simp] noneTag someTag callbackConst callLen callMarks callStack callIntoSeeds
  callNextSeed callIntoEdges callNextEdge callState callMark callMarkMut callPush callPop
  callMarkIter callEnumerate callFilter callCollect callDropSeed callDropStack

local macro "closureBlock" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by simp [call]) (by
     simp [advance, assignAll, Rhs.eval, Arg.eval, load, store, locate, walk, sub, put, End.next,
       dropArgs, finishDrop, truth, arg, set, borrow, copyFrom, disc, call,
       graphRef, slice, indexRef, intoEdges, nextEdge, intoSeeds, nextSeed, push, pop,
       someValue, noneValue, unitValue, $h,*]
     <;> first | exact ⟨rfl, rfl⟩ | rfl) ?_))

private def seedFuel : List Nat → Nat
  | [] => 3
  | _ :: rest => seedFuel rest + 6

private def seedsReleased (log : List Val) := log ++ [seedIter []]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
private theorem seeds_returns {graphView : EpsilonView} (g : Nfa) (slots : Nat) (log : List Val) (P : Store → Prop)
    (remains : Nat) (ids : List Nat) (work final : Worklist)
    (computed : RustNfaClosure.scan slots ids work = some final) (s : Store)
    (fixed : Fixed graphView g log s) (cursor : s 8 = seedIter ids)
    (marks : s 3 = packedMarks work.marks) (stack : s 6 = packedStack work)
    (resume : ∀ t, Fixed graphView g (seedsReleased log) t → t 8 = .released →
      t 3 = packedMarks final.marks → t 6 = packedStack final →
      Within slots remains 13 t P) :
    Within slots (remains + seedFuel ids) 5 s P := by
  induction ids generalizing work s with
  | nil =>
    rw [seedFuel]
    have same : work = final := Option.some.inj computed
    subst final
    closureBlock [cursor, seedIter]
    closureBlock []
    closureBlock [cursor]
    apply resume
    · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.history, seedsReleased]⟩
    · simp
    · simp [marks]
    · simp [stack]
  | cons id tail ih =>
    rw [seedFuel, ← Nat.add_assoc]
    cases marked : work.marks[id]? with
    | none => simp [RustNfaClosure.scan, RustNfaClosure.mark, marked] at computed
    | some b =>
      have indexed : (work.marks.map Val.bool)[id]? = some (.bool b) := by simp [marked]
      have read : sub (packedMarks work.marks) [id] = some (.bool b) := by simp [packedMarks, sub, indexed]
      closureBlock [cursor, seedIter]
      closureBlock []
      closureBlock [marks, packedMarks, indexed]
      cases b with
      | true =>
        closureBlock [marks, read]
        have later : RustNfaClosure.scan slots tail work = some final := by
          simpa [RustNfaClosure.scan, RustNfaClosure.mark, marked] using computed
        apply Within.widen (Nat.le_add_right (remains + seedFuel tail) 2)
        apply ih work later
        · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.history]⟩
        · rfl
        · simp [marks]
        · simp [stack]
      | false =>
        closureBlock [marks, read]
        by_cases room : work.pending.length < slots
        · let updated : Worklist := ⟨work.marks.set id true, id :: work.pending⟩
          have later : RustNfaClosure.scan slots tail updated = some final := by
            simpa [RustNfaClosure.scan, RustNfaClosure.mark, marked, room, updated] using computed
          have changed := set_mark marked
          closureBlock [marks, packedMarks, indexed]
          closureBlock [marks, stack, packedStack, room, changed]
          apply ih updated later
          · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.history]⟩
          · rfl
          · simp [updated]
          · simp [packedStack, updated]
        · simp [RustNfaClosure.scan, RustNfaClosure.mark, marked, room] at computed

private def edgeFuel : List Nat → Nat
  | [] => 2
  | _ :: tail => edgeFuel tail + 6

private theorem edgeFuel_eq (edges : List Nat) : edgeFuel edges = 2 + 6 * edges.length := by
  induction edges with
  | nil => rfl
  | cons id tail ih => simp only [edgeFuel, ih, List.length_cons]; omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
private theorem edges_returns {graphView : EpsilonView} (g : Nfa) (slots : Nat) (log : List Val) (P : Store → Prop)
    (remains origin : Nat) (row : State) (rowAt : g.states[origin]? = some row)
    (pre ids : List Nat) (view : row.epsilon = pre ++ ids) (work final : Worklist)
    (computed : RustNfaClosure.scan slots ids work = some final) (s : Store)
    (fixed : Fixed graphView g log s) (sealed : s 8 = .released)
    (cursor : s 28 = edgesIter 47 [0, origin, 0] pre.length ids.length)
    (marks : s 3 = packedMarks work.marks) (stack : s 6 = packedStack work)
    (resume : ∀ t, Fixed graphView g log t → t 8 = .released → t 3 = packedMarks final.marks →
      t 6 = packedStack final → Within slots remains 13 t P) :
    Within slots (remains + edgeFuel ids) 18 s P := by
  induction ids generalizing pre work s with
  | nil =>
    rw [edgeFuel]
    have same : work = final := Option.some.inj computed
    subst final
    closureBlock [cursor, edgesIter]
    closureBlock []
    apply resume
    · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.history]⟩
    · simp [sealed]
    · simp [marks]
    · simp [stack]
  | cons id tail ih =>
    rw [edgeFuel, ← Nat.add_assoc]
    have atId : sub (s 47) [0, origin, 0, pre.length] = some (.nat id) := by
      rw [fixed.graph]
      exact read_edge rowAt view
    have nextView : row.epsilon = (pre ++ [id]) ++ tail := by simpa [List.append_assoc] using view
    cases marked : work.marks[id]? with
    | none => simp [RustNfaClosure.scan, RustNfaClosure.mark, marked] at computed
    | some b =>
      have indexed : (work.marks.map Val.bool)[id]? = some (.bool b) := by simp [marked]
      have read : sub (packedMarks work.marks) [id] = some (.bool b) := by simp [packedMarks, sub, indexed]
      closureBlock [cursor, edgesIter]
      closureBlock []
      closureBlock [atId, marks, packedMarks, indexed]
      cases b with
      | true =>
        closureBlock [marks, read]
        have later : RustNfaClosure.scan slots tail work = some final := by
          simpa [RustNfaClosure.scan, RustNfaClosure.mark, marked] using computed
        apply Within.widen (Nat.le_add_right (remains + edgeFuel tail) 2)
        apply ih (pre ++ [id]) nextView work later
        · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.history]⟩
        · simp [sealed]
        · simp [edgesIter]
        · simp [marks]
        · simp [stack]
      | false =>
        closureBlock [marks, read]
        by_cases room : work.pending.length < slots
        · let updated : Worklist := ⟨work.marks.set id true, id :: work.pending⟩
          have later : RustNfaClosure.scan slots tail updated = some final := by
            simpa [RustNfaClosure.scan, RustNfaClosure.mark, marked, room, updated] using computed
          have changed := set_mark marked
          closureBlock [atId, marks, packedMarks, indexed]
          closureBlock [atId, marks, stack, packedStack, room, changed]
          apply ih (pre ++ [id]) nextView updated later
          · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.history]⟩
          · simp [sealed]
          · simp [edgesIter]
          · simp [updated]
          · simp [packedStack, updated]
        · simp [RustNfaClosure.scan, RustNfaClosure.mark, marked, room] at computed

private def maxScanFuel (g : Nfa) : Nat :=
  2 + 6 * (g.states.map fun row => row.epsilon.length).sum

private theorem member_le_sum (xs : List Nat) {n : Nat} (present : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at present
  | cons x rest ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp present with rfl | h
    · omega
    · have := ih h
      omega

private theorem edgeFuel_le {g : Nfa} {row : State} (present : row ∈ g.states) :
    edgeFuel row.epsilon ≤ maxScanFuel g := by
  rw [edgeFuel_eq, maxScanFuel]
  have width : row.epsilon.length ≤ (g.states.map fun row => row.epsilon.length).sum :=
    member_le_sum _ (List.mem_map_of_mem present)
  omega

private def drainFuel (g : Nfa) : Nat → Nat
  | 0 => 8
  | n + 1 => drainFuel g n + maxScanFuel g + 5

private theorem drainFuel_min (g : Nfa) : ∀ n, 8 ≤ drainFuel g n
  | 0 => by rfl
  | n + 1 => by
    have := drainFuel_min g n
    rw [drainFuel]
    omega

def fuel (g : Nfa) (seeds : List Nat) : Nat :=
  drainFuel g g.states.length + seedFuel seeds + 5

private def post (graph : Val) (log : List Val) (marks : List Bool) (t : Store) : Prop :=
  output t = (encoded (RustNfaSubset.enumerateMarks marks), .released, .released, log ++ [encoded []]) ∧ t 47 = graph

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
private theorem finish_returns {graphView : EpsilonView} (g : Nfa) (slots : Nat) (log : List Val) (marks : List Bool)
    (s : Store) (fixed : Fixed graphView g log s) (sealed : s 8 = .released)
    (visited : s 3 = packedMarks marks) (empty : s 6 = encoded []) :
    Within slots 8 13 s (post (graphView.graph g) log marks) := by
  closureBlock [empty]
  closureBlock []
  closureBlock [visited, packedMarks]
  closureBlock []
  closureBlock [collected]
  closureBlock [collect_marks]
  closureBlock [empty]
  refine ⟨_, ?_, rfl⟩
  simp [post, output, sealed, fixed.history, fixed.graph]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
private theorem drain_returns {graphView : EpsilonView} (g : Nfa) (slots : Nat) (log : List Val) (steps : Nat)
    (work final : Worklist) (computed : RustNfaClosure.drain g slots steps work = some final)
    (s : Store) (fixed : Fixed graphView g log s) (sealed : s 8 = .released)
    (marks : s 3 = packedMarks work.marks) (stack : s 6 = packedStack work) :
    Within slots (drainFuel g steps) 13 s (post (graphView.graph g) log final.marks) := by
  induction steps generalizing work s with
  | zero =>
    cases pending : work.pending with
    | nil =>
      have same : work = final := by simpa [RustNfaClosure.drain, pending] using computed
      subst final
      exact finish_returns g slots log _ s fixed sealed marks (by simpa [packedStack, pending] using stack)
    | cons => simp [RustNfaClosure.drain, pending] at computed
  | succ n ih =>
    cases pending : work.pending with
    | nil =>
      have same : work = final := by simpa [RustNfaClosure.drain, pending] using computed
      subst final
      apply Within.widen (drainFuel_min g (n + 1))
      exact finish_returns g slots log _ s fixed sealed marks (by simpa [packedStack, pending] using stack)
    | cons origin rest =>
      cases found : RustNfaArena.readState g.states origin with
      | none => simp [RustNfaClosure.drain, pending, found] at computed
      | some row =>
        let popped : Worklist := { work with pending := rest }
        cases scanned : RustNfaClosure.scan slots row.epsilon popped with
        | none => simp [RustNfaClosure.drain, pending, found, popped, scanned] at computed
        | some middle =>
          have later : RustNfaClosure.drain g slots n middle = some final := by
            simpa [RustNfaClosure.drain, pending, found, popped, scanned] using computed
          have rowAt : g.states[origin]? = some row := found
          rw [drainFuel]
          closureBlock [stack, packedStack, pending]
          closureBlock []
          closureBlock [fixed.receiver, fixed.graph, EpsilonView.graph, rowAt]
          closureBlock [fixed.graph, EpsilonView.graph, EpsilonView.row, rowAt, encoded]
          closureBlock []
          apply Within.widen (Nat.add_le_add_left (edgeFuel_le (List.mem_of_getElem? rowAt)) (drainFuel g n))
          apply edges_returns (graphView := graphView) g slots log (post (graphView.graph g) log final.marks) (drainFuel g n) origin row rowAt
            [] row.epsilon rfl popped middle scanned
          · exact ⟨by simp [fixed.receiver], by simp [fixed.graph], by simp [fixed.history]⟩
          · simp [sealed]
          · simp
          · simp [marks, popped]
          · simp [packedStack, popped, encoded, List.map_reverse]
          · intro t fixed' sealed' marks' stack'
            exact ih middle later t fixed' sealed' marks' stack'

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
private theorem returns {graphView : EpsilonView} (g : Nfa) (slots : Nat) (seeds : List Nat) (s : Store)
    {packet : Val} (decoded : decodeSeedPacket packet = some seeds) (marks : List Bool) (modeled : RustNfaClosure.closureMarks g slots seeds = some marks) :
    Within slots (fuel g seeds) 0 (graphView.enter g packet s) (post (graphView.graph g) (seedsReleased (releases s)) marks) := by
  cases seeded : RustNfaClosure.scan slots seeds (RustNfaClosure.initial g.states.length) with
  | none => simp [RustNfaClosure.closureMarks, seeded] at modeled
  | some work =>
    cases drained : RustNfaClosure.drain g slots g.states.length work with
    | none => simp [RustNfaClosure.closureMarks, seeded, drained] at modeled
    | some final =>
      have same : final.marks = marks := by simpa [RustNfaClosure.closureMarks, seeded, drained] using modeled
      rw [← same, fuel]
      closureBlock [EpsilonView.enter, EpsilonView.graph]
      closureBlock []
      closureBlock []
      closureBlock [EpsilonView.enter, decoded]
      closureBlock []
      apply seeds_returns (graphView := graphView) g slots (releases s) (post (graphView.graph g) (seedsReleased (releases s)) final.marks)
        (drainFuel g g.states.length) seeds (RustNfaClosure.initial g.states.length) work seeded
      · exact ⟨by simp [EpsilonView.enter, graphRef], by simp [EpsilonView.enter, EpsilonView.graph],
          by simp [EpsilonView.enter]⟩
      · simp
      · simp [RustNfaClosure.initial]
      · simp [packedStack, RustNfaClosure.initial]
      · intro t fixed sealed marks stack
        exact drain_returns g slots (seedsReleased (releases s)) g.states.length work final drained t fixed sealed marks stack

theorem epsilon_view_run (view : EpsilonView) (g : Nfa) (slots : Nat) (seeds : List Nat) (s : Store)
    {packet : Val} (decoded : decodeSeedPacket packet = some seeds) (marks : List Bool) (modeled : RustNfaClosure.closureMarks g slots seeds = some marks) :
    ∃ t, t 0 = encoded (RustNfaSubset.enumerateMarks marks) ∧ t 47 = view.graph g ∧
      run (world slots callbackCode) code (fuel g seeds) 0 (view.enter g packet s) = some t := by
  obtain ⟨t,post,ran⟩ := returns (graphView := view) g slots seeds s decoded marks modeled
  exact ⟨t,congrArg Prod.fst post.1,post.2,ran⟩

theorem checked_returns {image : Array String} (ok : check image = true)
    (g : Nfa) (slots : Nat) (seeds : List Nat) (s : Store)
    (marks : List Bool) (modeled : RustNfaClosure.closureMarks g slots seeds = some marks) :
    runChecked image g slots seeds s (fuel g seeds) =
      some (encoded (RustNfaSubset.enumerateMarks marks), .released, .released,
        releases s ++ [seedIter [], encoded []]) := by
  obtain ⟨t, view, ran⟩ := returns (graphView := ⟨fun _ => [],[]⟩) g slots seeds s
    (decodeSeedPacket_encoded seeds) marks modeled
  have old : run (world slots callbackCode) code (fuel g seeds) 0 (entered g seeds s) = some t := ran
  simpa [runChecked_eq ok, old, post, seedsReleased, List.append_assoc] using view.1

def linkedClosure (image : Array String) (g : Nfa) (slots : Nat) (s : Store) (seeds : List Nat) :
    Option (List Nat) :=
  (runChecked image g slots seeds s (fuel g seeds)).bind fun out => NfaMatches.decodeSubset out.1

theorem linked_exact {image : Array String} (ok : check image = true)
    {resources : RustNfaArena.Resources} {g : Nfa} (valid : RustNfaArena.NfaWF resources g)
    (slots : Nat) (room : g.states.length ≤ slots) (s : Store) (ids : List Nat)
    (bounded : ∀ id ∈ ids, id < g.states.length) :
    linkedClosure image g slots s ids = RustNfaSubset.closureSubset g slots ids := by
  obtain ⟨marks, result, _, _⟩ := RustNfaClosure.closure_marks_contract resources g valid slots room ids bounded
  simp [linkedClosure, checked_returns ok g slots ids s marks result, RustNfaSubset.closureSubset, result]


end RegexRel.OneReader.NfaClosure
