import RegexRel.OneReader.RelationOutgoingInner

namespace RegexRel.OneReader.RelationOutgoing
open RustNfaArena
open RustNfaOutgoing (selectedRows labels)
open RustAstAdapter (CheckedSet)
open BuilderLeaves (edgeVal stateVal)
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

def encodeLabel (x : CheckedSet) : Val := CharSets.charset x.val
def blank : Store := fun _ => .released

/-- Iterator service actually invokes the captured transition-to-label
closure, then dereferences its returned ordinary shared reference. -/
def fetchLabel (img : Array String) (t : Val) : Option Val := do
  let frame := Leaves.refFrame blank 2 t
  let .ref root path ← Leaves.runChecked Leaves.Id.outgoingLabel.capture img Leaves.world frame | none
  sub (frame root) path

theorem fetch_exact {img : Array String} (ok : Leaves.Id.outgoingLabel.capture.check img = true)
    (t : Transition) : fetchLabel img (edgeVal t) = some (encodeLabel t.label) := by
  unfold fetchLabel
  dsimp only
  rw [Leaves.runChecked_eq _ _ _ _ ok]
  have actual := Leaves.outgoingLabel_exact blank (encodeLabel t.label) (.nat t.target)
  change (do let .ref r p ← Leaves.runText Leaves.Id.outgoingLabel.capture Leaves.world
                (Leaves.refFrame blank 2 (.node "Transition" [encodeLabel t.label,.nat t.target])) | none
             sub (Leaves.refFrame blank 2 (.node "Transition" [encodeLabel t.label,.nat t.target]) r) p) = _
  rw [actual.1]
  exact actual.2

theorem fetch_all {img : Array String} (ok : Leaves.Id.outgoingLabel.capture.check img = true)
    (ts : List Transition) :
    (ts.map edgeVal).mapM (fetchLabel img) = some (ts.map (fun x => encodeLabel x.label)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [List.mapM_cons,fetch_exact ok,ih]

/-- Consume the actual inner iterator plan, not the model's outgoing list. -/
def pullInner (img : Array String) (g : Nfa) (id : Nat) : Option (List Val) := do
  let .node "Map" [.node "Iter" [.ref r p],.node "LabelClosure" []] ← inner.invoke img world (innerFrame g id) | none
  let .node "slice" xs ← sub (innerFrame g id r) p | none
  xs.mapM (fetchLabel img)

theorem pullInner_exact {img : Array String} (ok : inner.check img = true)
    (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (g : Nfa) (id : Nat) (row : State) (found : g.states[id]? = some row) :
    pullInner img g id = some (row.transitions.map (fun t => encodeLabel t.label)) := by
  unfold pullInner
  rw [inner_exact ok g id row found]
  simp [innerPlan,innerFrame,base,Store.set,BuilderEntry.encodeNfa,BuilderEntry.nfa,
    BuilderEntry.vec,stateVal,BuilderLeaves.vec,sub,found,fetch_all leaf]

def pullAll (img : Array String) (g : Nfa) : List Nat → Option (List Val)
  | [] => some []
  | id::more => do
    let one ← pullInner img g id
    let tail ← pullAll img g more
    return one ++ tail

theorem pullAll_exact {img : Array String} (ok : inner.check img = true)
    (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (g : Nfa) (ids : List Nat) (rows : List State)
    (read : selectedRows g.states ids = some rows) :
    pullAll img g ids = some ((labels rows).map encodeLabel) := by
  induction ids generalizing rows with
  | nil =>
    simp [selectedRows] at read
    subst rows
    rfl
  | cons id ids ih =>
    unfold selectedRows at read
    obtain ⟨row,one,restEq⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail,readTail,joined⟩ := Option.bind_eq_some_iff.mp restEq
    have equal : row::tail = rows := Option.some.inj joined
    subst rows
    simp [pullAll,pullInner_exact ok leaf g id row one,ih tail readTail,labels,List.map_map]

def invoke (img : Array String) (g : Nfa) (ids : List Nat) : Option (List Val) := do
  guard (gate img)
  let .node "FlatMap" [.node "Iter" [.ref r p],.node closure [.ref 20 []]] ← outer.invoke img world (base g ids) | none
  guard (closure = closureName)
  let indexes ← (sub (base g ids r) p).bind TimedWorker.getVec
  pullAll img g indexes

theorem exact_success {img : Array String} (ok : gate img = true) (g : Nfa) (ids : List Nat)
    (rows : List State) (read : selectedRows g.states ids = some rows) :
    invoke img g ids = some ((labels rows).map encodeLabel) := by
  have parts : outer.check img = true ∧ inner.check img = true ∧
      Leaves.Id.outgoingLabel.capture.check img = true := by simpa [gate,Bool.and_eq_true,and_assoc] using ok
  simp [invoke,guard,ok,outer_exact parts.1,outerPlan,base,sub,closureName,pullAll_exact parts.2.1 parts.2.2 g ids rows read]

/-- Successful reconstruction of all outgoing labels for a canonical
subset follows from the independent source graph invariant. Both relation
searches can reuse precisely this result. -/
theorem source_total {img : Array String} (ok : gate img = true) (g : Nfa) (ids : List Nat)
    (canonical : RustNfaSubset.Canonical g.states.length ids) :
    ∃ result, RustNfaOutgoing.outgoing g ids = some result ∧
      invoke img g ids = some (result.map encodeLabel) := by
  obtain ⟨rows,read,_⟩ := RustNfaOutgoing.selected_sublist g.states ids canonical
  exact ⟨labels rows,by simp [RustNfaOutgoing.outgoing,read], exact_success ok g ids rows read⟩

theorem denied {img : Array String} (bad : gate img = false) (g : Nfa) (ids : List Nat) :
    invoke img g ids = none := by simp [invoke,guard,bad]

end RegexRel.OneReader.RelationOutgoing
