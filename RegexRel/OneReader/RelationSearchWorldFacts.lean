import RegexRel.OneReader.RelationSearchWorld
import RegexRel.OneReader.RelationSearchStorageFacts

/-! Local equations for the common world. Proofs of the loop can rewrite
one reached service at a time without unfolding the whole dispatch tree. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open TimedWorker (vec getVec)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

@[simp] theorem call_now (img q svc s) :
    (world img q svc).call "Instant::now" [] s =
      (consumeClock svc s none).map (fun (n,t) => (.nat n,t)) := by
  change (consumeClock svc s none).bind _ = _
  cases consumeClock svc s none <;> rfl

@[simp] theorem call_duration (img q svc s ms) :
    (world img q svc).call "Duration::from_millis" [.nat ms] s =
      some (.nat (ms*1000000),s) := rfl

theorem call_elapsed (img q svc s r old) (read : deref s r = some (.nat old)) :
    (world img q svc).call "Instant::elapsed" [r] s =
      (consumeClock svc s (some old)).map (fun (ns,t) => (.nat ns,t)) := by
  change (deref s r).bind _ = _
  rw [read]
  change (consumeClock svc s (some old)).bind _ = _
  cases consumeClock svc s (some old) <;> rfl

theorem call_ge (img q svc s a b n m) (left : deref s a = some (.nat n)) (right : deref s b = some (.nat m)) :
    (world img q svc).call "<Duration as PartialOrd>::ge" [a,b] s =
      some (.bool (decide (m≤n)),s) := by
  change (deref s a).bind _ = _
  rw [left]
  change (deref s b).bind _ = _
  rw [right]
  rfl

theorem call_millis (img q svc s r n) (read : deref s r = some (.nat n)) :
    (world img q svc).call "Duration::as_millis" [r] s =
      some (.nat (n/1000000),s) := by
  change (deref s r).bind _ = _
  rw [read]
  rfl

@[simp] theorem call_start (img q svc s r) :
    (world img q svc).call "Nfa::start_subset" [r] s =
      (startCall img s r).map (·,s) := rfl

@[simp] theorem call_step (img q svc s r k c) :
    (world img q svc).call "Nfa::step" [r,k,.char c] s =
      (stepCall img s r k c).map (·,s) := rfl

@[simp] theorem call_accept (img q svc s r k) :
    (world img q svc).call "Nfa::is_accepting" [r,k] s =
      (acceptCall img s r k).map (·,s) := rfl

@[simp] theorem call_outgoing (img q svc s r k) :
    (world img q svc).call "Nfa::outgoing_sets" [r,k] s =
      (outgoingPlan img s r k).map (·,s) := rfl

theorem call_clone (img q svc s r) :
    (world img q svc).call ("<" ++ keyType q ++ " as Clone>::clone") [r] s =
      (cloneCall img q s r).map (·,s) := by cases q <;> rfl

theorem call_new_box (img q svc s) :
    (world img q svc).call ("Box::<[" ++ nodeType q ++ "; 1]>::new_uninit") [] s =
      newBox q svc.box s := by cases q <;> rfl

theorem call_finish_box (img q svc s r) :
    (world img q svc).call ("std::boxed::box_assume_init_into_vec_unsafe::<" ++ nodeType q ++ ", 1>") [r] s =
      finishBox q svc.box s r := by cases q <;> rfl

theorem call_new_visited (img q svc s) :
    (world img q svc).call ("HashSet::<" ++ keyType q ++ ">::new") [] s =
      some (.node "HashSet" [],s) := by cases q <;> rfl

theorem call_insert (img q svc s r k) :
    (world img q svc).call ("HashSet::<" ++ keyType q ++ ">::insert") [r,k] s =
      insertKey img q s r k := by cases q <;> rfl

theorem call_nodes_len (img q svc s r xs) (read : deref s r = some (.node "slice" xs)) :
    (world img q svc).call ("Vec::<" ++ nodeType q ++ ">::len") [r] s =
      some (.nat xs.length,s) := by
  cases q <;> (change (deref s r).bind _ = _; rw [read]; rfl)

theorem call_index (img q svc s r id) :
    (world img q svc).call ("<Vec<" ++ nodeType q ++ "> as std::ops::Index<usize>>::index") [r,.nat id] s =
      (indexRef s r id).map (·,s) := by
  cases q <;> (change (indexRef s r id).bind _ = _; cases indexRef s r id <;> rfl)

theorem call_push (img q svc s r v) :
    (world img q svc).call ("Vec::<" ++ nodeType q ++ ">::push") [r,v] s =
      (pushSlice s r v).map (unit,·) := by cases q <;> rfl

theorem call_nodes_deref (img q svc s r) :
    (world img q svc).call ("<Vec<" ++ nodeType q ++ "> as Deref>::deref") [r] s =
      some (r,s) := by cases q <;> rfl

@[simp] theorem call_subset_deref (img q svc s root path) :
    (world img q svc).call "<Vec<usize> as Deref>::deref" [.ref root path] s =
      some (.ref root path,s) := rfl

@[simp] theorem call_queue_from (img q svc s id) :
    (world img q svc).call "<VecDeque<usize> as From<[usize; 1]>>::from" [.node "[]" [.nat id]] s =
      some (queue [id],s) := rfl

@[simp] theorem call_queue_pop (img q svc s r) :
    (world img q svc).call "VecDeque::<usize>::pop_front" [r] s = popQueue s r := rfl

@[simp] theorem call_queue_push (img q svc s r id) :
    (world img q svc).call "VecDeque::<usize>::push_back" [r,.nat id] s =
      (pushQueue s r id).map (unit,·) := rfl

@[simp] theorem call_drop (img q svc s r v) :
    (world img q svc).call "@drop" [r,v] s = dropCall s r v := rfl

theorem call_reconstruct (img q svc s r id) :
    (world img q svc).call ("analysis::reconstruct::<" ++ keyType q ++ ">") [r,.nat id] s =
      (reconstructRaw img s r id svc.reconstructFuel).map (·,s) := by
  cases q
  all_goals
    change (reconstructRaw img s r id svc.reconstructFuel).bind _ = _
    cases reconstructRaw img s r id svc.reconstructFuel <;> rfl

/-! The pilot used the derived executable BEq instance, whose opaque
recursion cannot be replayed by the kernel. Replace just this redundant
plan comparison with the separately proved value equality function.
The original pilot remains intact; all other world calls are unchanged. -/
def checkedPlan (img : Array String) (s : Store) (r k : Val) : Option Val := do
  let g ← graph s r
  let is ← ids s k
  let plan ← RelationOutgoing.outer.invoke img RelationOutgoing.world (RelationOutgoing.base g is)
  guard (ValueEquality.same plan RelationOutgoing.outerPlan)
  return RelationSearch.lazyPlan r k

def proofWorld (img : Array String) (q : Query) (svc : Services) : World :=
  let base := world img q svc
  {base with call := fun name args s =>
    if name = "Nfa::outgoing_sets" then
      match args with
      | [r,k] => (checkedPlan img s r k).map (·,s)
      | _ => none
    else base.call name args s}

theorem proofWorld_other (img q svc name args s) (h : name ≠ "Nfa::outgoing_sets") :
    (proofWorld img q svc).call name args s = (world img q svc).call name args s := by
  simp [proofWorld,h]

@[simp] theorem proofWorld_outgoing (img q svc s r k) :
    (proofWorld img q svc).call "Nfa::outgoing_sets" [r,k] s =
      (checkedPlan img s r k).map (·,s) := rfl

theorem plan_exact {img s r k g ks} (gate : RelationOutgoing.outer.check img = true)
    (gr : graph s r = some g) (kr : ids s k = some ks) :
    checkedPlan img s r k = some (RelationSearch.lazyPlan r k) := by
  simp [checkedPlan,gr,kr,RelationOutgoing.outer_exact gate,guard]

theorem collectOne_exact {img s r k g ks rows}
    (innerGate : RelationOutgoing.inner.check img = true)
    (leaf : Leaves.Id.outgoingLabel.capture.check img = true)
    (gr : graph s r = some g) (kr : ids s k = some ks)
    (found : RustNfaOutgoing.selectedRows g.states ks = some rows) :
    collectOne img s (RelationSearch.lazyPlan r k) =
      some ((RustNfaOutgoing.labels rows).map RelationOutgoing.encodeLabel) := by
  simp [collectOne,lazyPlan,RelationOutgoing.closureName,gr,kr,RelationOutgoing.pullAll_exact innerGate leaf g ks rows found]

end RegexRel.OneReader.RelationSearch
