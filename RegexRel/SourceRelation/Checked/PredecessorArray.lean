module

public import RegexRel.SourceRelation.Checked.PublicationFamily

/-! Decode the selected predecessor arm into a checked array walk. The
pending queue determines the start slot. Each reached parent supplies
one scalar to a growable buffer. The root arm alone can reverse it.
Slot provenance is recorded separately from the emitted bytes. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.PredecessorArray

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RustSearchMachine (Query)
open RustSearchStorage (Node Store nodeAt)
open RustSearchWitness (encode ParentWF)
open ReconstructionRoute (Program FoundArm foundHead)
open RustSearchDriver (Report)
open RustNfaBackend (BackendReport)
open RegexAbsenceCertificate (Prepared)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

structure Path where
  slots : List Nat
  letters : Array Scalar

variable {q : Query}

def walk (p : Reconstruct.Program) (nodes : Array (Node q)) :
    Nat → Nat → Array Scalar → Option Path
  | 0,_,_ => none
  | fuel+1,i,buffer => do
    let node ← nodes[i]?
    match node.incoming with
    | none =>
      guard (p.root = 5)
      return ⟨[i],if p.reverse then buffer.reverse else buffer⟩
    | some (parent,c) =>
      guard (p.someParent = 3)
      let tail ← walk p nodes fuel parent (buffer.push c)
      return {tail with slots := i :: tail.slots}

def trace (p : Reconstruct.Program) (store : Store q) :=
  walk p store.nodes.toArray store.nodes.length (foundHead store) #[]

theorem exact_word (p : Reconstruct.Program) (store : Store q) (fuel i : Nat) (buf : Array Scalar) :
    (walk p store.nodes.toArray fuel i buf).map (·.letters.toList) =
      ReconstructionRoute.gather p store fuel i buf.toList.reverse := by
  induction fuel generalizing i buf with
  | zero => rfl
  | succ fuel ih =>
    rw [walk,ReconstructionRoute.gather]
    simp only [nodeAt,List.getElem?_toArray]
    cases h : store.nodes[i]? with
    | none => rfl
    | some node =>
      cases m : node.incoming with
      | none =>
        by_cases root : p.root = 5 <;> simp [m,guard,root]
        split <;> simp
      | some edge =>
        obtain ⟨j,c⟩ := edge
        by_cases parent : p.someParent = 3
        · have next := ih j (buf.push c)
          simp only [Array.toList_push,List.reverse_append,List.reverse_singleton,
            List.singleton_append] at next
          simp [m,guard,parent,← next]
          cases walk p store.nodes.toArray fuel j (buf.push c) <;> rfl
        · simp [m,guard,parent]

theorem bounds (p : Reconstruct.Program) (nodes : Array (Node q)) (fuel i : Nat)
    (buf : Array Scalar) {z : Path} (ok : walk p nodes fuel i buf = some z) :
    z.slots.head? = some i ∧ (∀ j ∈ z.slots, j < nodes.size) ∧
    z.slots.length ≤ fuel ∧ z.letters.size + 1 = buf.size + z.slots.length := by
  induction fuel generalizing i buf z with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at ok
    obtain ⟨node,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    have valid : i < nodes.size := by
      by_contra bad
      rw [Array.getElem?_eq_none (Nat.le_of_not_gt bad)] at read
      contradiction
    cases m : node.incoming with
    | none =>
      rw [m] at ok
      obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp ok
      obtain rfl := Option.some.inj e
      cases p.reverse <;> simp [valid]
    | some edge =>
      obtain ⟨j,c⟩ := edge
      rw [m] at ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tail,ran,e⟩ := Option.bind_eq_some_iff.mp rest
      obtain rfl := Option.some.inj e
      obtain ⟨_,all,within,sz⟩ := ih j _ ran
      simp only [Array.size_push] at sz
      simp only [List.head?_cons,List.length_cons,List.forall_mem_cons]
      exact ⟨trivial,⟨valid,all⟩,by omega,by omega⟩

theorem ordered (p : Reconstruct.Program) (store : Store q) (parents : ParentWF store)
    (fuel i : Nat) (buf : Array Scalar) {z : Path}
    (ok : walk p store.nodes.toArray fuel i buf = some z) :
    z.slots.Pairwise (· > ·) ∧ (∀ j ∈ z.slots, j ≤ i) ∧ z.slots.getLast? = some 0 := by
  induction fuel generalizing i buf z with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at ok
    obtain ⟨node,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    have access : nodeAt store i = some node := by simpa [nodeAt] using read
    cases i with
    | zero =>
      rw [parents.root node access] at ok
      obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp ok
      obtain rfl := Option.some.inj e
      simp
    | succ i =>
      obtain ⟨j,c,m,lt⟩ := parents.child _ node (Nat.zero_lt_succ _) access
      rw [m] at ok
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tail,ran,e⟩ := Option.bind_eq_some_iff.mp rest
      obtain rfl := Option.some.inj e
      obtain ⟨ord,all,last⟩ := ih j _ ran
      have less : ∀ r ∈ tail.slots, r < i + 1 :=
        fun r member => lt_of_le_of_lt (all r member) lt
      refine ⟨List.pairwise_cons.mpr ⟨less,ord⟩,List.forall_mem_cons.mpr
        ⟨le_rfl,fun r h => (less r h).le⟩,?_⟩
      change ((i+1) :: tail.slots).getLast? = _
      cases h : tail.slots <;> simp [h] at last ⊢
      exact last

theorem trace_size (p : Reconstruct.Program) (store : Store q) {z : Path}
    (ok : trace p store = some z) :
    z.slots.head? = some (foundHead store) ∧
    (∀ j ∈ z.slots, j < store.nodes.length) ∧
    z.letters.size + 1 = z.slots.length ∧ z.letters.size < store.nodes.length := by
  obtain ⟨head,range,steps,len⟩ := bounds _ _ _ _ _ ok
  simp only [List.size_toArray,List.length_nil,Nat.zero_add] at range len
  exact ⟨head,range,len,by omega⟩

def publish (a : FoundArm) (p : Reconstruct.Program) (owner reg room : Nat) (store : Store q) :
    Option (Option ByteArray) := do
  guard (a.borrowFrom == owner && a.derefFrom == a.borrow &&
    a.sliceArg == a.slice && a.headArg == reg)
  let path ← trace p store
  let bytes ← WitnessBytes.collect room path.letters.toList
  match a.wrap with
  | .someAt target source =>
    guard (source == a.text && target == a.witnessArg)
    return some bytes
  | .noneAt target =>
    guard (target == a.witnessArg)
    return none

theorem arm_exact (a : FoundArm) (p : Reconstruct.Program) (owner reg room : Nat) (store : Store q) :
    publish a p owner reg room store =
      WitnessBytes.emitFound a p owner reg room store (foundHead store) := by
  have same : (trace p store).map (·.letters.toList) =
      ReconstructionRoute.gather p store store.nodes.length (foundHead store) [] :=
    exact_word p store _ _ #[]
  unfold publish WitnessBytes.emitFound
  rw [← same]
  cases trace p store <;> rfl

def extract (p : Program) (store : Store q) (room : Nat) :=
  match q with
  | .single _ => publish p.one p.reconstruct 8 23 room store
  | .product .. => publish p.pair p.reconstruct 11 26 room store

theorem extract_exact (p : Program) (store : Store q) (room : Nat) :
    extract p store room = WitnessBytes.extract p store room := by
  cases q <;> exact arm_exact ..

def draft (p : Program) (room : Nat) (worker : Report q) : Option BackendReport :=
  match worker.reason with
  | .found _ => do
    let bytes ← extract p worker.after.store room
    let word ← WitnessBytes.witnessText bytes
    return ⟨.decided,some (RustNfaBackend.foundVerdict q),word,none,
      worker.after.store.nodes.length,worker.after.generated⟩
  | _ => WitnessReplay.draft room worker

theorem draft_exact (p : Program) (room : Nat) (worker : Report q) :
    draft p room worker = WitnessBytes.draft p room worker := by
  unfold draft WitnessBytes.draft
  cases worker.reason <;> simp only [extract_exact]

def validate {mir : String} (image : OriginalValidation.Image mir) (p : Program)
    (built : Prepared) (cap : Nat) (worker : Report built.query) : Option (Except String BackendReport) := do
  let report ← draft p (WitnessReplay.allowance cap) worker
  let receipt ← ScalarRoute.validateTrace image built report
  return receipt.result

theorem validate_exact {mir : String} (image : OriginalValidation.Image mir) (p : Program)
    (built : Prepared) (cap : Nat) (worker : Report built.query) :
    validate image p built cap worker = WitnessBytes.validate image p built cap worker := by
  simp only [validate,WitnessBytes.validate,WitnessBytes.validateTrace,draft_exact]
  cases WitnessBytes.draft p (WitnessReplay.allowance cap) worker with
  | none => rfl
  | some report => simp [Option.map_eq_bind]

end RegexRel.SourceRelation.Checked.PredecessorArray
