module

public import RegexRel.RustSearchStorage
public import RegexRel.RustDebugChar

@[expose] public section

namespace RegexRel.RustSearchWitness

open RustSearchMachine
open RustSearchStorage

def walk {query : Query} (store : Store query) : Nat → Nat → List Scalar → Option (List Scalar)
  | 0, _, _ => none
  | fuel + 1, id, suffix => do
    let node ← nodeAt store id
    match node.incoming with
    | none => if id = 0 then some suffix else none
    | some (parent, letter) =>
      if parent < id then walk store fuel parent (letter :: suffix) else none

def reconstruct {query : Query} (store : Store query) (id : Nat) : Option (List Scalar) :=
  walk store store.nodes.length id []

def encode (word : List Scalar) : String :=
  String.ofList (word.map RustDebugChar.toChar)

def decode (text : String) : List Scalar :=
  text.toList.map RustDebugChar.ofChar

def witnessText {query : Query} (store : Store query) (id : Nat) : Option String :=
  (reconstruct store id).map encode

theorem encode_decode_witness (word : List Scalar) :
    decode (encode word) = word ∧ (encode word).length = word.length := by
  constructor
  · simp [decode, encode, List.map_map, Function.comp_def]
  · simp [encode]

structure ParentWF {query : Query} (store : Store query) : Prop where
  root : ∀ node, nodeAt store 0 = some node → node.incoming = none
  child : ∀ id node, 0 < id → nodeAt store id = some node →
    ∃ parent letter, node.incoming = some (parent, letter) ∧ parent < id

inductive Chain {query : Query} (store : Store query) : Nat → List Scalar → Prop where
  | root {node} (read : nodeAt store 0 = some node) (ended : node.incoming = none) :
      Chain store 0 []
  | child {id parent letter node prior} (read : nodeAt store id = some node)
      (edge : node.incoming = some (parent, letter)) (earlier : parent < id)
      (history : Chain store parent prior) : Chain store id (prior ++ [letter])

private theorem walk_admitted {query : Query} (store : Store query) (parents : ParentWF store) (id : Nat) :
    ∀ fuel suffix, id < store.nodes.length → id < fuel →
      ∃ word, walk store fuel id suffix = some (word ++ suffix) ∧
        Chain store id word ∧ word.length ≤ id := by
  induction id using Nat.strong_induction_on with
  | ind id ih =>
    intro fuel suffix inRange enough
    have canRead : nodeAt store id = some (store.nodes[id]) := List.getElem?_eq_getElem inRange
    let node := store.nodes[id]
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases id with
      | zero =>
        have root := parents.root node canRead
        exact ⟨[], by simp [walk, canRead, node, root], .root canRead root, by simp⟩
      | succ id =>
        obtain ⟨parent, letter, incoming, smaller⟩ := parents.child (id + 1) node (by omega) canRead
        obtain ⟨word, ran, path, size⟩ := ih parent smaller fuel (letter :: suffix) (by omega) (by omega)
        refine ⟨word ++ [letter], ?_, .child canRead incoming smaller path, ?_⟩
        · have read : nodeAt store (id + 1) = some node := canRead
          simp [walk, read, incoming, smaller, ran, List.append_assoc]
        · simp
          omega

theorem reconstruct_admitted {query : Query} (store : Store query) (parents : ParentWF store)
    (id : Nat) (inRange : id < store.nodes.length) :
    ∃ word, reconstruct store id = some word ∧ Chain store id word ∧ word.length ≤ id := by
  obtain ⟨word, ran, path, bound⟩ := walk_admitted store parents id store.nodes.length [] inRange inRange
  exact ⟨word, by simpa [reconstruct] using ran, path, bound⟩

theorem reconstruct_length {query : Query} (store : Store query) (parents : ParentWF store)
    (id : Nat) (inRange : id < store.nodes.length) (word : List Scalar)
    (actual : reconstruct store id = some word) :
    word.length ≤ id ∧ (encode word).length = word.length := by
  obtain ⟨seen, receipt, _, bound⟩ := reconstruct_admitted store parents id inRange
  have same := Option.some.inj (actual.symm.trans receipt)
  subst seen
  exact ⟨bound, (encode_decode_witness word).2⟩

structure EdgesExact (query : Query) (profile : Profile query) (store : Store query) : Prop where
  initialized : ∀ node, nodeAt store 0 = some node → start query profile = some node.key
  connected : ∀ id node parent letter,
    nodeAt store id = some node → node.incoming = some (parent, letter) →
    ∃ previous, nodeAt store parent = some previous ∧
      step query profile previous.key letter = some node.key

def advance {query : Query} (profile : Profile query) (key : Key query) : List Scalar → Option (Key query)
  | [] => some key
  | letter :: rest => (step query profile key letter).bind (fun next => advance profile next rest)

def execute (query : Query) (profile : Profile query) (word : List Scalar) : Option (Key query) :=
  (start query profile).bind (fun key => advance profile key word)

private theorem advance_append {query : Query} (profile : Profile query) (key : Key query)
    (first later : List Scalar) :
    advance profile key (first ++ later) =
      (advance profile key first).bind (fun middle => advance profile middle later) := by
  induction first generalizing key with
  | nil => rfl
  | cons head tail ih => simp [advance, ih, Option.bind_assoc]

private theorem executes_chain {query : Query} (profile : Profile query) (store : Store query)
    (edges : EdgesExact query profile store) {id : Nat} {word : List Scalar} (path : Chain store id word) :
    ∀ node, nodeAt store id = some node → execute query profile word = some node.key := by
  induction path with
  | root read absent =>
    intro node same
    simp [execute, edges.initialized node same, advance]
  | @child id parent letter child prior read incoming decreases history ih =>
    intro node current
    obtain rfl := Option.some.inj (read.symm.trans current)
    obtain ⟨previous, found, follows⟩ := edges.connected id child parent letter current incoming
    have old := ih previous found
    have glued : execute query profile (prior ++ [letter]) =
        (execute query profile prior).bind (fun middle => step query profile middle letter) := by
      simp [execute, advance_append, Option.bind_assoc, advance]
    rw [glued, old, Option.bind_some]
    exact follows

theorem reconstruct_path {query : Query} (profile : Profile query) (store : Store query)
    (parents : ParentWF store) (edges : EdgesExact query profile store)
    (id : Nat) (node : Node query) (read : nodeAt store id = some node) :
    ∃ word, reconstruct store id = some word ∧ execute query profile word = some node.key := by
  have bound := (List.getElem?_eq_some_iff.mp (show store.nodes[id]? = some node from read)).1
  obtain ⟨word, produced, history, length⟩ := reconstruct_admitted store parents id bound
  exact ⟨word, produced, executes_chain profile store edges history node read⟩

namespace Controls

open RustSearchStorage.Controls (query)

def ascii : Scalar := ⟨0x61, by decide⟩
def supplementary : Scalar := ⟨0x1F642, by decide⟩
def branching : Store query :=
  ⟨[⟨[0], none⟩, ⟨[1], some (0, ascii)⟩, ⟨[2], some (0, supplementary)⟩,
    ⟨[1, 2], some (1, supplementary)⟩], [], []⟩

theorem empty_root : reconstruct branching 0 = some [] := rfl
theorem branching_prefers_actual_parent : reconstruct branching 3 = some [ascii, supplementary] := rfl
theorem supplementary_length : (encode [supplementary]).length = 1 := by
  exact (encode_decode_witness [supplementary]).2
theorem rejects_dangling : reconstruct {branching with nodes := [⟨[0], none⟩, ⟨[1], some (5, ascii)⟩]} 1 = none := rfl
theorem rejects_cycle : reconstruct {branching with nodes := [⟨[0], none⟩, ⟨[1], some (1, ascii)⟩]} 1 = none := rfl

end Controls

end RegexRel.RustSearchWitness
