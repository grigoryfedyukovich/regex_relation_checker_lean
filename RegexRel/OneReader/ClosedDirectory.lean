import RegexRel.OneReader.ClosedReplay
import RegexRel.OneReader.ClosedRegistry

/-! Construct caller addresses without encoding a Store as a natural number.
The source of the addresses is the finite call tree of the recursive interpreter.
A child context may retain arbitrary ancestor data. A lookup compares only the
selected frame and its context, never a proposed output. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory ClosedCallbacks
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

structure Machine (C : Type) where
  base : C → World
  policy : C → Policy
  pick : C → String → List Val → Store → Option (Frame × C)
  library : C → Library

structure Job (C : Type) where
  ctx : C
  code : List Code
  fuel : Nat
  pc : Nat
  initial : Store

variable {C : Type}

def job (f : Frame) (c : C) : Job C := ⟨c,f.code,f.fuel,f.pc,f.initial⟩

def FrameAt (f : Frame) (id : Nat) : Frame := {f with callee := id}

namespace Machine
variable (p : Machine C)

def select (c : C) (n : String) (vs : List Val) (s : Store) :=
  if (p.policy c).child n then p.pick c n vs s else none

def invoke (sub : C → World) (c : C) : Invoke := fun n vs s =>
  (p.select c n vs s).bind fun (f,child) => f.invoke (fun _ => sub child)

def wrap (c : C) (n : String) (vs : List Val) (s : Store) : Protocol :=
  (p.library c n vs s).scope 0 (p.policy c).child

/-- Recursive interpreter, prior to assigning numeric addresses. -/
def eval : Nat → C → World
  | 0,c => { p.base c with
      call := fun n vs s => if (p.policy c).outside n then (p.base c).call n vs s else none }
  | depth+1,c => { p.base c with
      call := fun n vs s =>
        if (p.policy c).wrapper n then
          (p.wrap c n vs s).answer (fun _ => p.invoke (eval depth) c)
        else if (p.policy c).outside n then (p.base c).call n vs s
        else p.invoke (eval depth) c n vs s }

def records (d : Nat) (j : Job C) : List CallRecord :=
  ((runCalls (p.eval d j.ctx) j.code j.fuel j.pc j.initial).map Prod.snd).getD []

def requests (depth : Nat) (c : C) (r : CallRecord) : List (CallbackRequest Store) :=
  if (p.policy c).wrapper r.name then
    (((p.wrap c r.name r.args r.caller).run (fun _ => p.invoke (p.eval depth) c)).map
      (fun z => z.2.2)).getD []
  else [⟨0,r.name,r.args,r.caller,r.result,r.returned⟩]

def children (depth : Nat) (j : Job C) : List (Job C) :=
  ((p.records (depth+1) j).flatMap (p.requests depth j.ctx)).filterMap fun q =>
    (p.select j.ctx q.name q.args q.before).map fun (f,c) => job f c

theorem child_mem {d j r q f c}
    (reached : r ∈ p.records (d+1) j)
    (inside : q ∈ p.requests d j.ctx r)
    (picked : p.select j.ctx q.name q.args q.before = some (f,c)) :
    job f c ∈ p.children d j :=
  List.mem_filterMap.mpr ⟨q,List.mem_flatMap.mpr ⟨r,reached,inside⟩,by simp [picked]⟩

abbrev Nodes (C : Type) := List (Nat × Job C)

/-- Preorder enumeration of every reached invocation, including the
ordered callbacks of each wrapper. Root always occupies address zero. -/
def directory : Nat → Job C → Nodes C
  | 0,j => [(0,j)]
  | d+1,j => (d+1,j) :: (p.children d j).flatMap (directory d)

theorem directory_root (d : Nat) (j : Job C) :
    (p.directory d j)[0]? = some (d,j) := by cases d <;> rfl

theorem directory_closed {depth root d j child}
    (present : (d+1,j) ∈ p.directory depth root) (member : child ∈ p.children d j) :
    (d,child) ∈ p.directory depth root := by
  induction depth generalizing root with
  | zero => simp [directory] at present
  | succ depth ih =>
    rw [directory] at present ⊢
    rcases List.mem_cons.mp present with eq|later
    · obtain ⟨same,rfl⟩ := Prod.mk.inj eq
      have : d = depth := Nat.succ.inj same
      subst depth
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨child,member,List.mem_of_getElem? (p.directory_root _ _)⟩)
    · obtain ⟨next,found,below⟩ := List.mem_flatMap.mp later
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨next,found,ih below⟩)

noncomputable def address (ns : Nodes C) (d : Nat) (j : Job C) : Option Nat := by
  classical
  exact if h : ∃ i, ns[i]? = some (d,j) then some h.choose else none

theorem address_some {ns : Nodes C} {d j} (mem : (d,j) ∈ ns) :
    ∃ i, address ns d j = some i ∧ ns[i]? = some (d,j) := by
  classical
  have ex := List.mem_iff_getElem?.mp mem
  exact ⟨ex.choose,by simp [address,ex],ex.choose_spec⟩

theorem address_valid {ns : Nodes C} {d j i} (h : address ns d j = some i) :
    ns[i]? = some (d,j) := by
  unfold address at h
  split at h
  · rename_i ex
    cases Option.some.inj h
    exact ex.choose_spec
  · contradiction

def node (ns : Nodes C) (root : Job C) (i : Nat) := ns[i]?.getD (0,root)

noncomputable def bindChild (ns : Nodes C) (d : Nat) (packet : Frame × C) : Option Frame :=
  (address ns d (job packet.1 packet.2)).map (FrameAt packet.1)

noncomputable def layout (ns : Nodes C) (root : Job C) : Layout where
  rank i := (node ns root i).1
  policy i := p.policy (node ns root i).2.ctx
  base i := p.base (node ns root i).2.ctx
  library i := p.library (node ns root i).2.ctx
  pick i n vs s :=
    let here := node ns root i
    (p.pick here.2.ctx n vs s).bind (bindChild ns (here.1-1))

noncomputable def compile (depth : Nat) (root : Job C) :=
  p.layout (p.directory depth root) root

theorem complete (depth : Nat) (root : Job C) :
    let a := p.compile depth root
    CompleteWithCallbacks (a.registry plain) (a.wrappers plain) a.rank :=
  (p.compile depth root).complete

theorem select_present {ns : Nodes C} {root : Job C} {i d j n vs s f c}
    (atNode : ns[i]? = some (d+1,j))
    (chosen : p.select j.ctx n vs s = some (f,c))
    (mem : (d,job f c) ∈ ns) :
    ∃ k, (p.layout ns root).selected i n vs s = some (FrameAt f k) ∧
      ns[k]? = some (d,job f c) := by
  obtain ⟨k,addr,child⟩ := address_some mem
  refine ⟨k,?_,child⟩
  unfold select at chosen
  split at chosen
  · rename_i enabled
    simp [layout,Layout.selected,node,atNode,enabled,chosen,bindChild,addr,FrameAt,child]
  · contradiction

end Machine
end RegexRel.OneReader.ClosedRegistry
