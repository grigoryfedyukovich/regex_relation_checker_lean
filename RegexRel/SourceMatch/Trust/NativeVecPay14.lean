module

public import RegexRel.SourceMatch.Trust.NativeVecPayFrame14
public import RegexRel.SourceMatch.Trust.NativeVecPayStore14
public import RegexRel.SourceMatch.Trust.NativeConcatFramePinned14

/-! Pay the captured concatenation vector push at bb13, after projecting
the repetition result into local 16. On refusal the pending frame and
the entire old reservation remain live. On success the frame returns to
bb3 with the arena and decoded expression-owner sequence. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeVecPay14

open NativeVecPayFrame14 (Push operands stage staged commit)
open NativeVecPayStore14 (State Valid request Space inPlace relocated place)
open NativeVecPayBytes14 (Fits)
open NativeConcatFrame14 (Physical Room Ready Parts Next Returned childBase after)
open NativeConcatFramePinned14 (Image)
open NativeRepeatReturn14 (Expr)
open NativePlacementPayMeter14 (Exec Receipt gate lift pure reject)
open NativeParserFrame14 (VacantAbove)

structure Checkpoint (σ : Type) where
  frame : Push σ
  storage : State

def Checkpoint.block (_ : Checkpoint σ) : Nat := 13

def attach (out : Returned σ) (s : State) : Returned (σ × State) :=
  ⟨out.stack,out.cell,(out.payload,s),out.parts,out.block⟩

def finish (cap base : Nat) (p : Push σ) (old : Parts) (s : State) :
    Option (Returned (σ × State)) :=
  (commit cap base p old).map (fun out => attach out s)

def push (cap base : Nat) (p : Push σ) (s : State) :
    Exec (Checkpoint σ) (Returned (σ × State)) :=
  let cut := Checkpoint.mk p s
  match operands cap base p, s.items with
  | some (owner,x), some items =>
    if owner = s.buffer.owner ∧ Fits x then
      if s.buffer.length < s.buffer.capacity then
        lift cut (fun _ => finish cap base p ⟨owner,items⟩ (inPlace s x))
      else if s.buffer.length = s.buffer.capacity then
        NativePlacementPayMeter14.bind
          (gate cut (request base s) (fun _ => place s items x)) fun next =>
            lift ⟨p,next⟩ (fun _ => finish cap base p ⟨owner,items⟩ next)
      else reject cut
    else reject cut
  | _, _ => reject cut

def resume (_im : Image raw manifest) (cap base : Nat) (caller : Physical)
    (s : State) (ret : Next σ) (funds : Nat) :
    Option (Receipt (Checkpoint σ) (Returned (σ × State))) := do
  let p ← stage cap base caller ret
  return push cap base p s funds

theorem push_conserves (cap base : Nat) (p : Push σ) (s : State) (funds : Nat) :
    (push cap base p s funds).conserves funds := by
  cases args : operands cap base p with
  | none => simpa [push,args] using
      NativePlacementPayMeter14.reject_conserves (α := Returned (σ × State)) (Checkpoint.mk p s) funds
  | some argsPair =>
    obtain ⟨owner,x⟩ := argsPair
    cases loaded : s.items with
    | none => simpa [push,args,loaded] using
        NativePlacementPayMeter14.reject_conserves (α := Returned (σ × State)) (Checkpoint.mk p s) funds
    | some items =>
      simp only [push,args,loaded]
      split
      · split
        · exact NativePlacementPayMeter14.lift_conserves ..
        · split
          · apply NativePlacementPayMeter14.bind_conserves (NativePlacementPayMeter14.gate_conserves ..)
            intro next balance
            exact NativePlacementPayMeter14.lift_conserves ..
          · exact NativePlacementPayMeter14.reject_conserves ..
      · exact NativePlacementPayMeter14.reject_conserves ..

theorem resume_conserves (im : Image raw manifest) {cap base funds : Nat}
    {caller : Physical} {s : State} {ret : Next σ}
    {r : Receipt (Checkpoint σ) (Returned (σ × State))}
    (run : resume im cap base caller s ret funds = some r) : r.conserves funds := by
  unfold resume at run
  obtain ⟨p,_,same⟩ := Option.bind_eq_some_iff.mp run
  cases same
  exact push_conserves cap base p s funds

theorem push_row (im : Image raw manifest) :
    (NativeParserSite14.lines im.parser.atom)[54536]? =
      some "        _10 = Vec::<Expr>::push(move _11, copy _16) -> [return: bb3, unwind unreachable];" :=
  NativeConcatFramePinned14.captures im
    (show (54537,
      "        _10 = Vec::<Expr>::push(move _11, copy _16) -> [return: bb3, unwind unreachable];")
      ∈ NativeConcatFramePinned14.rows by decide)

variable {cap base : Nat} {caller : Physical} {ret : Next σ} {s : State} {items : List Expr}
  {x : Expr} {funds : Nat}

abbrev parts (s : State) (xs : List Expr) : Parts := ⟨s.buffer.owner,xs⟩

theorem spare_exact (im : Image raw manifest)
    (room : Room base cap) (ready : Ready base caller (parts s items))
    (returned : ret.block = 59)
    (value : ret.stack (childBase base) = .initialized (.result (.ok x)))
    (valid : Valid s items) (fits : Fits x) (spare : s.buffer.length < s.buffer.capacity) :
    resume im cap base caller s ret funds =
      some ⟨[],funds,.ok (attach (after base caller (parts s items) ret (.ok x)) (inPlace s x))⟩ := by
  have stageResult := NativeVecPayFrame14.stage_exact room ready returned value
  have arguments := NativeVecPayFrame14.staged_operands (ret := ret) (x := x) room ready
  have committed := NativeVecPayFrame14.commit_exact (ret := ret) (x := x) room ready
  simp [resume,stageResult,push,arguments,valid.decoded,fits,spare,lift,finish,committed]

theorem denied_exact (im : Image raw manifest)
    (room : Room base cap) (ready : Ready base caller (parts s items))
    (returned : ret.block = 59)
    (value : ret.stack (childBase base) = .initialized (.result (.ok x)))
    (valid : Valid s items) (fits : Fits x) (full : s.buffer.length = s.buffer.capacity)
    (short : funds < (request base s).bytes) :
    resume im cap base caller s ret funds =
      some ⟨[],funds,.error (.denied ⟨staged base caller ret x,s⟩ (request base s))⟩ := by
  have stageResult := NativeVecPayFrame14.stage_exact room ready returned value
  have arguments := NativeVecPayFrame14.staged_operands (ret := ret) (x := x) room ready
  simp [resume,stageResult,push,arguments,valid.decoded,fits,full,
    NativePlacementPayMeter14.bind,gate,Nat.not_le.mpr short]

theorem unavailable_exact (im : Image raw manifest)
    (room : Room base cap) (ready : Ready base caller (parts s items))
    (returned : ret.block = 59)
    (value : ret.stack (childBase base) = .initialized (.result (.ok x)))
    (valid : Valid s items) (fits : Fits x) (full : s.buffer.length = s.buffer.capacity)
    (paid : (request base s).bytes ≤ funds) (unavailable : ¬ Space s) :
    resume im cap base caller s ret funds =
      some ⟨[],funds,.error (.unavailable ⟨staged base caller ret x,s⟩ (request base s))⟩ := by
  have stageResult := NativeVecPayFrame14.stage_exact room ready returned value
  have arguments := NativeVecPayFrame14.staged_operands (ret := ret) (x := x) room ready
  simp [resume,stageResult,push,arguments,valid.decoded,fits,full,
    NativePlacementPayMeter14.bind,gate,paid,place,unavailable]

theorem grown_exact (im : Image raw manifest)
    (room : Room base cap) (ready : Ready base caller (parts s items))
    (returned : ret.block = 59)
    (value : ret.stack (childBase base) = .initialized (.result (.ok x)))
    (valid : Valid s items) (fits : Fits x) (full : s.buffer.length = s.buffer.capacity)
    (paid : (request base s).bytes ≤ funds) (space : Space s) :
    resume im cap base caller s ret funds =
      some ⟨[request base s],funds-(request base s).bytes,
        .ok (attach (after base caller (parts s items) ret (.ok x)) (relocated s items x))⟩ := by
  have stageResult := NativeVecPayFrame14.stage_exact room ready returned value
  have arguments := NativeVecPayFrame14.staged_operands (ret := ret) (x := x) room ready
  have committed := NativeVecPayFrame14.commit_exact (ret := ret) (x := x) room ready
  simp [resume,stageResult,push,arguments,valid.decoded,fits,full,
    NativePlacementPayMeter14.bind,gate,paid,place,space,lift,finish,committed,Receipt.prepend]

structure Continued (base cap : Nat) (ret : Next σ) (owner : Nat) (items : List Expr)
    (out : Returned (σ × State)) : Prop where
  atLoop : out.block = 3
  callerSlots : out.stack (base+13) = .moved ∧ out.stack (base+16) = .moved
  unused : VacantAbove (childBase base) cap out.stack
  cell : out.cell = ret.state.1
  carried : out.payload.1 = ret.state.2
  itemsAtLoop : out.parts.items = items
  frameOwner : out.parts.owner = owner
  heapOwner : out.payload.2.buffer.owner = owner
  sharedHeap : Valid out.payload.2 items

theorem continued {next : State} (fresh : VacantAbove (childBase base) cap caller)
    (owner : next.buffer.owner = s.buffer.owner) (valid : Valid next (items ++ [x])) :
    Continued base cap ret s.buffer.owner (items ++ [x])
      (attach (after base caller (parts s items) ret (.ok x)) next) := by
  have consumed := NativeConcatFrame14.after_consumed base caller (parts s items) ret (.ok x)
  exact ⟨consumed.2.1,⟨consumed.1,consumed.2.2.1⟩,
    NativeConcatFrame14.after_tail (parts := parts s items) (ret := ret) (v := .ok x) fresh,
    rfl,rfl,rfl,rfl,owner,valid⟩

theorem stopped_state (room : Room base cap) (ready : Ready base caller (parts s items))
    (valid : Valid s items) :
    let cut : Checkpoint σ := ⟨staged base caller ret x,s⟩
    cut.block = 13 ∧ cut.frame.cell = ret.state.1 ∧ cut.frame.payload = ret.state.2 ∧
      operands cap base cut.frame = some (s.buffer.owner,x) ∧
      cut.frame.stack (base+4) = .initialized (.word s.buffer.owner) ∧
      cut.frame.stack (base+10) = .vacant ∧ Valid cut.storage items := by
  dsimp only
  refine ⟨rfl,rfl,rfl,NativeVecPayFrame14.staged_operands room ready,
    (NativeVecPayFrame14.staged_saved (j := 4) (by decide) (by decide)).trans ready.vector,?_,valid⟩
  exact (NativeVecPayFrame14.staged_saved (j := 10) (by decide) (by decide)).trans
    (ready.free 10 (by decide : 10 ∈ NativeConcatFrame14.scratch))

theorem stopped_scope (room : Room base cap) (ready : Ready base caller (parts s items))
    (fresh : VacantAbove (childBase base) cap caller)
    {receiver : MirBorrow14.Ref} (saved : caller (base+1) = .initialized (.self receiver)) :
    let cut : Checkpoint σ := ⟨staged base caller ret x,s⟩
    cut.frame.stack (base+1) = .initialized (.self receiver) ∧
      VacantAbove (childBase base) cap cut.frame.stack ∧
      operands cap base cut.frame = some (s.buffer.owner,x) := by
  exact ⟨(NativeVecPayFrame14.staged_saved (j := 1) (by decide) (by decide)).trans saved,
    NativeVecPayFrame14.staged_tail fresh,NativeVecPayFrame14.staged_operands room ready⟩

end RegexRel.SourceMatch.Trust.NativeVecPay14
