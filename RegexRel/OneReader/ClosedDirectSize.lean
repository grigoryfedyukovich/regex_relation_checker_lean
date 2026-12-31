import RegexRel.OneReader.SizeRecRun
import RegexRel.OneReader.ValuePinnedFrameGate

/-! Call selection for the compiled size counter. The loop budget for
sum_states comes from the live slice; both recursive calls enter the
original child service at one smaller rank. -/
namespace RegexRel.OneReader.SizeRec
open ValueMemory (Frame directFrameAllowed typedAuditGate)
open LinkedBodies (Capture)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def directName (name : String) : Bool := name == "count_states" || name == "sum_states"

def directFrame (rank index : Nat) (name : String) (args : List Val) (s : Store) :
    Option (Capture × Frame) :=
  match rank,name,args with
  | _+1,"count_states",[.ref _ _,.nat _,.nat _] =>
    some (countCapture,⟨index,countCode,49,0,frame s args,fun out => some (out 0,s)⟩)
  | _+1,"sum_states",[.nat _,r@(.ref ..),.nat _,.nat _] => do
    let .node "slice" values ← readRef s r | none
    return (sumCapture,⟨index,sumCode,19*(values.length+1),0,frame s args,fun out => some (out 0,s)⟩)
  | _,_,_ => none

theorem invoke_as_frame (w : World) (code : List Code) (fuel index : Nat) (args : List Val) (s : Store) :
    invoke w code fuel args s =
      (Frame.mk index code fuel 0 (frame s args) (fun t => some (t 0,s))).invoke (fun _ => w) := by
  unfold invoke Frame.invoke
  cases run w code fuel 0 (frame s args) <;> rfl

private inductive DirectPacket : String → List Val → Prop
  | count (root : Nat) (path : List Nat) (cap depth : Nat) :
    DirectPacket "count_states" [.ref root path,.nat cap,.nat depth]
  | sum (owner root : Nat) (path : List Nat) (cap depth : Nat) :
    DirectPacket "sum_states" [.nat owner,.ref root path,.nat cap,.nat depth]

private theorem directPacket_of_call {rank name args s v t}
    (_direct : directName name = true) (called : (world rank).call name args s = some (v,t)) :
    DirectPacket name args := by
  cases rank <;> simp only [world,lib] at called
  · split at called <;> contradiction
  · split at called <;> try contradiction
    split at called <;> first | exact .count _ _ _ _ | exact .sum _ _ _ _ _ | contradiction

private theorem directPacket_of_selected {rank index name args s cap f}
    (selected : directFrame rank index name args s = some (cap,f)) : DirectPacket name args := by
  unfold directFrame at selected
  split at selected
  · exact .count _ _ _ _
  · exact .sum _ _ _ _ _
  · contradiction

private theorem directFrame_call (rank index : Nat) (name : String) (args : List Val) (s : Store)
    (direct : DirectPacket name args) :
    (world rank).call name args s =
      (directFrame rank index name args s).bind (fun (_,f) => f.invoke (fun _ => world (rank-1))) := by
  cases direct with
  | count root path cap depth =>
    cases rank
    · rfl
    · exact invoke_as_frame _ _ _ index _ _
  | sum owner root path cap depth =>
    cases rank with
    | zero => rfl
    | succ rank =>
      change (do let .node "slice" values ← readRef s (.ref root path) | none
                 invoke (world rank) sumCode (19*(values.length+1))
                   [.nat owner,.ref root path,.nat cap,.nat depth] s) = _
      simp only [directFrame,Bind.bind,Option.bind_assoc,Nat.add_sub_cancel]
      congr 1
      funext v
      split
      · exact invoke_as_frame _ _ _ index _ _
      · rfl

theorem directFrame_rank {rank index name args s cap f}
    (selected : directFrame rank index name args s = some (cap,f)) :
    rank - 1 < rank ∧ f.callee = index := by
  unfold directFrame at selected
  split at selected
  · cases selected
    exact ⟨by omega,rfl⟩
  · simp only [Bind.bind] at selected
    obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.mp selected
    split at selected
    · cases selected
      exact ⟨by omega,rfl⟩
    · contradiction
  · contradiction

def directChecked (img : Array String) (rank index : Nat)
    (name : String) (args : List Val) (s : Store) : Option Frame := do
  let (cap,f) ← directFrame rank index name args s
  guard (directFrameAllowed name cap && typedAuditGate cap img f.code && (f.pc == 0))
  return f

def directTypedGate (img : Array String) : Bool :=
  typedAuditGate countCapture img countCode && typedAuditGate sumCapture img sumCode

theorem directChecked_of_raw {img rank index name args s cap f}
    (gate : directTypedGate img = true) (selected : directFrame rank index name args s = some (cap,f)) :
    directChecked img rank index name args s = some f := by
  have typed := Bool.and_eq_true_iff.mp gate
  simp only [directChecked,selected,Bind.bind,Option.bind_some]
  unfold directFrame at selected
  split at selected
  · cases selected
    simp [guard,show directFrameAllowed "count_states" countCapture = true by decide,typed.1]
  · simp only [Bind.bind] at selected
    obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.mp selected
    split at selected
    · cases selected
      simp [guard,show directFrameAllowed "sum_states" sumCapture = true by decide,typed.2]
    · contradiction
  · contradiction

theorem directChecked_complete (img : Array String) (rank index : Nat)
    (name : String) (args : List Val) (s t : Store) (v : Val)
    (typed : directTypedGate img = true) (direct : directName name = true)
    (called : (world rank).call name args s = some (v,t)) :
    ∃ f, directChecked img rank index name args s = some f ∧ f.callee = index ∧ rank-1 < rank ∧
      f.invoke (fun _ => world (rank-1)) = some (v,t) := by
  have packet := directPacket_of_call direct called
  rw [directFrame_call rank index name args s packet] at called
  obtain ⟨⟨cap,f⟩,selected,ran⟩ := Option.bind_eq_some_iff.mp called
  have lower := directFrame_rank selected
  exact ⟨f,directChecked_of_raw typed selected,lower.2,lower.1,ran⟩


theorem directChecked_capture {img rank index name args s f}
    (picked : directChecked img rank index name args s = some f) :
    ∃ cap, directFrame rank index name args s = some (cap,f) ∧
      directFrameAllowed name cap = true ∧ typedAuditGate cap img f.code = true ∧ f.pc = 0 := by
  unfold directChecked at picked
  simp only [Bind.bind] at picked
  obtain ⟨⟨cap,rd⟩,raw,picked⟩ := Option.bind_eq_some_iff.mp picked
  by_cases gate : (directFrameAllowed name cap && typedAuditGate cap img rd.code && (rd.pc == 0)) = true
  · simp only [gate,guard,ite_true,Option.bind_some,Pure.pure,Option.some.injEq] at picked
    subst f
    simp only [Bool.and_eq_true,beq_iff_eq] at gate
    exact ⟨cap,raw,gate.1.1,gate.1.2,gate.2⟩
  · simp [gate,guard] at picked

theorem directChecked_call {img rank index name args s f}
    (picked : directChecked img rank index name args s = some f) :
    (world rank).call name args s = f.invoke (fun _ => world (rank-1)) := by
  obtain ⟨cap,raw,_,_,_⟩ := directChecked_capture picked
  exact (directFrame_call rank index name args s (directPacket_of_selected raw)).trans
    (by rw [raw]; rfl)

end RegexRel.OneReader.SizeRec
