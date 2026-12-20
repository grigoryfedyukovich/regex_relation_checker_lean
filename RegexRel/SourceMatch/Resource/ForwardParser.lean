module

public import RegexRel.SourceMatch.Resource.ForwardBudget

/-! Parser payload under an explicit vector and ownership accounting contract.
Character indexes, expression vectors, boxes and labels have separate strides. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open MatchRelC1NfaResource (requestCeiling)
open RustParserRecursive (Parsed)

structure MovingBuffer where
  old : Nat
  current : Nat

def MovingBuffer.bytes (b : MovingBuffer) (stride : Nat) : Nat :=
  stride * b.old + stride * b.current

def MovingBuffer.Fits (b : MovingBuffer) (peak : Nat) : Prop :=
  b.old ≤ requestCeiling 4 peak ∧ b.current ≤ requestCeiling 4 peak

theorem MovingBuffer.bytes_le {b : MovingBuffer} {peak : Nat} (fit : b.Fits peak) (stride : Nat) :
    b.bytes stride ≤ 2 * (stride * requestCeiling 4 peak) := by
  rw [MovingBuffer.bytes, Nat.two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ fit.1) (Nat.mul_le_mul_left _ fit.2)

private theorem sum_buffer_bytes (buffers : List MovingBuffer) (stride peak : Nat)
    (fits : ∀ b ∈ buffers, b.Fits peak) :
    (buffers.map (fun b => b.bytes stride)).sum ≤
      buffers.length * (2 * (stride * requestCeiling 4 peak)) := by
  induction buffers with
  | nil => simp
  | cons first rest ih =>
    have head := MovingBuffer.bytes_le (fits first (by simp)) stride
    have tail := ih (fun b inRest => fits b (List.mem_cons_of_mem _ inRest))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Pending parser vectors are charged separately from the retained AST.
The allocator must supply the indicated layout and growth policy. -/
structure ParserPayload where
  index : MovingBuffer
  pending : List MovingBuffer
  ast : List MovingBuffer
  labels : List MovingBuffer
  boxes : Nat

def ParserPayload.Fits (n : Nat) (live : ParserPayload) : Prop :=
  live.index.Fits n ∧
  live.pending.length ≤ 4 * (n + 1) ∧
  live.ast.length ≤ n + 2 ∧ live.labels.length ≤ n + 2 ∧ live.boxes ≤ n + 2 ∧
  (∀ b ∈ live.pending, b.Fits (n + 2)) ∧
  (∀ b ∈ live.ast, b.Fits (n + 2)) ∧
  (∀ b ∈ live.labels, b.Fits 0x110000)

def ParserPayload.bytes (live : ParserPayload) : Nat :=
  live.index.bytes 16 + (live.pending.map (fun b => b.bytes 48)).sum +
    (live.ast.map (fun b => b.bytes 48)).sum + (live.labels.map (fun b => b.bytes 8)).sum +
    48 * live.boxes

def parserBytes (pattern : String) : Nat :=
  let n := scalarSlots pattern
  2 * (16 * requestCeiling 4 n) +
    (4 * (n + 1) + (n + 2)) * (2 * (48 * requestCeiling 4 (n + 2))) +
    (n + 2) * (2 * (8 * requestCeiling 4 0x110000)) + 48 * (n + 2)

theorem parser_payload {pattern : String} {live : ParserPayload}
    (fit : live.Fits (scalarSlots pattern)) : live.bytes ≤ parserBytes pattern := by
  obtain ⟨index, pending, ast, labels, boxes, pendingFits, astFits, labelFits⟩ := fit
  have pendingBound := (sum_buffer_bytes _ 48 _ pendingFits).trans (Nat.mul_le_mul_right _ pending)
  have astBound := (sum_buffer_bytes _ 48 _ astFits).trans (Nat.mul_le_mul_right _ ast)
  have labelBound := (sum_buffer_bytes _ 8 _ labelFits).trans (Nat.mul_le_mul_right _ labels)
  have boxBound := Nat.mul_le_mul_left 48 boxes
  have indexBound := MovingBuffer.bytes_le index 16
  unfold ParserPayload.bytes parserBytes
  dsimp only
  rw [Nat.add_mul (4 * (scalarSlots pattern + 1)) (scalarSlots pattern + 2)]
  omega

theorem parser_exact_syntax_bounds {cfg : MatchRelG3RawNfa.NativeConfig}
    {pattern subject : String} {tree : Parsed} (checked : prepare cfg pattern subject = .ok tree) :
    tree.next = scalarSlots pattern ∧
    (MatchRelB2MirSyntaxBudget.treeSize tree.expr).nodes ≤ scalarSlots pattern + 2 ∧
    3 * (MatchRelB2MirSyntaxBudget.treeSize tree.expr).repeatDepth ≤ scalarSlots pattern + 1 := by
  have r := Parse.on_success _ _ _ ((Parse.run_ok ..).mpr (prepare_ok.mp checked).2.1)
  exact ⟨r.consumed, r.nodes, r.depth⟩

theorem parser_payload_layout {pattern : String} (ready : Parse.Ready pattern) :
    MatchRelC1NfaResource.FitsLayout 16 (requestCeiling 4 (scalarSlots pattern)) ∧
    MatchRelC1NfaResource.FitsLayout 48 (requestCeiling 4 (scalarSlots pattern + 2)) := by
  exact ⟨(Nat.mul_le_mul_right _ (show 16 ≤ 48 by decide)).trans_lt
    ((ready.vector (show scalarSlots pattern ≤ pattern.toList.length + 2 by
      unfold scalarSlots; omega)).1), ready.expressions⟩

end RegexRel.SourceMatch.Resource
