module

public import RegexRel.SourceMatch.Trust.NativeJointSpare14

public import RegexRel.SourceMatch.Trust.NativeCoexistClassSet14
public import RegexRel.SourceMatch.Trust.NativeJointClassRoot14
public import RegexRel.SourceMatch.Trust.NativeJointLabel14

/-! The root class route exposes the appended expression's owned label.
The rows are those of the typed return and remain readable through the
actual parts relocation in the shared byte heap. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClassRead14

open NativeJointLabel14 (Label)
open NativeJointCursor14 (Active start)
open NativeJointStart14 (store)
open NativeJointClassRoot14 (run)
open NativeJointRoute14 (Admission)
open NativeVecPayStore14 (Space request relocated inPlace)
open NativeRootResult14 (reference)
open NativeRootRoute14 (Program)
open NativeRootEntry14 (expected concatBase)
open NativeConcatFrame14 (childBase)
open NativeRepeatClass14 (span)
open MirPaid14 (Meter newCut)
open MirPaidEntry14 (seedCut)
open MirCursor14 (initial)
open RustParserStream (peek Entry currentOffset)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)

theorem append_label {base cap : Nat} {caller : NativeConcatFrame14.Physical}
    {next : NativeConcatFrame14.Next σ} {storage xs x c loans gen past funds}
    {r : NativeVecPayCaller14.Report κ σ} {out} {rows}
    (valid : NativeVecPayStore14.Valid storage xs)
    (label : Label storage.arena x rows)
    (effect : NativeJointPush14.Effect base cap caller next storage xs x c loans gen past funds r)
    (appended : r.outcome = .ok (.appended out)) :
    Active out.payload.2 (xs ++ [x]) c loans gen ∧ Label out.payload.2.arena x rows := by
  unfold NativeJointPush14.Effect at effect
  rw [appended] at effect
  obtain ⟨_,active,placed⟩ := effect
  refine ⟨active,?_⟩
  split at placed
  · rename_i spare
    rw [placed.1]
    exact NativeJointLabel14.spare valid spare label
  · rw [placed.1]
    exact NativeJointLabel14.relocate valid label

set_option maxHeartbeats 1000000 in
theorem execute (im : Program raw manifest) (addr : Address) {m : Meter}
    {frame cap funds : Nat} {p : Policy} {input : String}
    (h : Admission m frame cap p input) {e : Entry} (first : peek input 0 = some e)
    (bracket : e.character = '[') {paid : List ParserClassTimeline.Cut} {v : NativeClassEnd14.View}
    (value : reference im m addr frame p input = ⟨paid,.ok (some (.ok v))⟩)
    (plain : NativeConcatApply14.bare {initial input p with pos := v.stop})
    (funded : 160 ≤ funds) :
    ∃ (j : NativeJointClassSync14.Joint) (r : NativeJointClassPay14.Payment)
        (out : NativeConcatFrame14.Returned (NativeParserStore14.Arena × NativeVecPayStore14.State))
        (x : NativeRepeatReturn14.Expr), run im m addr frame cap funds p input =
        .ok ⟨[newCut input,seedCut] ++ paid,.ok (some (.returned j.loans r))⟩ ∧
      r.outcome = .ok (.appended out) ∧ r.conserves funds ∧ r.remaining = funds-160 ∧
      out.parts.items = [x] ∧ out.payload.2.items = some [x] ∧
      Active out.payload.2 [x] {initial input p with pos := v.stop} j.loans (5+(v.stop-1)) ∧
      Label out.payload.2.arena x v.rows ∧ x.start = 0 ∧ x.stop = currentOffset input v.stop ∧
      out.payload.2.arena.limit + 512 < 2^63 := by
  let b := concatBase frame
  let entry := (expected frame p input).concat
  let st := start p input
  let cursor := initial input p
  obtain ⟨d,j,r,done,raw,rows,linked,quoted,account,effect,storedRows,registry⟩ :=
    NativeJointClassRoot14.delivery im addr h first bracket value plain funds
  let x := span cursor v.stop d
  have valid := NativeJointClassRoot14.valid h first bracket
  have census := valid.active.shared.storage.census
  obtain ⟨ready,slots⟩ := NativeParserStore14.class_ready entry.stack entry.receiver
    (NativeRepeatClass14.lo cursor) valid.room census
  have runtime := congrArg Journal.Receipt.output raw
  have live : MirBorrow14.read entry.cell entry.receiver = some cursor := valid.live
  have stable := valid.active.ready.readable.stable
  obtain ⟨owner,words,read,regular⟩ :=
    NativeCoexistClassSet14.owned ready census.exact slots live valid.exclusive
      stable.stream stable.width first bracket valid.space runtime
  have projection := rows
  rw [NativeDomainOwners14.State.read_words,read] at projection
  have sameRows : words.map MirNormalization14.project = v.rows := Option.some.inj projection
  have atHandoff : Label j.storage.arena x v.rows := by
    refine ⟨linked.resident,?_,storedRows,sameRows ▸ regular.2⟩
    rw [registry]
    exact owner
  have spare : ¬j.storage.buffer.length < j.storage.buffer.capacity := by
    rw [linked.parts]
    exact Nat.lt_irrefl 0
  have requestBytes : (request b j.storage).bytes = 160 := by
    rw [NativeVecPayStore14.request_bytes]
    change 40*(NativeGrow14.growthCapacity j.storage.buffer.capacity) = 160
    rw [linked.parts]
    rfl
  have enough : (request b j.storage).bytes ≤ funds := requestBytes.symm ▸ funded
  have bound := linked.bound
  have room : j.storage.arena.limit < 2^63 := bound.trans_lt valid.space
  have placement : Space j.storage := by
    refine ⟨?_,?_⟩
    · rw [← NativeVecPayStore14.request_bytes b,requestBytes]
      decide
    · rw [← NativeVecPayStore14.request_endpoint b]
      rw [NativePlacementPayMeter14.Request.endpoint,requestBytes]
      change 8 * max 1 ((j.storage.arena.limit+7)/8) + 160 ≤ 2^64
      omega
  let next := NativeConcatFrame14.after b entry.stack
    (NativeVecPay14.parts j.storage []) j.next (.ok x)
  let out := NativeVecPay14.attach next (relocated j.storage [] x)
  have shape : r = ⟨[request b j.storage],funds-(request b j.storage).bytes,.ok (.appended out)⟩ := by
    rw [quoted,NativeVecPayRoute14.quote,ite_eq_right spare,ite_eq_left enough,ite_eq_left placement]
    rfl
  have appended : r.outcome = .ok (.appended out) := by rw [shape]
  obtain ⟨active,label⟩ := append_label linked.active.shared.storage atHandoff effect appended
  have continued : NativeVecPay14.Continued b cap j.next j.storage.buffer.owner [x] out := by
    unfold NativeJointPush14.Effect at effect
    rw [appended] at effect
    exact effect.1
  have high : j.storage.arena.limit + 1024 < 2^63 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right linked.bound _) (NativeJointSpare14.class_space h.fits)
  have small : out.payload.2.arena.limit + 512 < 2^63 := by
    change 8 * max 1 ((j.storage.arena.limit+7)/8) +
      40*NativeGrow14.growthCapacity j.storage.buffer.capacity + 512 < 2^63
    rw [linked.parts]
    change 8 * max 1 ((j.storage.arena.limit+7)/8) + 160 + 512 < 2^63
    omega
  exact ⟨j,r,out,x,done,appended,account,
    by rw [shape,requestBytes],continued.itemsAtLoop,active.shared.storage.decoded,active,label,
    NativeRootEntry14.offset_zero p input,rfl,small⟩

end RegexRel.SourceMatch.Trust.NativeCoexistClassRead14
