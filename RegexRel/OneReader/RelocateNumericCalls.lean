import RegexRel.OneReader.RelocateNumericFrame
import RegexRel.OneReader.RelocateCursor

/-! Transfer a numeric-frame child return through the paired receiver and
leave the full caller intact outside its updated owner field. -/
namespace RegexRel.OneReader.Relocate
open RustParserStream
open ValueMemory
open ParserGroup (Owner)
open ClassParser (ownerValue configSlot)
set_option maxRecDepth 18000

def NumericUpdate (cfg : Val) (call : Call) (name input : String) (pos stop : Nat) (v : Val) : Prop :=
  ∀ S c at_ d way, Borrow cfg S c d way → sub (S c) at_ = some (Owner input pos (.ref d way)) →
    ∃ Y, put (Owner input stop (.ref d way)) (S c) at_ = some Y ∧
      call name [.ref c at_] S = some (v,S.set c Y)

theorem set_current (s : Store) (r : Nat) : s.set r (s r) = s := by
  funext q
  by_cases equal : q = r <;> simp [Store.set,equal]

structure NumericCursors (W : World) (input : String) : Prop where
  peek : ∀ pos, pos ≤ input.toList.length → PeekOn W.call input pos
  offset : ∀ pos, pos ≤ input.toList.length → ∀ S c at_ d way,
    sub (S c) at_ = some (Owner input pos (.ref d way)) →
    W.call "Parser::<'_>::current_offset" [.ref c at_] S = some (.nat (currentOffset input pos),S)
  bump : ∀ pos, pos ≤ input.toList.length → ∀ S c at_ d way,
    sub (S c) at_ = some (Owner input pos (.ref d way)) →
    ∃ Y, put (Owner input (bump input pos).2 (.ref d way)) (S c) at_ = some Y ∧
      W.call "Parser::<'_>::bump" [.ref c at_] S = some (Cursor.result (bump input pos).1,S.set c Y)

theorem NumericCursors.peek_update {W : World} {input : String} {pos : Nat} {cfg : Val}
    (cursor : NumericCursors W input) (inside : pos ≤ input.toList.length) :
    NumericUpdate cfg W.call "Parser::<'_>::peek" input pos pos (Cursor.result (RustParserStream.peek input pos)) := by
  intro S c at_ d way _ held
  exact ⟨S c,put_same held,by simpa only [set_current] using cursor.peek pos inside S c at_ d way held⟩

theorem NumericCursors.offset_update {W : World} {input : String} {pos : Nat} {cfg : Val}
    (cursor : NumericCursors W input) (inside : pos ≤ input.toList.length) :
    NumericUpdate cfg W.call "Parser::<'_>::current_offset" input pos pos (.nat (currentOffset input pos)) := by
  intro S c at_ d way _ held
  exact ⟨S c,put_same held,by simpa only [set_current] using cursor.offset pos inside S c at_ d way held⟩

theorem NumericCursors.bump_update {W : World} {input : String} {pos : Nat} {cfg : Val}
    (cursor : NumericCursors W input) (inside : pos ≤ input.toList.length) :
    NumericUpdate cfg W.call "Parser::<'_>::bump" input pos (RustParserStream.bump input pos).2 (Cursor.result (RustParserStream.bump input pos).1) :=
  fun S c at_ d way _ held => cursor.bump pos inside S c at_ d way held

theorem singleton_ref_moves {ρ : Map} {r q : Nat} {path : List Nat} {args : List Val}
    (fit : ρ.Fit) (paired : ρ r q path) (same : SameL ρ [.ref r []] args) :
    args = [.ref q path] := by
  cases same with
  | cons head tail =>
    cases tail
    cases head with
    | ref _ actual =>
      obtain ⟨rfl,rfl⟩ := fit.one paired actual
      simp

theorem numeric_update_answer {count oldRoot k c d : Nat} {at_ way : List Nat}
    {cfg : Val} {W : World} {input : String} {pos stop : Nat} {r : CallRecord}
    (room : 200 < k) (size : count ≤ oldRoot) (old : oldRoot < configSlot) (apart : c ≠ d)
    (flat : solid cfg = true) (value : solid r.result = true)
    (arguments : r.args = [.ref oldRoot []]) (ownerAt : r.caller oldRoot = ownerValue input pos)
    (cfgAt : r.caller configSlot = cfg) (returned : r.returned = r.caller.set oldRoot (ownerValue input stop))
    (child : NumericUpdate cfg W.call r.name input pos stop r.result) :
    Answers (numericMap count oldRoot k c at_ d way) W r := by
  intro args S same rel
  let ρ := numericMap count oldRoot k c at_ d way
  have fit := numericMap_fit room size old apart (at_ := at_) (way := way)
  have ownerPair : ρ oldRoot (c+k) at_ := numericMap_owner
  have cfgPair : ρ configSlot (d+k) way := numericMap_config
  rw [arguments] at same
  obtain rfl := singleton_ref_moves fit ownerPair same
  obtain ⟨O,seen,own⟩ := rel _ _ _ ownerPair
  rw [ownerAt] at own
  rw [paired_owner_back fit cfgPair own] at seen
  obtain ⟨C,atCfg,sameCfg⟩ := rel _ _ _ cfgPair
  rw [cfgAt] at sameCfg
  rw [solid_same flat sameCfg] at atCfg
  have borrow : Borrow cfg S (c+k) (d+k) way := ⟨fun h => apart (Nat.add_right_cancel h),atCfg⟩
  obtain ⟨Y,wrote,called⟩ := child S (c+k) at_ (d+k) way borrow seen
  obtain ⟨Z,recorded,post,kept⟩ := rel.put fit ownerPair (paired_owner cfgPair input stop)
    (show put (ownerValue input stop) (r.caller oldRoot) [] = some (ownerValue input stop) by rfl)
  rw [List.append_nil,wrote] at recorded
  obtain rfl := Option.some.inj recorded
  exact ⟨_,_,called,same_solid _ value,returned ▸ post,kept⟩

end RegexRel.OneReader.Relocate
