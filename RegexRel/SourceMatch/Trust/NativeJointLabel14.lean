module

public import RegexRel.SourceMatch.Trust.NativeJointPaid14

/-! The set reached by following the expression payload is owned,
decodes to the typed rows and satisfies the ordering required by the
membership and cloning callers. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointLabel14

open NativePaidRepeat14 (Image)
open NativeParserStore14 (Arena Physical dot_ready)
open NativeParserFrame14 (classRoom VacantAbove atomFrame)
open NativeParserStack14 (atomIn)
open NativeClassScan14 (InputCell)
open NativeRepeatDot14 (Payload carry span)
open NativeVecPayDotPrefix14 (nextFunds draw_result)
open NativePaidDotRoute14 (price bumpedCall)
open NativePlacementPayMeter14 (Request)
open NativeAtomDot14 (frontier)
open NativeVecPayStore14 (State)
open NativeParserWire14 (Next)
open NativeRepeatReturn14 (Expr)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open RustParserStream (Entry peek)
open RegexSourceLanguage (Policy)

structure Label (a : Arena) (x : Expr) (rows : List Interval) : Prop where
  resident : x.place ∈ a.kept
  owner : NativeClassEntry14.Owned a.u.owners x.place
  value : a.u.read x.place = some rows
  normalized : RustIntervals.Normalized rows

theorem relocate {s : State} {xs : List Expr} {x : Expr} {rows : List Interval}
    (valid : NativeVecPayStore14.Valid s xs) (h : Label s.arena x rows) :
    Label (NativeVecPayStore14.relocated s xs x).arena x rows := by
  refine ⟨h.resident,h.owner,?_,h.normalized⟩
  have old := h.value
  rw [NativeDomainOwners14.State.read_words] at old ⊢
  exact (congrArg (Option.map (List.map MirNormalization14.project))
    (NativeVecPayStore14.relocated_preserves (x := x) valid h.resident)).trans old

theorem spare {s : State} {xs : List Expr} {x : Expr} {rows : List Interval}
    (valid : NativeVecPayStore14.Valid s xs)
    (room : s.buffer.length < s.buffer.capacity) (h : Label s.arena x rows) :
    Label (NativeVecPayStore14.inPlace s x).arena x rows := by
  refine ⟨h.resident,h.owner,?_,h.normalized⟩
  have old := h.value
  rw [NativeDomainOwners14.State.read_words] at old ⊢
  exact (congrArg (Option.map (List.map MirNormalization14.project))
    (NativeVecPayStore14.inPlace_preserves (x := x) valid room h.resident)).trans old

set_option maxHeartbeats 800000 in
theorem paid (im : Image raw manifest) {b cap funds : Nat} {a : Arena} {s : Physical}
    {r : Ref} {cell : InputCell} {cursor : Cursor Policy}
    (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (valid : a.Valid) (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (isDot : e.character = '.')
    (enough : price cursor.config.alphabet cursor.config.dotMatchesNewline ≤ funds)
    (space : frontier a.limit cursor.config.alphabet cursor.config.dotMatchesNewline < 2^63)
    {next : Next Payload} {history : List Request}
    (execution : NativePaidRepeat14.run im b cap a s r cell funds =
      some (updated cell cursor,⟨history,nextFunds cursor funds,.ok next⟩)) :
    ∃ x, Label next.state.2.arena x
      (RustCharsetAlphabet.dotIntervals cursor.config.alphabet cursor.config.dotMatchesNewline) ∧
      x.start = RustParserStream.currentOffset cursor.input cursor.pos ∧
      x.stop = RustParserStream.currentOffset cursor.input (cursor.pos+1) ∧
      next.state.2.arena.kept = x.place :: a.kept := by
  let c := NativeParserStore14.dot a b cap (atomIn b s r)
  have caller := dot_ready (a := a) s r room valid
  obtain ⟨parent,ret,stack,requests,ran,previous,_,placed⟩ :=
    NativePaidDotRoute14.funded_execution (im := NativePaidRepeat14.image im)
      caller valid.exact live exclusive related width found isDot enough space
  have routed := (NativePaidDotRoute14.receiver (im := NativePaidRepeat14.image im)
    live exclusive related width found isDot).1
  have drawn := draw_result routed previous
  obtain ⟨rawRet,_,_,oldDraw,paidResult⟩ :=
    NativePaidDotRoute14.funded_storage (im := NativePaidRepeat14.image im) caller
      cursor.config.alphabet cursor.config.dotMatchesNewline funds enough space
  have eq : rawRet = ret := by
    change NativeAtomDot14.draw c cursor.config.alphabet cursor.config.dotMatchesNewline _ = _ at drawn
    cases Option.some.inj (oldDraw.symm.trans drawn)
    rfl
  subst rawRet
  let payload := carry a cursor.config ret (nextFunds cursor funds)
  obtain ⟨_,out,_,ranNext,_,state,_⟩ :=
    NativeParserWire14.direct im.site room fresh parent exclusive related (span cursor ret) payload
  have finished : NativePaidRepeat14.run im b cap a s r cell funds =
      some (updated cell cursor,⟨requests,nextFunds cursor funds,.ok out⟩) := by
    change stack (atomFrame b).base = _ at placed
    unfold span payload nextFunds at ranNext
    simp [NativePaidRepeat14.run,NativeParserTransfer14.entry_eq room fresh,
      NativeParserSite14.receiver_eq,ran,NativePaidRepeat14.finish,placed,parent,ranNext,nextFunds]
    rfl
  cases Option.some.inj (execution.symm.trans finished)
  rw [state]
  exact ⟨span cursor ret,⟨List.mem_cons_self,paidResult.owned,paidResult.value,
    (RustCharsetAlphabet.dot_contract _ _).2.1⟩,rfl,rfl,rfl⟩

end RegexRel.SourceMatch.Trust.NativeJointLabel14
