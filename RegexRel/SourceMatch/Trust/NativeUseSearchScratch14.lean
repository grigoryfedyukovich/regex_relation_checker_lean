module

public import RegexRel.SourceMatch.Trust.NativeUseSearchDrop14

/-! Recover the original allocation fields of the IntoIter descriptor.
    The mutable cursor is separate, so cleanup uses the same backing
    pointer and capacity after any number of yields. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchScratch14

open NativeDomainOwners14 (State)
open NativeParserStore14 (Arena)
open NativeUseCapture14 (address)
open NativeUseSearchQueue14 (WordAt)
open VecHeader14 (Header)

theorem entered_words {s t : State} {vec base : Nat} {h : Header}
    (loaded : VecHeader14.read s.bytes vec = some h)
    (room : NativeUseSearchIterator14.Space base h.data h.capacity h.len)
    (ran : NativeUseSearchIterator14.enter s vec base = some t) :
    WordAt t.bytes base h.data ∧ WordAt t.bytes (base+16) h.capacity := by
  have ⟨_,_,_,legal⟩ := VecHeader14.read_valid _ _ _ loaded
  let words := [h.data,h.data,h.capacity,h.data+4*h.len]
  have wrote : ⟨MirIntervalBytes14.writeBytes s.bytes base (NativeUseSearchKeyStore14.pack words),s.owners⟩ = t := by
    simpa [NativeUseSearchIterator14.enter,loaded,room,guard,NativeUseSearchIterator14.descriptor,
      NativeUseSearchKeyStore14.pack,words,List.append_assoc] using ran
  have dataRead : WordAt t.bytes (base+8*0) h.data := by
    rw [← wrote]
    exact ⟨NativeUseSearchKeyStore14.packed_word (ids := words) rfl,legal.2.2.2.2.1⟩
  have capRead : WordAt t.bytes (base+8*2) h.capacity := by
    rw [← wrote]
    exact ⟨NativeUseSearchKeyStore14.packed_word (ids := words) rfl,by have size := legal.2.2.2.1; omega⟩
  exact ⟨by simpa using dataRead,capRead⟩

theorem letters_words {a b : Arena} {funds left : Nat} {letters : List Scalar}
    (ran : NativeUseSearchLetters14.run a funds letters = some (b,left)) :
    WordAt b.u.bytes (address a) (address a+32) ∧
      WordAt b.u.bytes (address a+16) letters.length := by
  by_cases fits : NativeUseSearchLetters14.Fits (address a) letters.length
  · by_cases paid : 4*letters.length ≤ funds
    · simp only [NativeUseSearchLetters14.run,guard,fits,paid,ite_true,Bind.bind,Pure.pure,Option.bind_some] at ran
      obtain ⟨t,entered,wrote⟩ := Option.bind_eq_some_iff.mp ran
      have pos : 0 < address a := Nat.mul_pos (by decide) (NativeSuffix14.nextIndex_positive a.limit)
      have aligned : address a % 8 = 0 := Nat.mul_mod_right _ _
      obtain ⟨read,_,space⟩ := NativeUseSearchLetters14.descriptor (s := a.u) pos aligned fits
      have installed : (NativeJointGraphHeap14.alter a t.bytes
          (NativeUseSearchLetters14.tip (address a) letters.length),funds-4*letters.length) = (b,left) :=
        Option.some.inj wrote
      have arena : NativeJointGraphHeap14.alter a t.bytes
          (NativeUseSearchLetters14.tip (address a) letters.length) = b := congrArg Prod.fst installed
      rw [← arena]
      have fields := entered_words read space entered
      exact fields
    · simp [NativeUseSearchLetters14.run,guard,fits,paid] at ran
  · simp [NativeUseSearchLetters14.run,guard,fits] at ran

theorem prepared_words {a b : Arena} {table id funds left : Nat}
    {query : RustSearchMachine.Query} {views : NativeUseSearchNext14.Views query}
    (ran : NativeUseSearchPrepare14.prepare a table id funds query views = some (b,left)) :
    ∃ letters : List Scalar, WordAt b.u.bytes (address a) (address a+32) ∧
      WordAt b.u.bytes (address a+16) letters.length ∧
      b.limit = address a+32+4*letters.length := by
  unfold NativeUseSearchPrepare14.prepare at ran
  obtain ⟨⟨values,t⟩,_,tail⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨letters,_,placed⟩ := Option.bind_eq_some_iff.mp tail
  have words := letters_words placed
  have ended : b.limit = NativeUseSearchLetters14.tip (address a) letters.length := by
    unfold NativeUseSearchLetters14.run at placed
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp placed
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨s,_,out⟩ := Option.bind_eq_some_iff.mp rest
    exact (congrArg (fun result : Arena × Nat => result.1.limit) (Option.some.inj out)).symm
  exact ⟨letters,words.1,words.2,ended⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchScratch14
