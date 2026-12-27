module

public import RegexRel.SourceMatch.Trust.NativeClassStep14

/-! One sufficient bound for an entire decoded list. It follows the
high-water mark of the non-recycling suffix allocator. It is independent
of the current journal limit and is never interpreted as a denial. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassSpace14
open NativeClassStep14
open NativeSuffix14 (header nextIndex endAddress)
open MirPaidClassUnion14 (State)

def extra : NativeClassStep14.Member → Nat
  | .unit t xs => 8 * NativeClassRequests14.itemCapacity t xs
  | .range .. => 0

def bound : Nat → Nat → List NativeClassStep14.Member → Nat
  | limit, _, [] => limit
  | limit, n, x :: xs =>
    let width := n + x.incoming.length
    bound (limit + 192 + extra x + 8*width) width xs

def ordered (xs : List NativeClassStep14.Member) : Prop := ∀ x ∈ xs, x.ordered

theorem above (limit n : Nat) (xs : List NativeClassStep14.Member) : limit ≤ bound limit n xs := by
  induction xs generalizing limit n with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [bound]
    exact Nat.le_trans (by omega) (ih _ _)

theorem mono {l m n k : Nat} (lm : l ≤ m) (nk : n ≤ k) (xs : List NativeClassStep14.Member) :
    bound l n xs ≤ bound m k xs := by
  induction xs generalizing l m n k with
  | nil => exact lm
  | cons x xs ih =>
    rw [bound,bound]
    exact ih (by omega) (by omega)

theorem padding (limit : Nat) : header (nextIndex limit) ≤ limit + 8 := by
  unfold header nextIndex
  omega

theorem allocation (limit slots : Nat) :
    endAddress (nextIndex limit) slots ≤ limit+32+8*slots := by
  have := padding limit
  unfold endAddress NativeSuffix14.data
  omega

theorem before (limit : Nat) (x : NativeClassStep14.Member) : x.before limit ≤ limit+160+extra x := by
  cases x with
  | unit tok words =>
    have := allocation limit (NativeClassRequests14.itemCapacity tok words)
    simp only [NativeClassStep14.Member.before,NativeClassRequests14.itemMark,extra]
    omega
  | range l r lo hi a b =>
    have step := allocation limit 1
    have step' := allocation (endAddress (nextIndex limit) 1) 1
    have step'' := padding (endAddress (nextIndex (endAddress (nextIndex limit) 1)) 1)
    simp only [NativeClassStep14.Member.before,NativeClassRange14.mark,NativeRangeFinish14.index,
      NativeClassEndpoints14.markAfter,NativeRangeSuffix14.mark_eq,extra]
    omega

theorem after (limit : Nat) (old : State) (x : NativeClassStep14.Member) :
    x.after limit old ≤ limit + 192 + extra x + 8*(old.words.length + x.incoming.length) := by
  apply (allocation _ _).trans
  have := before limit x
  omega

theorem room {limit : Nat} {old : State} {x : NativeClassStep14.Member} {xs : List NativeClassStep14.Member}
    (meter : MirPaid14.Meter) (fits : bound limit old.words.length (x::xs) < 2^63) :
    Room meter limit old x := by
  rw [bound] at fits
  have ok := lt_of_le_of_lt (above (limit + 192 + extra x + 8*(old.words.length+x.incoming.length)) (old.words.length+x.incoming.length) xs) fits
  have pre := before limit x
  exact ⟨by omega,by omega,fun _ => (after limit old x).trans_lt ok⟩

theorem rest {limit : Nat} {old next : State} {x : NativeClassStep14.Member} {xs : List NativeClassStep14.Member}
    (fits : bound limit old.words.length (x::xs) < 2^63)
    (size : next.words.length ≤ old.words.length + x.incoming.length) :
    bound (x.after limit old) next.words.length xs < 2^63 := by
  rw [bound] at fits
  exact (mono (after _ _ _) size xs).trans_lt fits

theorem length {code : ClassCompilation.Image mir} {owner : Nat} {old : State} {x : NativeClassStep14.Member}
    {typed : MirClassFold14.Step}
    (size : 8 * (old.words.length + x.incoming.length) < 2^63)
    (step : MirClassFold14.step code.program owner old.words x.item x.incoming = some typed) :
    (MirPaidClassUnion14.after x.item old x.incoming typed).words.length ≤
      old.words.length + x.incoming.length := by
  obtain ⟨out,ran,_,_,_,_,le⟩ := MirClassFold14.step_exact code owner old.words x.item x.incoming (by omega)
  cases Option.some.inj (ran.symm.trans step)
  exact le

end RegexRel.SourceMatch.Trust.NativeClassSpace14
