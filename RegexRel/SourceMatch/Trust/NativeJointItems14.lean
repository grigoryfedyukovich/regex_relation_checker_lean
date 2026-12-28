module

public import RegexRel.SourceMatch.Trust.NativeCoexistLayout14
public import RegexRel.SourceMatch.Trust.NativeVecPayBytes14

/-! A shared heap can contain receiver bytes, an expression slice and
registered character sets in any order above the receiver. A cursor store
does not rewrite either collection. In-place push needs only a local gap
between the next record and the complete reservations of the live sets. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointItems14

open NativeCoexist14 (Lower LayoutFits Keeps)
open NativeReceiverBytesLayout14 (Layout Targets Readable setPosition position_frame)
open NativeVecPayBytes14 (Fits readItems writeOne readItems_congr)
open NativeNormalize14 (registered footprint Memory)
open NativeRepeatReturn14 (Expr)
open NativeLoan14 (Place)
open MirIntervalBytes14 (Heap)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)

structure View (cut addr : Nat) (l : Layout) (t : Targets) (s : Cursor Policy)
    (ptr : Nat) (xs : List Expr) (frontier : Nat) (m : Memory) (ps : List Place) (h : Heap) : Prop where
  bounds : LayoutFits cut addr l t s
  receiver : Readable h addr l t s
  census : NativeCensus14.Valid h m ps frontier
  lower : Lower cut m
  enclosed : cut ≤ frontier
  slice : xs ≠ [] → cut ≤ ptr
  extent : ptr+40*xs.length ≤ frontier
  decoded : readItems h ptr xs.length = some xs

variable {cut addr ptr frontier : Nat} {l : Layout} {t : Targets} {s : Cursor Policy}
  {xs : List Expr} {m : Memory} {ps : List Place} {h : Heap}

theorem cursor (v : View cut addr l t s ptr xs frontier m ps h)
    {n : Nat} (inside : n ≤ s.entries.length) :
    let out := setPosition h addr l n
    View cut addr l t {s with pos := n} ptr xs frontier m ps out ∧
      ∀ p, NativeNormalize14.read out m p = NativeNormalize14.read h m p := by
  have same (q : Nat) (above : cut ≤ q) : setPosition h addr l n q = h q :=
    position_frame _ _ _ _ _ (.inr (v.bounds.position.trans above))
  obtain ⟨valid,reads⟩ := NativeCoexist14.census_replace v.lower v.enclosed same v.census
  refine ⟨⟨v.bounds.set n,v.receiver.update inside,valid,v.lower,v.enclosed,v.slice,v.extent,?_⟩,reads⟩
  refine (readItems_congr _ h ptr xs.length ?_).trans v.decoded
  intro q after before
  apply same
  exact (v.slice (by intro eq; rw [eq,List.length_nil] at before; omega)).trans after

/-- A suffix action may allocate, retire and change vector epochs. When
it preserves the prefix, both the receiver and saved expressions survive. -/
theorem suffix (v : View cut addr l t s ptr xs frontier m ps h)
    {out next m' ps'} (frame : Keeps frontier h out) (forward : frontier ≤ next)
    (census : NativeCensus14.Valid out m' ps' next) (low : Lower cut m') :
    View cut addr l t s ptr xs next m' ps' out := by
  have kept : Keeps cut h out := fun q before => frame q (before.trans_le v.enclosed)
  exact ⟨v.bounds,NativeCoexist14.readable v.bounds kept v.receiver,census,low,
    v.enclosed.trans forward,v.slice,v.extent.trans forward,
    (readItems_congr _ h ptr xs.length (fun q _ hi => frame q (hi.trans_le v.extent))).trans v.decoded⟩

theorem append (v : View cut addr l t s ptr xs frontier m ps h) {x : Expr} (fits : Fits x)
    (above : cut ≤ ptr) (room : ptr+40*(xs.length+1) ≤ frontier)
    (gap : ∀ p r, registered m p = some r → ∀ q, footprint p r q →
      q < ptr+40*xs.length ∨ ptr+40*(xs.length+1) ≤ q) :
    let out := writeOne h (ptr+40*xs.length) x
    View cut addr l t s ptr (xs++[x]) frontier m ps out ∧
      ∀ p, NativeNormalize14.read out m p = NativeNormalize14.read h m p := by
  let out := writeOne h (ptr+40*xs.length) x
  have frame : Keeps cut h out := fun q before =>
    NativeVecPayBytes14.writeOne_outside _ _ _ _ (.inl (by omega))
  have agree (p : Place) (r : NativeSet14.Region) (reg : registered m p = some r)
      (q : Nat) (hit : footprint p r q) : out q = h q :=
    NativeVecPayBytes14.writeOne_outside _ _ _ _ (by have := gap _ _ reg _ hit; omega)
  have valid : NativeCensus14.Valid out m ps frontier :=
    ⟨NativeHeapGuard14.preserve v.census.heap v.census.heap.registry
      (fun _ _ => rfl) (fun p _ r => agree p r),
      ⟨v.census.fence.memory,fun q high =>
        (NativeVecPayBytes14.writeOne_outside h (ptr+40*xs.length) x q
          (.inr (by omega))).trans (v.census.fence.bytes q high),v.census.fence.bounds⟩,v.census.exact⟩
  refine ⟨⟨v.bounds,NativeCoexist14.readable v.bounds frame v.receiver,valid,v.lower,v.enclosed,
    fun _ => above,by simpa using room,?_⟩,?_⟩
  · simpa using NativeVecPayBytes14.append_in_place v.decoded fits
  · intro p
    change NativeNormalize14.read out m p = NativeNormalize14.read h m p
    apply Option.ext
    intro rows
    simp only [NativeNormalize14.read,Option.bind_eq_some_iff]
    exact exists_congr fun r => and_congr_right fun reg =>
      ⟨fun got => NativeHeapGuard14.read_frame got (fun q hit => (agree p r reg q hit).symm),
       fun got => NativeHeapGuard14.read_frame got (agree p r reg)⟩

end RegexRel.SourceMatch.Trust.NativeJointItems14
