module

public import RegexRel.SourceMatch.Trust.NativeJointItems14
public import RegexRel.SourceMatch.Trust.NativeVecPayStore14

/-! A common byte heap for the receiver, retained character sets and
the expression vector. The parts buffer can move between calls. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointHeap14

open NativeCoexist14 (Lower LayoutFits Keeps)
open NativeReceiverBytesLayout14 (Layout Targets Readable setPosition position_frame)
open NativeVecPayStore14
open NativeRepeatReturn14 (Expr)
open NativeParserStore14 (Arena)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)

structure Shared (cut addr : Nat) (l : Layout) (t : Targets) (c : Cursor Policy)
    (s : State) (xs : List Expr) : Prop where
  fits : LayoutFits cut addr l t c
  receiver : Readable s.arena.u.bytes addr l t c
  storage : Valid s xs
  owns : NativeVecPayStore14.Owners s xs
  lower : Lower cut s.arena.u.owners
  before : BeforeBuffer cut s
  inside : cut ≤ s.arena.limit

variable {cut addr : Nat} {l : Layout} {t : Targets} {c : Cursor Policy} {s : State}
  {xs : List Expr} {x : Expr}

theorem view (h : Shared cut addr l t c s xs) :
    NativeJointItems14.View cut addr l t c s.buffer.data xs s.arena.limit
      s.arena.u.owners s.arena.kept s.arena.u.bytes := by
  have len : xs.length = s.buffer.length := NativeVecPayBytes14.readItems_length h.storage.decoded
  have room := h.storage.room
  have bound := h.storage.endpoint
  unfold Buffer.endpoint at bound
  refine ⟨h.fits,h.receiver,h.storage.census,h.lower,h.inside,?_,by omega,?_⟩
  · intro populated
    rcases h.before with empty | ok
    · exact False.elim (populated (List.length_eq_zero_iff.mp (by omega)))
    · exact ok
  · rw [len]
    exact h.storage.decoded

theorem lower_after {after : Arena} (h : Shared cut addr l t c s xs)
    (step : Carries s.arena after) : Lower cut after.u.owners := by
  intro p r registered
  have mem : p ∈ after.kept := by
    obtain ⟨a,located,_⟩ := Option.bind_eq_some_iff.mp registered
    obtain ⟨b,found,test⟩ := Option.bind_eq_some_iff.mp located
    split at test
    · rename_i eq
      exact eq ▸ step.valid.exact.slot found
    · contradiction
  rcases step.footprints p mem r registered with ⟨_,old⟩ | above
  · exact h.lower p r old
  · exact ⟨h.inside.trans (above p.address (.inl ⟨le_rfl,by omega⟩)),
      fun _ => h.inside.trans (above r.data (.inr ⟨le_rfl,by omega⟩))⟩

theorem extend {after : Arena} (h : Shared cut addr l t c s xs)
    (step : Carries s.arena after) : Shared cut addr l t c (withArena s after) xs :=
  ⟨h.fits,NativeCoexist14.readable h.fits
    (fun q low => step.bytes q (low.trans_le h.inside)) h.receiver,
    withArena_valid h.storage step,withArena_owners h.owns step,lower_after h step,
    h.before,h.inside.trans step.forward⟩

theorem append (h : Shared cut addr l t c s xs) (spare : s.buffer.length < s.buffer.capacity)
    (fits : NativeVecPayBytes14.Fits x) (fresh : x.place ∉ xs.map (·.place))
    (live : x.place ∈ s.arena.kept) : Shared cut addr l t c (inPlace s x) (xs ++ [x]) := by
  obtain ⟨before,keeps⟩ := inPlace_prefix (x := x) h.before spare
  exact ⟨h.fits,NativeCoexist14.readable h.fits keeps h.receiver,inPlace_valid h.storage spare fits,
    distinct_append h.owns rfl fresh live,h.lower,before,h.inside⟩

theorem grow (h : Shared cut addr l t c s xs) (full : s.buffer.length = s.buffer.capacity)
    (fits : NativeVecPayBytes14.Fits x) (space : Space s) (fresh : x.place ∉ xs.map (·.place))
    (live : x.place ∈ s.arena.kept) : Shared cut addr l t c (relocated s xs x) (xs ++ [x]) := by
  obtain ⟨before,keeps⟩ := relocated_prefix (items := xs) (x := x) h.before h.inside
  refine ⟨h.fits,NativeCoexist14.readable h.fits keeps h.receiver,
    relocated_valid h.storage full fits space,distinct_append h.owns rfl fresh live,h.lower,before,?_⟩
  exact (h.inside.trans (grow_above s)).trans (Nat.le_add_right _ _)

def positioned (addr : Nat) (l : Layout) (s : State) (n : Nat) : State :=
  changed s (setPosition s.arena.u.bytes addr l n) s.arena.limit s.buffer

theorem move (h : Shared cut addr l t c s xs) {n : Nat} (inside : n ≤ c.entries.length) :
    Shared cut addr l t {c with pos := n} (positioned addr l s n) xs ∧
      ∀ p, NativeNormalize14.read (positioned addr l s n).arena.u.bytes s.arena.u.owners p =
        NativeNormalize14.read s.arena.u.bytes s.arena.u.owners p := by
  obtain ⟨v,reads⟩ := NativeJointItems14.cursor (view h) inside
  refine ⟨⟨v.bounds,v.receiver,?_,h.owns,h.lower,h.before,h.inside⟩,reads⟩
  have good := h.storage
  refine ⟨v.census,good.room,good.nonzero,good.aligned,good.size,good.endpoint,good.bounded,
    ?_,good.fitted,?_,good.apart⟩
  · change NativeVecPayBytes14.readItems _ s.buffer.data s.buffer.length = some xs
    rw [← NativeVecPayBytes14.readItems_length good.decoded]
    exact v.decoded
  · intro q low high
    change s.buffer.data+40*s.buffer.length ≤ q at low
    change q < s.buffer.data+40*s.buffer.capacity at high
    have after : cut ≤ s.buffer.data := by rcases h.before with empty | ok <;> omega
    exact (position_frame _ _ _ _ _ (.inr (h.fits.position.trans (by omega)))).trans
      (good.spare q low high)

end RegexRel.SourceMatch.Trust.NativeJointHeap14
