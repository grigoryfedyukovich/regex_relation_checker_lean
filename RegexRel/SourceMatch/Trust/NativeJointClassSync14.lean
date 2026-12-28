module

public import RegexRel.SourceMatch.Trust.NativeCoexistClassCarry14
public import RegexRel.SourceMatch.Trust.NativeJointPush14
public import RegexRel.SourceMatch.Trust.NativeConcatClassTrace14

/-! Synchronize the physical receiver from the class return that reached
the repetition continuation. Both the next payload and the saved parts
then point at the same updated arena. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointClassSync14

open NativeJointCursor14 (receiver replace Active)
open NativeJointStart14 (encoding)
open NativeReceiverInit14 (base)
open NativeReceiverInitRoot14 (parent)
open NativeVecPayStore14 (State withArena)
open NativeConcatFrame14 (EntryState Next childBase)
open NativeParserStore14 (Arena)
open NativeRepeatClass14 (span rawRun hold)
open NativeRepeatReturn14 (Expr)
open NativeParserSite14 (Image)
open MirPaid14 (Meter)
open MatchRelB2MirEndpoint (Address)
open MirCursor14 (Cursor)
open MirBorrow14 (read)
open RustParserStream (peek Entry)
open RegexSourceLanguage (Policy)

abbrev Loans := NativeLoan14.Memory NativeReceiverBytesLayout14.Layout

structure Joint where
  next : Next Arena
  storage : State
  loans : Loans

def resumeAt (s : State) (next : Next Arena) (rest : NativeReceiverBytes14.State) : Joint :=
  let t := replace (withArena s next.state.2) rest
  ⟨{next with state := (next.state.1,t.arena)},t,rest.loans⟩

def sync (e : EntryState) (s : State) (loans : Loans) (next : Next Arena) : Option Joint := do
  let held := withArena s next.state.2
  let first ← NativeReceiverBytesLayout14.readWord held.arena.u.bytes (base+encoding.position)
  let last ← read next.state.1 e.receiver
  guard (first ≤ last.pos)
  let rest ← NativeCoexistCursor14.advance base parent (last.pos-first) (receiver held loans)
  return resumeAt s next rest

structure Synced (b cap : Nat) (e : EntryState) (s : State) (xs : List Expr)
    (c : Cursor Policy) (gen stop : Nat) (x : Expr) (j : Joint) : Prop where
  active : Active j.storage xs {c with pos := stop} j.loans (gen+(stop-(c.pos+1)))
  heap : j.next.state.2 = j.storage.arena
  parts : j.storage.buffer = s.buffer
  readback : read j.next.state.1 e.receiver = some {c with pos := stop}
  fitted : NativeVecPayBytes14.Fits x
  fresh : x.place ∉ xs.map (·.place)
  resident : x.place ∈ j.storage.arena.kept
  bound : j.storage.arena.limit ≤ NativeClassReserve14.quick s.arena.limit (c.input.toList.length+1)
  plain : NativeConcatApply14.bare {c with pos := stop} →
    j.next.block = 59 ∧ j.next.stack b = .initialized (.result (.ok x))
  outside : NativeParserResume14.Outside b cap e.stack j.next.stack

variable (im : Image raw manifest) (m : Meter) (addr : Address) (owner : Nat)
  {b cap : Nat} {e : EntryState} {s : State} {xs : List Expr} {c : Cursor Policy}
  {loans : Loans} {gen : Nat}

set_option maxHeartbeats 900000 in
theorem returned_reads {last stop d}
    (room : NativeParserFrame14.classRoom b cap)
    (free : NativeParserFrame14.VacantAbove b cap e.stack)
    (active : Active s xs {c with pos := c.pos+1} loans gen)
    (live : read e.cell e.receiver = some c) (exclusive : e.receiver.loan.kind = .exclusive)
    {tok : Entry} (atOpen : peek c.input c.pos = some tok) (bracket : tok.character = '[')
    (space : NativeClassReserve14.quick s.arena.limit (c.input.toList.length+1) < 2^63)
    (budget : s.arena.u.owners.nextId+1+5*(c.input.toList.length+1)+2 < 2^64)
    (ran : (rawRun im b cap s.arena m addr owner e.stack e.receiver e.cell c).output =
      .ok (some (.ok last stop d))) :
    ∃ next j, NativeRepeatClass14.finish im b cap s.arena
        (NativeRepeatClass14.entered b e.stack e.receiver e.cell c) (.ok last stop d) =
          some (.normal next) ∧
      sync e s loans next = some j ∧
      Synced b cap e s xs c gen stop (span c stop d) j ∧
      (∀ p, j.storage.arena.u.read p = d.out.state.read p) ∧ j.storage.arena.u.owners = d.out.state.owners := by
  have valid := active.shared.storage.census
  have related : MirCursorModel14.Related c := active.ready.readable.stable.stream
  have width : c.input.utf8ByteSize < 2^64 := active.ready.readable.stable.width
  obtain ⟨ready,slots⟩ := NativeParserStore14.class_ready e.stack e.receiver
    (NativeRepeatClass14.lo c) room valid
  obtain ⟨rest,carried,fitted,fresh,resident,readLast,bumped,active'⟩ :=
    NativeCoexistClassCarry14.active (im := im.atom.parser) (m := m) (addr := addr)
      (owner := owner) (s := c) (last := last) (d := d) (stop := stop)
      (c := NativeRepeatClass14.caller b cap s.arena e.stack e.receiver c)
      rfl active ready valid.exact slots live exclusive atOpen bracket space budget ran
  obtain ⟨done,_,finished,exit,_⟩ := NativeRepeatClassExit14.finish_eq im m addr owner
    room free valid live exclusive related width atOpen bracket space ran
  cases done with
  | diagnostic => contradiction
  | normal next =>
    obtain ⟨⟨t,out,_,same,checkpoint,state,typed,_,away⟩,small⟩ := exit
    cases same
    have arena : next.state.2 = hold s.arena d := congrArg Prod.snd state
    let held := withArena s (hold s.arena d)
    have saved := NativeJointHeap14.extend active.shared carried
    have position : NativeReceiverBytesLayout14.readWord held.arena.u.bytes
        (base+encoding.position) = some (c.pos+1) := saved.receiver.position
    have progress : c.pos+1 ≤ stop := by
      by_contra bad
      have diff : stop-(c.pos+1) = 0 := by omega
      rw [diff] at bumped
      change some _ = some rest at bumped
      cases bumped
      have eq := Option.some.inj (position.symm.trans active'.ready.readable.position)
      exact bad (le_of_eq eq)
    refine ⟨next,resumeAt s next rest,finished,?_,?_,?_,?_⟩
    · unfold sync
      simp only [arena,typed,position,held,guard,progress,↓reduceIte,Bind.bind,Option.bind,
        Pure.pure,bumped]
    · refine ⟨?_,rfl,rfl,typed,fitted,fresh,?_,?_,?_,away⟩
      · unfold resumeAt
        simp only [arena]
        exact active'
      · change (span c stop d).place ∈ next.state.2.kept
        rw [arena]
        exact resident
      · change next.state.2.limit ≤ _
        rw [arena]
        exact small
      · intro bare
        have result := NativeRepeatReturn14.onLook_plain (NativeParserFrame14.repeatFrame b) t
          (span c stop d) (MirClassCursor14.inspected last,hold s.arena d)
          (NativeRepeatReturnCursor14.project (peek c.input stop)) bare
        change next.block = 59 ∧ next.stack b = _
        rw [checkpoint]
        exact ⟨result.1,result.2.1⟩

    · intro p
      have facts := NativeCoexistClassFacts14.from_atom (im := im.atom.parser) (m := m) (addr := addr)
        (owner := owner) (s := c) (last := last) (d := d) (stop := stop)
        (c := NativeRepeatClass14.caller b cap s.arena e.stack e.receiver c)
        ready valid.exact slots live exclusive related width atOpen bracket space ran
      have enough : c.pos+1 + (stop-(c.pos+1)) ≤ c.entries.length := by
        rw [Nat.add_sub_of_le progress]
        exact facts.1.bounded
      obtain ⟨other,advanced,_,reads⟩ := NativeJointCursor14.advance_active
        (NativeJointCursor14.reattach active saved) (stop-(c.pos+1)) enough
      have eq : other = rest := Option.some.inj (advanced.symm.trans bumped)
      subst other
      unfold resumeAt
      simp only [arena]
      rw [NativeDomainOwners14.State.read_words,NativeDomainOwners14.State.read_words]
      exact congrArg (Option.map (List.map MirNormalization14.project)) (reads p)
    · change next.state.2.u.owners = d.out.state.owners
      rw [arena]
      rfl

theorem returned {last stop d}
    (room : NativeParserFrame14.classRoom b cap)
    (free : NativeParserFrame14.VacantAbove b cap e.stack)
    (active : Active s xs {c with pos := c.pos+1} loans gen)
    (live : read e.cell e.receiver = some c) (exclusive : e.receiver.loan.kind = .exclusive)
    {tok : Entry} (atOpen : peek c.input c.pos = some tok) (bracket : tok.character = '[')
    (space : NativeClassReserve14.quick s.arena.limit (c.input.toList.length+1) < 2^63)
    (budget : s.arena.u.owners.nextId+1+5*(c.input.toList.length+1)+2 < 2^64)
    (ran : (rawRun im b cap s.arena m addr owner e.stack e.receiver e.cell c).output =
      .ok (some (.ok last stop d))) :
    ∃ next j, NativeRepeatClass14.finish im b cap s.arena
        (NativeRepeatClass14.entered b e.stack e.receiver e.cell c) (.ok last stop d) =
          some (.normal next) ∧
      sync e s loans next = some j ∧
      Synced b cap e s xs c gen stop (span c stop d) j := by
  obtain ⟨next,j,done,ran',linked,_⟩ := returned_reads im m addr owner room free active live
    exclusive atOpen bracket space budget ran
  exact ⟨next,j,done,ran',linked⟩

end RegexRel.SourceMatch.Trust.NativeJointClassSync14
