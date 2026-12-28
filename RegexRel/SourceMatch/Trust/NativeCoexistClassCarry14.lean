module

public import RegexRel.SourceMatch.Trust.NativeCoexistClassPublishSuffix14
public import RegexRel.SourceMatch.Trust.NativeCoexistClassAdapter14

/-! A completed class call can extend an arena that already contains
expression payloads and their owners. The returned set owner lies in
the suffix. Reading the physical cursor at the typed stop preserves the
existing expression records and the new result. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClassCarry14

open NativeCoexist14 (Keeps)
open NativeCoexistClassSuffix14 (Owner)
open NativeClassReplay14 (Caller Image Ready)
open NativeClassScan14 (InputCell)
open NativeVecPayStore14 (State Carries withArena)
open NativeCoexistClassFacts14 (expression)
open NativeJointCursor14 (Active advance_active reattach replace receiver)
open NativeRepeatReturn14 (Expr)
open MirCursor14 (Cursor)
open MirBorrow14 (read Ref)
open MirCursorModel14 (Related)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset)

def callerArena (c : Caller) : NativeParserStore14.Arena := ⟨c.u,c.kept,c.limit⟩

private theorem high {raw manifest} {im : Image raw manifest} {a r start fuel owner seen cell m c out}
    (ready : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (ran : (NativeClassReplay14.execute im a r start fuel owner seen cell m c).output = .ok (some out))
    (active : Owner c.limit out.machine.heap.owners out.machine.owner) :
    NativeJointPrefix14.High c.limit out.machine.heap.owners := by
  have after := NativeClassCensusReplay14.ran_exact exactly ran
  intro p region header reg
  obtain ⟨slot,located,_⟩ := NativeHeapGuard14.locate_registered reg
  obtain ⟨known,same⟩ := NativeLoan14.locate_sound located
  have member : p ∈ out.machine.owner :: c.kept := same ▸ after.slot known
  rcases List.mem_cons.mp member with atAccumulator | retained
  · subst p
    exact active.payload region reg
  · obtain ⟨old,_,oldReg,_⟩ := ready.heap.live p retained
    have below := (ready.fence.bounds p retained old oldReg).1
    omega

private theorem walk {raw manifest} {im : Image raw manifest} {m addr r start owner cell s invert last stop d}
    {c : Caller} (ready : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (slots : NativeClassTail14.vacant c) (live : read cell r = some s)
    (exclusive : r.loan.kind = .exclusive) (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeClassParser14.walk im m addr r start (s.input.toList.length+1) owner cell c s invert).output =
      .ok (some (.ok last stop d))) :
    Keeps c.limit c.u.bytes d.out.state.bytes ∧ Owner c.limit d.out.state.owners d.result := by
  unfold NativeClassParser14.walk at ran
  obtain ⟨out,executed,finished⟩ := NativeClassOutcome14.normal ran
  have room := NativeClassReserve14.sufficient im addr r start _ owner false cell c space
  have fits := NativeClassReserve14.fit im addr r start _ owner false cell c room
  obtain ⟨edge,⟨v,history⟩,_⟩ := NativeClassExit14.returned im addr r start _ owner false cell m c ready fits executed
  have prior := NativeCoexistClassSeries14.replayed ready (Nat.le_refl _) fits executed
  unfold NativeClassEnd14.finish at finished
  cases terminal : out.exit with
  | none => rw [terminal] at finished; cases finished
  | some branch =>
    rw [terminal] at finished
    cases branch with
    | error fault =>
      cases ran : NativeClassAbort14.run c.cap c.f out.machine <;> rw [ran] at finished <;> cases finished
    | ok pair =>
      obtain ⟨last',stop'⟩ := pair
      obtain ⟨actual,ran,same⟩ := NativeClassOutcome14.normal finished
      cases same
      obtain ⟨closing,bound,_,_⟩ := NativeClassSpan14.closing im.parser im.sets.norm.classes.sh.esc.cls
        im.esc live exclusive related width (edge.symm.trans terminal)
      have locals := NativeClassTail14.locals_ready im addr r start _ owner false cell m c ready fits slots executed
      have enough := NativeClassReserve14.publication im addr r start _ owner false cell m c ready room
        executed history.valid.read s.config.alphabet (!invert)
      obtain ⟨frame,owner⟩ := NativeCoexistClassPublishSuffix14.completed history
        (high ready exactly executed prior.owner) prior.owner prior.enclosed locals (closing.trans_lt bound) enough ran
      exact ⟨prior.bytes.trans frame,owner⟩

private theorem parser {raw manifest} {im : Image raw manifest} {m addr r start owner cell s last stop d}
    {c : Caller} (ready : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (slots : NativeClassTail14.vacant c) (live : read cell r = some s)
    (exclusive : r.loan.kind = .exclusive) (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    (position : s.pos = start+1)
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeClassParser14.run im m addr r start owner cell c).output = .ok (some (.ok last stop d))) :
    Keeps c.limit c.u.bytes d.out.state.bytes ∧ Owner c.limit d.out.state.owners d.result := by
  rw [NativeClassParser14.run,live,MirPaid14.lift_some,MirClassHead14.negate_exact im.parser
    im.sets.norm.classes.sh.esc.cls cell r s start live exclusive related width position,
    MirPaid14.lift_some] at ran
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · have rd := (MirClassCursor14.read_inspected cell r).trans live
    simp only [inv,Bool.false_eq_true,ite_false,MirPaid14.lift_some,rd] at ran
    exact walk ready exactly slots rd exclusive related width space ran
  · let next := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have rd : read next r = some after := MirClassItem14.read_final cell r s 2 (start+2) live
    simp only [inv,ite_true] at ran
    change (MirPaid14.bind (MirPaid14.lift (read next r)) _).output = _ at ran
    rw [rd,MirPaid14.lift_some] at ran
    exact walk (s := after) ready exactly slots rd exclusive related width space ran

theorem carried {raw manifest} {im : NativeAtomClass14.Image raw manifest} {m addr r owner cell s last stop d}
    {c : Caller} (ready : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (slots : NativeClassTail14.vacant c) (live : read cell r = some s)
    (exclusive : r.loan.kind = .exclusive) (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m addr r owner cell c).output = .ok (some (.ok last stop d))) :
    Carries (callerArena c) (NativeRepeatClass14.hold (callerArena c) d) := by
  have facts := (NativeCoexistClassFacts14.from_atom
    ready exactly slots live exclusive related width atOpen bracket space ran).1
  obtain ⟨dispatch,after,_⟩ := NativeAtomClass14.routed im r cell s live exclusive related width atOpen bracket
  rw [NativeAtomClass14.run,dispatch,MirPaid14.lift_some,NativeClassPinned14.run] at ran
  obtain ⟨bytes,fresh⟩ := parser (s := {s with pos := s.pos+1})
    ready exactly slots after exclusive related width rfl space ran
  have forward : c.limit ≤ d.limit := fresh.header.trans (by have := facts.address; omega)
  refine ⟨facts.arena,forward,bytes,?_,?_⟩
  · intro p member
    exact List.mem_cons_of_mem _ member
  · intro p member region reg
    rcases List.mem_cons.mp member with result | old
    · subst p
      exact .inr (fun q hit => Nat.le_of_not_gt fun below => fresh.outside reg below hit)
    · have slot := facts.restored.loans.slots p old
      have kept := (NativeHeapGuard14.registered_frame slot).symm.trans reg
      exact .inl ⟨old,kept⟩

/-- The class hands off a fresh, encodable expression and an active
byte-backed receiver at the actual returned scalar index. -/
theorem active {raw manifest} {im : NativeAtomClass14.Image raw manifest} {m addr r owner cell s last stop d}
    {c : Caller} {storage : State} {xs : List Expr} {loans gen}
    (same : callerArena c = storage.arena)
    (active : Active storage xs {s with pos := s.pos+1} loans gen)
    (ready : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (slots : NativeClassTail14.vacant c) (live : read cell r = some s)
    (exclusive : r.loan.kind = .exclusive)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (budget : c.u.owners.nextId+1+5*(s.input.toList.length+1)+2 < 2^64)
    (ran : (NativeAtomClass14.run im m addr r owner cell c).output = .ok (some (.ok last stop d))) :
    let arena := NativeRepeatClass14.hold storage.arena d
    let held := withArena storage arena
    let bumps := stop-(s.pos+1)
    ∃ rest,
      Carries storage.arena arena ∧
      NativeVecPayBytes14.Fits (expression s stop d) ∧
      (expression s stop d).place ∉ xs.map (·.place) ∧
      (expression s stop d).place ∈ arena.kept ∧
      read last r = some {s with pos := stop} ∧
      NativeCoexistCursor14.advance NativeReceiverInit14.base NativeReceiverInitRoot14.parent
        bumps (receiver held loans) = some rest ∧
      Active (replace held rest) xs {s with pos := stop} rest.loans (gen+bumps) := by
  have related : Related s := active.ready.readable.stable.stream
  have width : s.input.utf8ByteSize < 2^64 := active.ready.readable.stable.width
  have carries := carried ready exactly slots live exclusive related width atOpen bracket space ran
  rw [same] at carries
  exact active_from same carries active ready exactly slots live exclusive atOpen bracket space budget ran

end RegexRel.SourceMatch.Trust.NativeCoexistClassCarry14
