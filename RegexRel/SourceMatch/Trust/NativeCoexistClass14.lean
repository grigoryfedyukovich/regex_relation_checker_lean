module

public import RegexRel.SourceMatch.Trust.NativeCoexistPublish14
public import RegexRel.SourceMatch.Trust.NativeSnapshot14
public import RegexRel.SourceMatch.Trust.NativeClassCensus14

/-! At a returned class or the actual captured first refusal, the
caller supplies the same receiver byte prefix, plus the current
vector registry and frontier. The typed grammar cursor is separate. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClass14

open NativeCoexist14 (Keeps Lower)
open NativeCoexistFrames14 (lower_freed clear_keeps)
open NativeClassReplay14 (Caller Image)
open NativeClassEnd14 (ReturnedClass)
open NativeClassRefusalCapture14 (Observed Snapshot)
open NativeClassScan14 (InputCell)
open MirPaid14 (Meter)
open MirCursor14 (Cursor)
open RegexSourceLanguage (Policy)
open NativeDomainOwners14 (State)
open RustParserStream (Entry peek)

structure Cut (limit : Nat) (before after : State) (frontier : Nat) : Prop where
  bytes : Keeps limit before.bytes after.bytes
  owners : Lower limit after.owners
  enclosed : limit ≤ frontier

def Returned (limit : Nat) (before : State) : ReturnedClass → Prop
  | .error _ d => Cut limit before d.state d.limit
  | .ok _ _ d => Cut limit before d.out.state d.limit

structure Framed (limit : Nat) (before : State) (observed : Observed ReturnedClass) : Prop where
  returned : ∀ out, observed.receipt.output = .ok (some out) → Returned limit before out
  refused : ∀ snap, observed.live = some snap → Cut limit before snap.state snap.limit

theorem abort {limit cap f} {w : NativeClassStep14.Machine} {out}
    (lower : Lower limit w.heap.owners) (enclosed : limit ≤ w.limit)
    (ran : NativeClassAbort14.run cap f w = some out) :
    Cut limit w.heap out.state out.limit := by
  unfold NativeClassAbort14.run at ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨v,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases v with
  | shared => contradiction
  | owned p =>
    dsimp only at ran
    split at ran
    · contradiction
    · obtain ⟨r,reg,ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_,freed,same⟩ := Option.bind_eq_some_iff.mp ran
      cases same
      exact ⟨clear_keeps lower reg,lower_freed lower freed,enclosed⟩

theorem finished {limit meter c s start invert} {w : NativeClassWalk14.Returned} {result}
    (lower : Lower limit w.machine.heap.owners) (enclosed : limit ≤ w.machine.limit)
    (ran : (NativeClassEnd14.finish meter c s start invert w).output = .ok (some result)) :
    Returned limit w.machine.heap result := by
  unfold NativeClassEnd14.finish at ran
  cases edge : w.exit with
  | none => rw [edge] at ran; cases ran
  | some branch =>
    cases branch with
    | error diagnostic =>
      rw [edge] at ran
      obtain ⟨out,called,same⟩ := Option.map_eq_some_iff.mp (NativeCoexistUnion14.lift_output ran)
      cases same
      exact abort lower enclosed called
    | ok pair =>
      obtain ⟨last,stop⟩ := pair
      rw [edge] at ran
      obtain ⟨out,delivered,same⟩ := NativeClassOutcome14.normal ran
      cases same
      obtain ⟨bytes,owners,frontier⟩ := NativeCoexistPublish14.publication lower enclosed delivered
      exact ⟨bytes,owners,frontier⟩

theorem captured_finish {limit meter c s start invert} {w : NativeClassWalk14.Returned} {snap}
    (lower : Lower limit w.machine.heap.owners) (enclosed : limit ≤ w.machine.limit)
    (ran : (NativeClassRefusalCapture14.finish meter c s start invert w).live = some snap) :
    Cut limit w.machine.heap snap.state snap.limit := by
  unfold NativeClassRefusalCapture14.finish at ran
  split at ran
  · cases ran
  · cases ran
  · unfold NativeClassRefusalCapture14.bind at ran
    split at ran
    · obtain ⟨bytes,owners,frontier⟩ := NativeCoexistPublish14.captured lower enclosed ran
      exact ⟨bytes,owners,frontier⟩
    · cases ran
    · cases ran

theorem walk {raw manifest} {limit : Nat} {im : Image raw manifest}
    {meter addr receiver start fuel owner cell s invert} {c : Caller}
    (lower : Lower limit c.u.owners) (enclosed : limit ≤ c.limit) :
    Framed limit c.u (NativeSnapshot14.walk im meter addr receiver start fuel owner cell c s invert) := by
  constructor
  · intro result ran
    rw [NativeSnapshot14.walk_receipt,NativeClassParser14.walk] at ran
    obtain ⟨resultFrame,replayed,finishedRun⟩ := NativeClassOutcome14.normal ran
    have previous := NativeCoexistReplay14.replayed lower enclosed replayed
    have returned := finished previous.owners previous.enclosed finishedRun
    cases result <;>
      exact ⟨previous.bytes.trans returned.bytes,returned.owners,returned.enclosed⟩
  · intro snap ran
    let replay := NativeClassRefusalCapture14.replay im addr receiver start fuel owner cell meter c
    cases receipt : replay.receipt.output with
    | error halt =>
      have observed : replay.live = some snap := by
        simpa only [NativeSnapshot14.walk, ← show replay = NativeClassRefusalCapture14.replay im addr receiver start fuel owner cell meter c from rfl,
          NativeClassRefusalCapture14.bind, receipt] using ran
      obtain ⟨bytes,owners,frontier⟩ := NativeCoexistReplay14.observed lower enclosed observed
      exact ⟨bytes,owners,frontier⟩
    | ok output =>
      cases output with
      | none =>
        have absent : none = some snap := by
          simpa only [NativeSnapshot14.walk, ← show replay = NativeClassRefusalCapture14.replay im addr receiver start fuel owner cell meter c from rfl,
            NativeClassRefusalCapture14.bind, receipt] using ran
        cases absent
      | some out =>
        have captured : (NativeClassRefusalCapture14.finish meter c s start invert out).live = some snap := by
          simpa only [NativeSnapshot14.walk, ← show replay = NativeClassRefusalCapture14.replay im addr receiver start fuel owner cell meter c from rfl,
            NativeClassRefusalCapture14.bind, receipt] using ran
        have success : (NativeClassReplay14.execute im addr receiver start fuel owner false cell meter c).output =
            .ok (some out) := by
          rw [← NativeClassRefusalCapture14.replay_receipt]
          exact receipt
        have before := NativeCoexistReplay14.replayed lower enclosed success
        have frame := captured_finish before.owners before.enclosed captured
        exact ⟨before.bytes.trans frame.bytes,frame.owners,frame.enclosed⟩

theorem parser {raw manifest} {limit : Nat} {im : Image raw manifest}
    {meter addr receiver start owner cell s} {c : Caller}
    (lower : Lower limit c.u.owners) (enclosed : limit ≤ c.limit)
    (live : MirBorrow14.read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    (related : MirCursorModel14.Related s) (width : s.input.utf8ByteSize < 2^64)
    (position : s.pos = start+1) :
    Framed limit c.u (NativeClassRefusalCapture14.parser im meter addr receiver start owner cell c) := by
  have route := MirClassHead14.negate_exact im.parser im.sets.norm.classes.sh.esc.cls cell receiver s start
    live exclusive related width position
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · let head := MirClassCursor14.inspected cell
    have readHead : MirBorrow14.read head receiver = some s := (MirClassCursor14.read_inspected cell receiver).trans live
    have capture : NativeClassRefusalCapture14.parser im meter addr receiver start owner cell c =
        NativeSnapshot14.walk im meter addr receiver start (s.input.toList.length+1) owner head c s false := by
      simp [NativeClassRefusalCapture14.parser, NativeClassRefusalCapture14.bind, NativeClassRefusalCapture14.plain,
        head, live, route, inv, readHead, MirPaid14.lift, Journal.Receipt.pure, Journal.Receipt.prepend, NativeSnapshot14.walk]
    rw [capture]
    exact walk lower enclosed
  · let head := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have readHead : MirBorrow14.read head receiver = some after := MirClassItem14.read_final cell receiver s 2 (start+2) live
    have chosen : MirClassHead14.negate im.parser im.sets.norm.classes.sh.esc.cls cell receiver =
        some ⟨head,true⟩ := by
      rw [route]
      simp only [inv,ite_true]
      rfl
    have capture : NativeClassRefusalCapture14.parser im meter addr receiver start owner cell c =
        NativeSnapshot14.walk im meter addr receiver start (s.input.toList.length+1) owner head c after true := by
      simp [NativeClassRefusalCapture14.parser, NativeClassRefusalCapture14.bind, NativeClassRefusalCapture14.plain,
        live, chosen, readHead, MirPaid14.lift, Journal.Receipt.pure, Journal.Receipt.prepend, NativeSnapshot14.walk]
    rw [capture]
    exact walk lower enclosed

/-- This is a frame for the actual pinned atom run and its observer.
It can be paired with the existing exact census proofs at both outcomes. -/
theorem atom {raw manifest} {limit : Nat} {im : NativeAtomClass14.Image raw manifest}
    {m addr receiver owner cell s} {c : Caller}
    (lower : Lower limit c.u.owners) (enclosed : limit ≤ c.limit)
    (live : MirBorrow14.read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    (related : MirCursorModel14.Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[') :
    Framed limit c.u (NativeClassRefusalCapture14.atom im m addr receiver owner cell c) := by
  obtain ⟨route,after,_⟩ := NativeAtomClass14.routed im receiver cell s live exclusive related width atOpen bracket
  have framed := parser (im := im.cls.parser) (s := {s with pos := s.pos+1})
    (meter := m) (addr := addr) (owner := owner) lower enclosed after exclusive related width rfl
  simpa [NativeClassRefusalCapture14.atom,route,NativeClassRefusalCapture14.bind,
    NativeClassRefusalCapture14.plain,MirPaid14.lift,Journal.Receipt.pure,Journal.Receipt.prepend] using framed

end RegexRel.SourceMatch.Trust.NativeCoexistClass14
