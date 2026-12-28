module

public import RegexRel.SourceMatch.Trust.NativeReceiverBytesLayout14
public import RegexRel.SourceMatch.Trust.NativeCursorRun14
public import RegexRel.SourceMatch.Trust.NativeRepeatReturnCursor14

/-! The receiver loan carries the layout, and reads are taken from its
byte heap. A short shared child supplies the actual peek; the parent writes
only the position field after that child is released. The same operation
supplies the lookahead callback for the captured repetition continuation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeReceiverBytes14

open NativeReceiverBytesLayout14
open NativeLoan14 (Allocation Memory Pointer locateLoan locateLoan_sound issue push
  reborrowShared release store store_elsewhere PreservesElsewhere project projectRef)
open MirCursor14 (Cursor)
open MirIntervalBytes14 (Heap)
open RustParserStream (Entry peek)
open RegexSourceLanguage (Policy)

structure State where
  bytes : Heap
  loans : Memory Layout

structure Ready (m : State) (address : Nat) (parent : Pointer)
    (a : Allocation Layout) (l : Layout) (t : Targets) (s : Cursor Policy) : Prop where
  live : locateLoan m.loans address parent = some a
  payload : a.payload = some l
  exclusive : parent.loan.kind = .exclusive
  readable : Readable m.bytes address l t s

def sharedPeek (m : State) (address : Nat) (child : Pointer) : Option (Option Entry) := do
  guard (child.loan.kind = .shared)
  let l ← NativeLoan14.read m.loans address child
  readPeek m.bytes l address

def inspect (m : State) (address : Nat) (parent : Pointer) : Option (State × Option Entry) := do
  guard (parent.loan.kind = .exclusive)
  let (child, locked) ← reborrowShared m.loans address parent
  let item ← sharedPeek {m with loans := locked} address child
  let resumed ← release locked address child
  return ({m with loans := resumed}, item)

def inspectedAllocation (a : Allocation Layout) : Allocation Layout :=
  {a with nextLoan := a.nextLoan+1}

def installed (m : State) (address : Nat) (a : Allocation Layout) : State :=
  {m with loans := store m.loans address (some a)}

def inspected (m : State) (address : Nat) (a : Allocation Layout) : State :=
  installed m address (inspectedAllocation a)

theorem inspect_child {m address parent a l t s} (h : Ready m address parent a l t s) :
    reborrowShared m.loans address parent =
      some (issue address a .shared, store m.loans address (some (push a .shared))) ∧
    sharedPeek (installed m address (push a .shared)) address (issue address a .shared) =
      some (peek s.input s.pos) ∧
    locateLoan (installed m address (push a .shared)).loans address parent = none ∧
    (∀ value, NativeLoan14.write (installed m address (push a .shared)).loans address
      (issue address a .shared) value = none) ∧
    release (installed m address (push a .shared)).loans address (issue address a .shared) =
      some (inspected m address a).loans ∧
    locateLoan (inspected m address a).loans address (issue address a .shared) = none := by
  obtain ⟨_,matching,head⟩ := locateLoan_sound h.live
  have mismatch : (⟨a.nextLoan,.shared⟩ : MirBorrow14.Loan) ≠ parent.loan := by
    intro same
    have kinds := congrArg MirBorrow14.Loan.kind same
    simp [h.exclusive] at kinds
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [reborrowShared,h.live,h.payload]
  · simp [sharedPeek,installed,NativeLoan14.read,locateLoan,NativeLoan14.locate,
      NativeLoan14.place,issue,push,h.payload,peek_exact h.readable]
  · simp [installed,locateLoan,NativeLoan14.locate,NativeLoan14.place,
      ← matching,push,mismatch]
  · intro value
    simp [NativeLoan14.write,issue]
  · simp [release,installed,inspected,inspectedAllocation,locateLoan,NativeLoan14.locate,
      NativeLoan14.place,issue,push,NativeLoan14.store_overwrite]
  · simp [installed,inspected,inspectedAllocation,locateLoan,NativeLoan14.locate,
      NativeLoan14.place,issue,head,Ne.symm mismatch]

theorem inspected_ready {m address parent a l t s} (h : Ready m address parent a l t s) :
    Ready (inspected m address a) address parent (inspectedAllocation a) l t s := by
  obtain ⟨_,matching,head⟩ := locateLoan_sound h.live
  exact ⟨by simp [inspected,installed,inspectedAllocation,locateLoan,NativeLoan14.locate,
    NativeLoan14.place,← matching,head],h.payload,h.exclusive,h.readable⟩

theorem inspect_exact {m address parent a l t s} (h : Ready m address parent a l t s) :
    inspect m address parent = some (inspected m address a, peek s.input s.pos) := by
  obtain ⟨borrowed, observed, _, _, released, _⟩ := inspect_child h
  unfold inspect
  simp only [h.exclusive,guard,ite_true,pure,Option.bind_some,Bind.bind,borrowed]
  change (do
    let item ← sharedPeek (installed m address (push a .shared)) address (issue address a .shared)
    let next ← release (installed m address (push a .shared)).loans address (issue address a .shared)
    return ({m with loans := next},item)) = _
  rw [observed]
  change ((release (installed m address (push a .shared)).loans address
    (issue address a .shared)).bind (fun next => some ({m with loans := next},peek s.input s.pos))) = _
  rw [released]
  rfl

/-- Both the initialized receiver and the active exclusive loan are
checked before the sole byte write. The old index is loaded in bb3. -/
def increment (m : State) (address : Nat) (parent : Pointer) : Option State := do
  let l ← NativeLoan14.read m.loans address parent
  let n ← readWord m.bytes (address+l.position)
  guard (n+1 < 2^64 ∧ address+l.position+8 ≤ 2^64)
  let out ← NativeLoan14.write m.loans address parent l
  return ⟨setPosition m.bytes address l (n+1), out⟩

structure Result where
  state : State
  item : Option Entry
  blocks : List Nat

def bump (m : State) (address : Nat) (parent : Pointer) : Option Result := do
  let (resumed,item) ← inspect m address parent
  match item with
  | none => return ⟨resumed,none,[0,1,2,5]⟩
  | some e =>
    let written ← increment resumed address parent
    return ⟨written,some e,[0,1,2,3,4,5]⟩

def afterBump (m : State) (address : Nat) (a : Allocation Layout) (l : Layout)
    (s : Cursor Policy) : State :=
  if (peek s.input s.pos).isSome then
    {inspected m address a with bytes := setPosition m.bytes address l (s.pos+1)}
  else inspected m address a

theorem increment_exact {m address parent a l t s} (h : Ready m address parent a l t s)
    (inside : s.pos < s.entries.length) :
    increment m address parent = some {m with bytes := setPosition m.bytes address l (s.pos+1)} := by
  have fit : s.pos+1 < 2^64 := Nat.lt_of_le_of_lt inside h.readable.stable.charsLength.fits
  have found := (locateLoan_sound h.live).1
  have writeBack : store m.loans address (some {a with payload := some l}) = m.loans := by
    rw [← h.payload, show {a with payload := a.payload} = a by cases a; rfl]
    generalize heq : m.loans = loans at found ⊢
    cases loans with
    | mk next slots =>
      simp only [NativeLoan14.store]
      congr
      funext j
      by_cases same : j = address
      · subst j
        exact ite_eq_left rfl |>.trans found.symm
      · exact ite_eq_right same
  have safe : s.pos+1 < 18446744073709551616 ∧ address+l.position ≤ 18446744073709551608 :=
    ⟨fit,by have := h.readable.bound; omega⟩
  simp [increment,NativeLoan14.read,NativeLoan14.write,h.live,h.payload,h.exclusive,
    h.readable.position,safe,writeBack,guard]

theorem peek_entries {h base l t s} (ok : Readable h base l t s) :
    s.entries[s.pos]? = peek s.input s.pos := by
  rw [show s.entries = RustParserStream.charIndices s.input from ok.stable.stream]
  rfl

theorem bump_exact {m address parent a l t s} (h : Ready m address parent a l t s) :
    bump m address parent = some ⟨afterBump m address a l s,
      (RustParserStream.bump s.input s.pos).1,MirCursorModel14.trace s⟩ := by
  cases got : peek s.input s.pos with
  | none => simp [bump,inspect_exact h,got,afterBump,RustParserStream.bump,MirCursorModel14.trace]
  | some e =>
    have inside := (List.getElem?_eq_some_iff.mp ((peek_entries h.readable).trans got)).1
    have step := increment_exact (inspected_ready h) inside
    simp [bump,inspect_exact h,got,afterBump,RustParserStream.bump,MirCursorModel14.trace,step]
    rfl

theorem bump_ready {m address parent a l t s} (h : Ready m address parent a l t s) :
    Ready (afterBump m address a l s) address parent (inspectedAllocation a) l t
      (MirCursorModel14.advance s) := by
  have ready := inspected_ready h
  cases got : peek s.input s.pos with
  | none => simpa [afterBump,got,MirCursorModel14.advance,RustParserStream.bump] using ready
  | some e =>
    have inside := (List.getElem?_eq_some_iff.mp ((peek_entries h.readable).trans got)).1
    simpa [afterBump,got,MirCursorModel14.advance,RustParserStream.bump] using
      show Ready {inspected m address a with bytes := setPosition m.bytes address l (s.pos+1)}
        address parent (inspectedAllocation a) l t {s with pos := s.pos+1} from
        ⟨ready.live,ready.payload,ready.exclusive,h.readable.update inside⟩

theorem bump_frame {m address a l s} :
    (afterBump m address a l s).loans.nextId = m.loans.nextId ∧
    PreservesElsewhere m.loans (afterBump m address a l s).loans address ∧
    ∀ q, q < address+l.position ∨ address+l.position+8 ≤ q →
      (afterBump m address a l s).bytes q = m.bytes q := by
  unfold afterBump
  split
  · exact ⟨rfl, fun q away => store_elsewhere _ _ q _ away, position_frame _ _ _ _⟩
  · exact ⟨rfl,fun q away => store_elsewhere _ _ q _ away,fun _ _ => rfl⟩

def typed (a : Allocation Layout) (s : Cursor Policy) : Allocation (Cursor Policy) :=
  ⟨a.id,a.epoch,a.nextLoan,some s,a.stack⟩

theorem typed_live {address parent a s} {model : Memory (Cursor Policy)}
    (sim : locateLoan model address parent = some (typed a s)) :
    MirBorrow14.read (project (typed a s)) (projectRef parent) = some s := by
  obtain ⟨found,same,_⟩ := locateLoan_sound sim
  have addr : parent.place.address = address := (congrArg NativeLoan14.Place.address same).symm
  rw [← NativeLoan14.read_refines model address parent (typed a s) found addr]
  simp [NativeLoan14.read,sim,typed]

theorem bump_refines {m address parent a l t s} (h : Ready m address parent a l t s)
    {model : Memory (Cursor Policy)}
    (sim : locateLoan model address parent = some (typed a s)) :
    NativeParserLoan14.bump model address parent =
      some ⟨store model address (some
        (typed (inspectedAllocation a) (MirCursorModel14.advance s))),
        (RustParserStream.bump s.input s.pos).1,MirCursorModel14.trace s⟩ := by
  rw [NativeParserLoan14.bump_exact sim rfl h.exclusive,peek_entries h.readable]
  cases got : peek s.input s.pos with
  | none => simp [typed,inspectedAllocation,got,MirCursorModel14.advance,
      RustParserStream.bump,MirCursorModel14.trace]
  | some e =>
    have inside := (List.getElem?_eq_some_iff.mp ((peek_entries h.readable).trans got)).1
    have fit : s.pos+1 < 2^64 := Nat.lt_of_le_of_lt inside h.readable.stable.charsLength.fits
    have safe : s.pos < 18446744073709551615 := by omega
    simp [typed,inspectedAllocation,got,safe,MirCursorModel14.advance,
      RustParserStream.bump,MirCursorModel14.trace]

theorem bound_bump {m address parent a l t s} (h : Ready m address parent a l t s)
    (im : MirCursorAdmission14.Image rows) :
    MirCursorAdmission14.BoundTemplate rows MirCursorAdmission14.bump ∧
    MirCursorAdmission14.BoundTemplate rows MirCursorAdmission14.peek ∧
    bump m address parent = some ⟨afterBump m address a l s,
      (RustParserStream.bump s.input s.pos).1,MirCursorModel14.trace s⟩ ∧
    Ready (afterBump m address a l s) address parent (inspectedAllocation a) l t
      (MirCursorModel14.advance s) :=
  ⟨im.bound _ (by simp [MirCursorAdmission14.templates]),
    im.bound _ (by simp [MirCursorAdmission14.templates]),bump_exact h,bump_ready h⟩

def repeatPeek : NativeRepeatReturn14.Peek State Pointer := fun m r => do
  let (out,item) ← inspect m r.place.address r
  return (out, NativeRepeatReturnCursor14.project item)

theorem repeat_peek_refines {m address parent a l t s} (h : Ready m address parent a l t s)
    (model : Memory (Cursor Policy))
    (sim : locateLoan model address parent = some (typed a s)) :
    (repeatPeek m parent).map Prod.snd =
      (NativeRepeatReturnCursor14.peek (project (typed a s), ()) (projectRef parent)).map Prod.snd := by
  have addr : address = parent.place.address :=
    congrArg NativeLoan14.Place.address (locateLoan_sound h.live).2.1
  simp [repeatPeek,← addr,inspect_exact h,
    NativeRepeatReturnCursor14.peek_exact _ _ _ () (typed_live sim) h.exclusive h.readable.stable.stream]

theorem repeat_return {m address parent a l t s} (h : Ready m address parent a l t s)
    (im : NativeRepeatReturn14.Image rows) {cap f stack}
    {x : NativeRepeatReturn14.Expr}
    (frame : NativeRepeatReturn14.Ready (err := err) cap f stack parent (.ok x)) :
    im.resume cap f stack m repeatPeek =
      some (NativeRepeatReturn14.onLook f stack x (inspected m address a)
        (NativeRepeatReturnCursor14.project (peek s.input s.pos))) ∧
    Ready (inspected m address a) address parent (inspectedAllocation a) l t s ∧
    (∀ q, (∀ j, ∀ (_mem : j ∈ NativeRepeatReturn14.changedLocals), q ≠ f.base+j) →
      (NativeRepeatReturn14.onLook f stack x (inspected m address a)
        (NativeRepeatReturnCursor14.project (peek s.input s.pos))).stack q = stack q) := by
  have addr : address = parent.place.address :=
    congrArg NativeLoan14.Place.address (locateLoan_sound h.live).2.1
  have got : repeatPeek m parent = some (inspected m address a,
      NativeRepeatReturnCursor14.project (peek s.input s.pos)) := by
    simp [repeatPeek,← addr,inspect_exact h]
  exact ⟨NativeRepeatReturn14.returned frame _ _ repeatPeek _ got,inspected_ready h,
    fun q away => NativeRepeatReturn14.onLook_frame f stack x _ _ q away⟩

end RegexRel.SourceMatch.Trust.NativeReceiverBytes14
