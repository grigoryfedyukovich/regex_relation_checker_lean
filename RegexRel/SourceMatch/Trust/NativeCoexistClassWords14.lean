module

public import RegexRel.SourceMatch.Trust.NativeCoexistClassFacts14

/-! The returned class owner fits the five words of an expression slot.
The identity bound comes from the input counter and the reached member
count. Each growth epoch increases the reserved capacity. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClassWords14

open NativeDomainOwners14 (State)
open NativeClassReplay14 (Caller Image Ready)
open NativeClassScan14 (InputCell)
open NativeClassGates14 (index)
open NativeCoexistUnion14 (lift_output charged)
open MirCursor14 (Cursor)
open MirBorrow14 (read Ref)
open MirCursorModel14 (Related)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek)

private theorem reserved_counter {s t p after}
    (ran : NativeDomainOwners14.reserve s t = some (p,after)) :
    after.owners.nextId = s.owners.nextId+1 := by
  unfold NativeDomainOwners14.reserve at ran
  split at ran
  · contradiction
  · simp only [Pure.pure,Bind.bind] at ran
    obtain ⟨⟨_,_⟩,allocated,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact (NativeLoan14.allocate_spec allocated).2.2.2.1

private theorem copied_counter {s mode index after p}
    (ran : NativeAlphabetCost14.copy s mode index = some (after,p)) :
    after.owners.nextId = s.owners.nextId+1 := by
  unfold NativeAlphabetCost14.copy at ran
  obtain ⟨⟨_,_⟩,reserved,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp ran
  have count := reserved_counter reserved
  cases same
  exact count

private theorem normalized_counter {s src mode index after p}
    (ran : NativeAlphabetCost14.finish s src mode index = some (after,p)) :
    after.owners.nextId = s.owners.nextId+1 := by
  unfold NativeAlphabetCost14.finish at ran
  obtain ⟨⟨_,_⟩,reserved,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_⟩,built,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,freed⟩ := NativeNormalize14.run_spec built
  exact (NativeLoan14.free_spec freed).2.2.1.trans (reserved_counter reserved)

private theorem cost_counter {m cursor raw} {s : State} {mode index dest}
    (ran : (NativeAlphabetCost14.run m cursor raw s mode index).journal.output = .ok (some dest)) :
    (NativeAlphabetCost14.run m cursor raw s mode index).state.owners.nextId = s.owners.nextId+2 := by
  by_cases short : m.bytes < 8*(raw+NativeDotDomain14.capacity mode)
  · simp [NativeAlphabetCost14.run,short,NativeAlphabetCost14.stopped] at ran
  · cases copied : NativeAlphabetCost14.copy s mode index with
    | none => simp [NativeAlphabetCost14.run,short,copied,MirPaid14.lift,Journal.Receipt.prepend,Journal.Receipt.pure] at ran
    | some pair =>
      obtain ⟨scratch,src⟩ := pair
      cases measured : NativeAlphabetCost14.measure scratch src with
      | none => simp [NativeAlphabetCost14.run,short,copied,measured,MirPaid14.lift,Journal.Receipt.prepend,Journal.Receipt.pure] at ran
      | some count =>
        by_cases denied : m.bytes < 8*(raw+NativeDotDomain14.capacity mode+count)
        · simp [NativeAlphabetCost14.run,short,copied,measured,denied,NativeAlphabetCost14.stopped] at ran
        · cases finished : NativeAlphabetCost14.finish scratch src mode index with
          | none => simp [NativeAlphabetCost14.run,short,copied,measured,denied,finished,MirPaid14.lift,Journal.Receipt.prepend,Journal.Receipt.pure] at ran
          | some pair =>
            obtain ⟨after,p⟩ := pair
            have next : after.owners.nextId = s.owners.nextId+2 :=
              (normalized_counter finished).trans (congrArg (·+1) (copied_counter copied))
            simpa [NativeAlphabetCost14.run,short,copied,measured,denied,finished] using next

private theorem finished_counter {s dest ptr clip args}
    (ran : NativeAlphabetStart14.finish s dest ptr clip = some args) :
    args.state.owners.nextId = s.owners.nextId := by
  unfold NativeAlphabetStart14.finish at ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_,_⟩,borrowed,ran⟩ := Option.bind_eq_some_iff.mp ran
  unfold NativeDomainOwners14.borrowLocalFrom at borrowed
  obtain ⟨_,_,borrowed⟩ := Option.bind_eq_some_iff.mp borrowed
  obtain ⟨⟨_,_⟩,issued,borrowed⟩ := Option.bind_eq_some_iff.mp borrowed
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp borrowed
  cases same
  cases ran
  exact (NativeLiveUnion14.loan_view issued).1

private theorem entered_counter {m cursor w mode clip args}
    (ran : (NativeClassGates14.enter m cursor w mode clip).output = .ok (some args)) :
    args.state.owners.nextId = w.heap.owners.nextId+2 := by
  unfold NativeClassGates14.enter at ran
  split at ran
  · cases ran
  · rename_i out started
    unfold NativeAlphabetStart14.run at started
    obtain ⟨⟨ptr,owners⟩,borrowed,started⟩ := Option.bind_eq_some_iff.mp started
    obtain ⟨cost,ranCost,started⟩ := Option.bind_eq_some_iff.mp started
    unfold NativeAlphabetCost14.runBorrowed at ranCost
    obtain ⟨r,_,ranCost⟩ := Option.bind_eq_some_iff.mp ranCost
    obtain ⟨words,_,same⟩ := Option.bind_eq_some_iff.mp ranCost
    cases same
    dsimp only at started
    split at started
    · cases started
      cases ran
    · cases started
      cases ran
    · rename_i dst success
      obtain ⟨_,done,same⟩ := Option.bind_eq_some_iff.mp started
      cases same
      cases ran
      rw [finished_counter done,cost_counter success]
      exact congrArg (·+2) (NativeLiveUnion14.loan_view borrowed).1

private theorem prepared_identity {clip s frame kept index bank p}
    (ran : NativeAlphabetGrowth14.prepare clip s frame kept index bank = some p) :
    p.result.id = s.owners.nextId ∧ p.growth.slot.region.epoch = 0 := by
  unfold NativeAlphabetGrowth14.prepare at ran
  obtain ⟨⟨_,_⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,_,_⟩,published,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    obtain ⟨_,pub⟩ := NativeHeapGuard14.checked_allocatePublish_spec published
    unfold NativeHeapGuard14.allocatePublish at pub
    obtain ⟨⟨_,_⟩,allocated,pub⟩ := Option.bind_eq_some_iff.mp pub
    obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp pub
    cases same
    exact ⟨congrArg NativeLoan14.Place.id (NativeLoan14.allocate_spec allocated).2.1,rfl⟩
  · contradiction

private theorem push_epoch {operands s word out}
    (epoch : s.slot.region.epoch ≤ s.slot.region.capacity)
    (ran : NativeGrow14.push operands s word = some out) :
    out.slot.region.epoch ≤ out.slot.region.capacity := by
  obtain ⟨words,loaded⟩ := NativeGrow14.push_loaded ran
  cases NativeGrow14.push_cases loaded ran with
  | spare => exact epoch
  | grow a rest _ _ _ fits _ _ =>
    exact (Nat.succ_le_succ epoch).trans fits.2.1.1

private theorem fold_epoch {meter cursor raw domain operands s words}
    (epoch : s.slot.region.epoch ≤ s.slot.region.capacity) :
    (NativeAlphabetJournal14.fold meter cursor raw domain operands s words).state.slot.region.epoch ≤
      (NativeAlphabetJournal14.fold meter cursor raw domain operands s words).state.slot.region.capacity := by
  induction words generalizing s with
  | nil => exact epoch
  | cons word words ih =>
    rw [NativeAlphabetJournal14.fold]
    split
    · exact epoch
    · dsimp only
      split
      · exact epoch
      · exact epoch
      · rename_i next pushed
        have runs : NativeGrow14.push operands s word = some next := by
          unfold MirPaidClassPublish14.reserve at pushed
          exact lift_output (charged pushed)
        exact ih (push_epoch epoch runs)

private theorem terminal_place {m cursor cap f w start close clip args p frontier raw g d}
    (bound : g.slot.region.epoch ≤ g.slot.region.capacity)
    (ran : (NativeClassGates14.release m cursor cap f w start close clip args p frontier raw g).output = .ok (some d)) :
    d.result.id = p.result.id ∧ d.result.epoch < 2^64 := by
  unfold NativeClassGates14.release at ran
  split at ran
  · cases ran
  · rename_i words read
    have stepped {cuts} (ran : (Journal.walk m.fails m.parents cuts
        (fun _ => MirPaid14.lift (NativeClassGates14.consume cap f w start close clip args p frontier g))).output =
          .ok (some d)) : NativeClassGates14.consume cap f w start close clip args p frontier g = some d := by
      induction cuts with
      | nil => exact lift_output ran
      | cons cut cuts ih =>
        rw [Journal.walk,Journal.issue] at ran
        split at ran
        · contradiction
        · exact ih ran
    have ran := stepped ran
    unfold NativeClassGates14.consume at ran
    obtain ⟨ret,returned,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    have result : ret.result = NativeAlphabetReturn14.resultPlace p g := by
      unfold NativeAlphabetReturn14.finish at returned
      obtain ⟨_,_,returned⟩ := Option.bind_eq_some_iff.mp returned
      obtain ⟨_,_,returned⟩ := Option.bind_eq_some_iff.mp returned
      obtain ⟨v,_,returned⟩ := Option.bind_eq_some_iff.mp returned
      cases v with
      | shared => contradiction
      | owned domain =>
        dsimp only at returned
        split at returned
        · obtain ⟨_,_,returned⟩ := Option.bind_eq_some_iff.mp returned
          obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp returned
          cases same
          rfl
        · contradiction
    have size := (NativeSet14.read_spec read).2.2.1.2.2.2.1
    change 8*g.slot.region.capacity < 2^63 at size
    rw [result]
    exact ⟨rfl,by change g.slot.region.epoch < 2^64; omega⟩

theorem published_words {m cursor c w start close mode clip d}
    (ran : (NativeClassGates14.run m cursor c w start close mode clip).output = .ok (some d)) :
    d.result.id = w.heap.owners.nextId+2 ∧ d.result.epoch < 2^64 := by
  unfold NativeClassGates14.run at ran
  obtain ⟨args,entered,ran⟩ := NativeClassOutcome14.normal ran
  have count := entered_counter entered
  unfold NativeClassGates14.binary at ran
  split at ran
  · cases ran
  · dsimp only at ran
    split at ran
    · cases ran
    · rename_i p prepared
      obtain ⟨identity,epoch⟩ := prepared_identity prepared
      obtain ⟨g,paid,done⟩ := NativeClassOutcome14.normal ran
      have frame := (NativeCoexistGrowth14.run (limit := 0) (p := p) (clip := clip)
        (meter := m) (cursor := cursor) ⟨Nat.zero_le _,Nat.zero_le _,fun _ _ => Nat.zero_le _⟩).2.2
      have resulting := frame g paid
      subst g
      have epochCap := fold_epoch (meter := m) (cursor := cursor)
        (raw := NativeAlphabetJournal14.rawCapacity clip p) (domain := NativeAlphabetJournal14.domainCapacity clip p)
        (operands := [p.a,p.b]) (words := NativeAlphabetGrowth14.emitted clip p.xs p.ys)
        (show p.growth.slot.region.epoch ≤ p.growth.slot.region.capacity by rw [epoch]; exact Nat.zero_le _)
      obtain ⟨id,valid⟩ := terminal_place epochCap done
      exact ⟨id.trans (identity.trans count),valid⟩

private theorem ops_length {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
    (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
    (a : MatchRelB2MirEndpoint.Address) (r : Ref) (start fuel owner : Nat) (seen : Bool) (cell : InputCell) :
    (NativeClassWalk14.scan i route esc a r start fuel owner seen cell).ops.length ≤ fuel := by
  induction fuel generalizing owner seen cell with
  | zero => rfl
  | succ n ih =>
    rw [NativeClassWalk14.scan]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _ _ _)

private theorem issued_bound (xs : List NativeClassJournal14.Op) :
    NativeClassJournal14.issued xs ≤ 5*xs.length := by
  induction xs with
  | nil => rfl
  | cons op xs ih =>
    rw [NativeClassJournal14.issued,List.length_cons]
    cases op <;> simp only [NativeClassStep14.Member.issued] <;> omega

private theorem walked_words {raw manifest} {im : Image raw manifest}
    {m addr receiver start owner cell c s invert last stop d}
    (ready : Ready c)
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeClassParser14.walk im m addr receiver start (s.input.toList.length+1) owner cell c s invert).output =
      .ok (some (.ok last stop d))) :
    d.result.id ≤ c.u.owners.nextId+1+5*(s.input.toList.length+1)+2 ∧ d.result.epoch < 2^64 := by
  unfold NativeClassParser14.walk at ran
  obtain ⟨out,executed,finished⟩ := NativeClassOutcome14.normal ran
  have room := NativeClassReserve14.sufficient im addr receiver start (s.input.toList.length+1) owner false cell c space
  have fits := NativeClassReserve14.fit im addr receiver start (s.input.toList.length+1) owner false cell c room
  obtain ⟨edge,⟨v,live⟩,_⟩ := NativeClassExit14.returned im addr receiver start (s.input.toList.length+1) owner false cell m c ready fits executed
  unfold NativeClassEnd14.finish at finished
  cases terminal : out.exit with
  | none => rw [terminal] at finished; cases finished
  | some payload =>
    rw [terminal] at finished
    cases payload with
    | error fault =>
      cases outcome : NativeClassAbort14.run c.cap c.f out.machine <;> rw [outcome] at finished <;> cases finished
    | ok pair =>
      obtain ⟨_,_⟩ := pair
      obtain ⟨out',published,same⟩ := NativeClassOutcome14.normal finished
      cases same
      obtain ⟨identity,epoch⟩ := published_words published
      have count := live.count
      have total := (issued_bound (NativeClassReplay14.plan im addr receiver start (s.input.toList.length+1) owner false cell).ops).trans
        (Nat.mul_le_mul_left 5 (ops_length im.parser im.sets.norm.classes.sh.esc.cls im.esc
          addr receiver start (s.input.toList.length+1) owner false cell))
      exact ⟨by rw [identity,count]; omega,epoch⟩

private theorem parser_words {raw manifest} {im : Image raw manifest}
    {m addr receiver start owner cell s} {c : Caller} {last stop d}
    (ready : Ready c) (live : read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeClassParser14.run im m addr receiver start owner cell c).output = .ok (some (.ok last stop d))) :
    d.result.id ≤ c.u.owners.nextId+1+5*(s.input.toList.length+1)+2 ∧ d.result.epoch < 2^64 := by
  rw [NativeClassParser14.run,live,MirPaid14.lift_some,MirClassHead14.negate_exact im.parser
    im.sets.norm.classes.sh.esc.cls cell receiver s start live exclusive related width position,
    MirPaid14.lift_some] at ran
  cases inv : ClassLoop.negated ClassLoop.control s.input start
  · have rd := (MirClassCursor14.read_inspected cell receiver).trans live
    simp only [inv,Bool.false_eq_true,ite_false,MirPaid14.lift_some,rd] at ran
    exact walked_words ready space ran
  · let next := MirClassItem14.finalCell cell s 2 (start+2)
    let after := {s with pos := start+2}
    have rd : read next receiver = some after := MirClassItem14.read_final cell receiver s 2 (start+2) live
    simp only [inv,ite_true] at ran
    change (MirPaid14.bind (MirPaid14.lift (read next receiver)) _).output = _ at ran
    rw [rd,MirPaid14.lift_some] at ran
    exact walked_words (s := after) ready space ran

theorem atom_words {raw manifest} {im : NativeAtomClass14.Image raw manifest} {m addr receiver owner cell}
    {c : Caller} {s : Cursor Policy} {last stop d}
    (ready : Ready c) (live : read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (ran : (NativeAtomClass14.run im m addr receiver owner cell c).output = .ok (some (.ok last stop d))) :
    d.result.id ≤ c.u.owners.nextId+1+5*(s.input.toList.length+1)+2 ∧ d.result.epoch < 2^64 := by
  obtain ⟨dispatch,after,_⟩ :=
    NativeAtomClass14.routed im receiver cell s live exclusive related width atOpen bracket
  rw [NativeAtomClass14.run,dispatch,MirPaid14.lift_some,NativeClassPinned14.run] at ran
  exact parser_words (s := {s with pos := s.pos+1}) ready after exclusive related width rfl space ran

/-- The identity budget is a bound on the caller's natural-number IDs and
the scan fuel. The actual class route supplies the other four word bounds. -/
theorem fits {raw manifest} {im : NativeAtomClass14.Image raw manifest} {m addr receiver owner cell}
    {c : Caller} {s : Cursor Policy} {last stop d}
    (ready : Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (slots : NativeClassTail14.vacant c)
    (live : read cell receiver = some s) (exclusive : receiver.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64)
    {e : Entry} (atOpen : peek s.input s.pos = some e) (bracket : e.character = '[')
    (space : NativeClassReserve14.quick c.limit (s.input.toList.length+1) < 2^63)
    (budget : c.u.owners.nextId+1+5*(s.input.toList.length+1)+2 < 2^64)
    (ran : (NativeAtomClass14.run im m addr receiver owner cell c).output = .ok (some (.ok last stop d))) :
    NativeVecPayBytes14.Fits (NativeCoexistClassFacts14.expression s stop d) ∧
      NativeVecPayBytes14.decode (NativeVecPayBytes14.encode (NativeCoexistClassFacts14.expression s stop d)) =
        some (NativeCoexistClassFacts14.expression s stop d) := by
  have success := (NativeCoexistClassFacts14.from_atom ready exactly slots live exclusive related width atOpen bracket space ran).1
  obtain ⟨id,epoch⟩ := atom_words ready live exclusive related width atOpen bracket space ran
  have address : d.result.address < 2^64 :=
    (Nat.le_add_right _ 24).trans_lt (success.address.trans_lt success.width)
  have valid : NativeVecPayBytes14.Fits (NativeCoexistClassFacts14.expression s stop d) :=
    ⟨address,id.trans_lt budget,epoch,success.startByte,success.endByte⟩
  exact ⟨valid,NativeVecPayBytes14.roundtrip valid⟩

end RegexRel.SourceMatch.Trust.NativeCoexistClassWords14
