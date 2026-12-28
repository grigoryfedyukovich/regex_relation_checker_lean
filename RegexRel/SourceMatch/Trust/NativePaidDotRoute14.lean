module

public import RegexRel.SourceMatch.Trust.NativePlacementPay14
public import RegexRel.SourceMatch.Trust.NativeCensusDot14

/-! Use the allocation receipts at the dot dispatcher. The parser
receiver, branch flag and span come from its existing captured entry. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativePaidDotRoute14

open NativeAtomDot14 (Caller ValidCaller Paid setup frontier)
open NativeDotDispatch14 (Call enter)
open NativeDomainOwners14 (Returned)
open NativeDotExpr14 (Value)
open NativeFrame14 (Stack)
open NativePlacementPay14 (Checkpoint domainCost)
open NativePlacementPayMeter14 (Request Receipt)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated)
open NativeClassScan14 (InputCell)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek currentOffset)

structure Image (raw : ByteArray) (manifest : String) where
  dispatch : NativeAtomDot14.Image raw manifest
  checked : NativePlacementPay14.checked
    ((NativeAtomDot14.growth dispatch).calls.raw.capture.image.splitOn "\n") = true

def check (dispatch : NativeAtomDot14.Image raw manifest) : Option (Image raw manifest) :=
  if h : NativePlacementPay14.checked
      ((NativeAtomDot14.growth dispatch).calls.raw.capture.image.splitOn "\n") = true then
    some ⟨dispatch,h⟩
  else none

def Image.placement (im : Image raw manifest) : NativePlacementPay14.Image raw manifest :=
  ⟨NativeAtomDot14.growth im.dispatch,im.checked⟩

structure ReturnedExpr where
  ret : Returned
  stack : Stack Value
  next : Nat

def finish (c : Caller) (call : Call) (ret : Returned) : Option ReturnedExpr := do
  let stack ← NativeDotExpr14.run c.cap c.f (setup c call.lo call.hi) ret
  return ⟨ret,stack,71⟩

def atCall (c : Caller) (call : Call) : NativePlacementPayMeter14.Exec Checkpoint ReturnedExpr :=
  NativePlacementPayMeter14.bind (NativePlacementPay14.run c.u c.kept c.limit call.mode call.skip)
    fun ret => NativePlacementPayMeter14.lift (.entry ret.state) fun _ => finish c call ret

def run (im : Image raw manifest) (r : Ref) (cell : InputCell) (c : Caller) (funds : Nat) :
    Option (Call × Receipt Checkpoint ReturnedExpr) := do
  let call ← enter im.dispatch r cell
  return (call, atCall c call funds)

def beforeGrowth (mode : Alphabet) (skip : Bool) : Nat :=
  domainCost mode + if skip then 0 else 8

def price (mode : Alphabet) (skip : Bool) : Nat :=
  beforeGrowth mode skip + NativeAtomDot14.debit skip

theorem atCall_stopped {c : Caller} {call : Call} {funds : Nat}
    {requests : List Request} {remaining : Nat} {stop : NativePlacementPayMeter14.Stop Checkpoint}
    (halt : NativePlacementPay14.run c.u c.kept c.limit call.mode call.skip funds =
      ⟨requests,remaining,.error stop⟩) :
    atCall c call funds = ⟨requests,remaining,.error stop⟩ :=
  NativePlacementPayMeter14.bind_stopped halt

theorem run_stopped {im : Image raw manifest} {r : Ref} {cell : InputCell} {c : Caller}
    {call : Call} {funds : Nat} {requests : List Request} {remaining : Nat}
    {stop : NativePlacementPayMeter14.Stop Checkpoint}
    (routed : enter im.dispatch r cell = some call)
    (halt : NativePlacementPay14.run c.u c.kept c.limit call.mode call.skip funds =
      ⟨requests,remaining,.error stop⟩) :
    run im r cell c funds = some (call,⟨requests,remaining,.error stop⟩) := by
  simp [run,routed,atCall_stopped halt]

private theorem pay_finish {p : NativeDotGrowth14.Prepared} {before kept mode index funds}
    (plan : NativeDotPlan14.Admitted before kept mode index p) (enough : 32 ≤ funds) :
    NativeDotReturn14.run p funds = NativeDotReturn14.run p 32 := by
  obtain ⟨g, native, paid⟩ := NativeDotPrice14.paid plan enough
  obtain ⟨g', native', paid'⟩ := NativeDotPrice14.paid plan (amount := 32) (Nat.le_refl _)
  have same := Option.some.inj (native'.symm.trans native)
  subst g'
  simp [NativeDotReturn14.run,paid,paid']

theorem funded_storage {im : Image raw manifest} {c : Caller} (valid : ValidCaller c)
    (mode : Alphabet) (skip : Bool) (funds : Nat)
    (enough : price mode skip ≤ funds) (space : frontier c.limit mode skip < 2^63) :
    ∃ ret requests,
      NativePlacementPay14.run c.u c.kept c.limit mode skip funds =
        ⟨requests,funds-price mode skip,.ok ret⟩ ∧
      NativeAtomDot14.draw c mode skip (funds-beforeGrowth mode skip) =
        some (.returned (funds-price mode skip) ret) ∧
      Paid c mode skip ret := by
  have growthFunds : NativeAtomDot14.debit skip ≤ funds-beforeGrowth mode skip := by
    unfold price at enough
    omega
  obtain ⟨expected, old, paid⟩ := NativeAtomDot14.funded im.dispatch valid mode skip
    (funds-beforeGrowth mode skip) growthFunds space
  have debit : funds-beforeGrowth mode skip-NativeAtomDot14.debit skip = funds-price mode skip := by
    rw [price,Nat.sub_sub]
  rw [debit] at old
  cases skip with
  | true =>
    have room : NativeDotDomain14.mark mode (NativeSuffix14.nextIndex c.limit) ≤ 2^64 :=
      (Nat.le_of_lt space).trans (by decide)
    have enough' : domainCost mode ≤ funds := by simpa [price,beforeGrowth,NativeAtomDot14.debit] using enough
    obtain ⟨scratch, source, ret, staged, post, ran⟩ :=
      NativePlacementPay14.true_return valid.heap valid.fence room enough'
    let unused := NativeDotOperands14.storage 0
    obtain ⟨alt, executed, described⟩ := NativeDotSkip14.succeeds (s := c.u) (mode := mode)
      (index := NativeSuffix14.nextIndex c.limit) unused unused valid.heap valid.fence
      (NativeSuffix14.nextIndex_above _) (NativeSuffix14.nextIndex_positive _) room
    have returned : alt = ret := by
      have make := NativeDotDomain14.succeeds (s := c.u) (mode := mode) (index := NativeSuffix14.nextIndex c.limit)
        valid.heap valid.fence (NativeSuffix14.nextIndex_above _) (NativeSuffix14.nextIndex_positive _) room
      obtain ⟨built,d,made,_⟩ := make
      -- A staged storage run recovers the original constructor call.
      obtain ⟨scratch',source', staged'⟩ := NativeAlphabetCost14.staged made
      have h := NativePlacementPay14.domain_accepted (funds := funds) staged
        (by rw [NativePlacementPay14.domain_cost]; exact enough')
      have h' := NativePlacementPay14.domain_accepted (funds := funds) staged'
        (by rw [NativePlacementPay14.domain_cost]; exact enough')
      have same := h.symm.trans h'
      have pairs := congrArg NativePlacementPayMeter14.Receipt.outcome same
      cases pairs
      simp [NativeEarlyDot14.run,made,NativeDotSkip14.move_exact] at executed
      cases executed
      cases ret
      simp only [Returned.mk.injEq, true_and]
      exact ⟨post.exactFrame.symm,post.atReturn.symm⟩
    have drawn : NativeAtomDot14.draw c mode true (funds-beforeGrowth mode true) =
        some (.returned (funds-price mode true) ret) := by
      simp [NativeAtomDot14.draw, unused, executed, returned, price, NativeAtomDot14.debit]
    have unique := NativeDotCaller14.Outcome.returned.inj (Option.some.inj (old.symm.trans drawn))
    rw [unique.2] at paid
    exact ⟨ret,_,ran,drawn,paid⟩
  | false =>
    obtain ⟨steps, derived⟩ := NativePlacementPay14.derive valid.heap valid.fence space
    obtain ⟨ret, ran, _, _⟩ := NativePlacementPay14.false_return derived im.placement.returns
      (funds := funds) (by simpa [price,beforeGrowth,NativeAtomDot14.debit,Nat.add_assoc] using enough)
    obtain ⟨before, pre⟩ := derived.caller
    have actual : NativeDotReturn14.run steps.prepared 32 = some ret := by
      obtain ⟨other, execution, effect, _, _⟩ := im.placement.returns.execution pre.plan.ready
        pre.sources ((NativeDotPrice14.threshold pre.plan 32).mpr (Nat.le_refl _))
      have paidEnough : domainCost mode + 8 ≤ funds := by
        unfold price beforeGrowth NativeAtomDot14.debit at enough
        simp only [Bool.false_eq_true, ↓reduceIte] at enough
        omega
      have h := NativePlacementPay14.run_growth_prefix derived paidEnough
      rw [NativePlacementPay14.grow_accepted pre.plan (by simpa [beforeGrowth,NativeAtomDot14.debit,Nat.sub_sub] using growthFunds)
        execution] at h
      exact (Except.ok.inj (congrArg NativePlacementPayMeter14.Receipt.outcome (h.symm.trans ran))) ▸ execution
    obtain ⟨g,_,meter⟩ := NativeDotPrice14.paid pre.plan growthFunds
    have drawn : NativeAtomDot14.draw c mode false (funds-beforeGrowth mode false) =
        some (.returned (funds-price mode false) ret) := by
      simp [NativeAtomDot14.draw, NativeDotCaller14.run, pre.entered, meter,
        pay_finish pre.plan growthFunds, actual, ← debit, NativeAtomDot14.debit]
    have unique := NativeDotCaller14.Outcome.returned.inj (Option.some.inj (old.symm.trans drawn))
    rw [unique.2] at paid
    refine ⟨ret,steps.paidRequests c.u c.limit mode ++ [steps.lastRequest c.limit mode],?_,drawn,paid⟩
    simpa [price,beforeGrowth,NativeAtomDot14.debit,Nat.sub_sub] using ran


theorem funded {im : Image raw manifest} {r : Ref} {cell : InputCell} {c : Caller}
    {call : Call} {funds : Nat} (routed : enter im.dispatch r cell = some call)
    (valid : ValidCaller c) (enough : price call.mode call.skip ≤ funds)
    (space : frontier c.limit call.mode call.skip < 2^63) :
    ∃ ret stack requests,
      run im r cell c funds = some (call,⟨requests,funds-price call.mode call.skip,.ok ⟨ret,stack,71⟩⟩) ∧
      NativeDotDispatch14.run im.dispatch r cell c (funds-beforeGrowth call.mode call.skip) =
        some (.done call.cell (funds-price call.mode call.skip) ret stack 71) ∧
      Paid c call.mode call.skip ret := by
  obtain ⟨ret, requests, physical, old, paid⟩ :=
    funded_storage (im := im) valid call.mode call.skip funds enough space
  let stack := NativeDotExpr14.changed c.f (setup c call.lo call.hi) ret.result call.lo call.hi
  have moved : NativeDotExpr14.run c.cap c.f (setup c call.lo call.hi) ret = some stack :=
    NativeDotExpr14.exact_moves (NativeAtomDot14.prepared valid call.lo call.hi) ret paid.block paid.slot
  refine ⟨ret,stack,requests,?_,?_,paid⟩
  · simp [run,routed,atCall,NativePlacementPayMeter14.bind_accepted physical,finish,moved,
      NativePlacementPayMeter14.lift,NativePlacementPayMeter14.Receipt.prepend]
  · simp [NativeDotDispatch14.run,routed,old,moved]

theorem census {im : Image raw manifest} {r : Ref} {cell : InputCell} {c : Caller}
    {call : Call} {funds : Nat} (routed : enter im.dispatch r cell = some call)
    (valid : ValidCaller c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (enough : price call.mode call.skip ≤ funds) (space : frontier c.limit call.mode call.skip < 2^63) :
    ∃ ret stack requests,
      run im r cell c funds = some (call,⟨requests,funds-price call.mode call.skip,.ok ⟨ret,stack,71⟩⟩) ∧
      NativeDotDispatch14.run im.dispatch r cell c (funds-beforeGrowth call.mode call.skip) =
        some (.done call.cell (funds-price call.mode call.skip) ret stack 71) ∧
      NativeCensus14.Valid ret.state.bytes ret.state.owners (ret.result :: c.kept)
        (frontier c.limit call.mode call.skip) := by
  obtain ⟨ret, stack, requests, ran, old, paid⟩ := funded routed valid enough space
  cases call
  exact ⟨ret,stack,requests,ran,old,paid.heap,paid.fence,
    NativeCensusDot14.dispatch_returned exactly valid.heap.registry routed old⟩

open NativeSuffix14 (nextIndex Space Fence)
open NativePlacementPay14 (copyRequest domainRequest newlineRequest domainRequests grow)
open NativeDotDomain14 (capacity mark)

theorem copy_denied {im : Image raw manifest} {r : Ref} {cell : InputCell} {c : Caller}
    {call : Call} {funds : Nat} (routed : enter im.dispatch r cell = some call)
    (short : funds < 8 * capacity call.mode) :
    run im r cell c funds = some (call,⟨[],funds,
      .error (.denied (.entry c.u) (copyRequest c.u call.mode (nextIndex c.limit)))⟩) :=
  run_stopped routed (NativePlacementPay14.run_copy_denied short)

theorem reserve_denied {im : Image raw manifest} {r : Ref} {cell : InputCell} {c : Caller}
    {call : Call} {funds : Nat} (routed : enter im.dispatch r cell = some call)
    (valid : ValidCaller c) (room : Space c.limit (nextIndex c.limit) (capacity call.mode))
    (first : 8 * capacity call.mode ≤ funds) (short : funds < domainCost call.mode) :
    ∃ scratch source, NativeHeapGuard14.Valid scratch.bytes scratch.owners (source :: c.kept) ∧
      Fence scratch.bytes scratch.owners (source :: c.kept) (copyRequest c.u call.mode (nextIndex c.limit)).endpoint ∧
      run im r cell c funds = some (call,⟨[copyRequest c.u call.mode (nextIndex c.limit)],
        funds - 8 * capacity call.mode, .error (.denied (.copied scratch source)
          (domainRequest scratch call.mode (nextIndex c.limit) (capacity call.mode)))⟩) := by
  obtain ⟨scratch, source, heap, fence, halt⟩ :=
    NativePlacementPay14.reserve_refusal call.skip valid.heap valid.fence room first short
  exact ⟨scratch,source,heap,fence,run_stopped routed halt⟩

theorem singleton_denied {im : Image raw manifest} {r : Ref} {cell : InputCell} {c : Caller}
    {call : Call} {funds : Nat} (routed : enter im.dispatch r cell = some call)
    (skip : call.skip = false) (valid : ValidCaller c)
    (space : mark call.mode (nextIndex c.limit) ≤ 2^64)
    (paid : domainCost call.mode ≤ funds) (short : funds - domainCost call.mode < 8) :
    ∃ made d scratch borrowed frame left,
      NativeDotDomain14.Receipt c.u c.kept call.mode (nextIndex c.limit) made d ∧
      NativeAlphabetHeld14.Borrowed made d (d :: c.kept) (mark call.mode (nextIndex c.limit))
        left borrowed.owners ∧
      run im r cell c funds = some (call,⟨domainRequests c.u scratch call.mode (nextIndex c.limit),
        funds - domainCost call.mode, .error (.denied (.borrowed borrowed frame left)
          (newlineRequest borrowed (NativeDotCaller14.single c.limit call.mode)))⟩) := by
  obtain ⟨made,d,scratch,borrowed,frame,left,domain,loan,halt⟩ :=
    NativePlacementPay14.singleton_refusal valid.heap valid.fence space paid short
  exact ⟨made,d,scratch,borrowed,frame,left,domain,loan,run_stopped routed (by simpa [skip] using halt)⟩

theorem growth_denied {im : Image raw manifest} {r : Ref} {cell : InputCell} {c : Caller}
    {call : Call} {funds : Nat} (routed : enter im.dispatch r cell = some call)
    (skip : call.skip = false) (valid : ValidCaller c)
    (space : frontier c.limit call.mode call.skip < 2^63)
    (paid : beforeGrowth call.mode call.skip ≤ funds) (short : funds < price call.mode call.skip) :
    ∃ steps, NativePlacementPay14.Derived c.u c.kept c.limit call.mode steps ∧
      run im r cell c funds = some (call,⟨steps.paidRequests c.u c.limit call.mode,
        funds-beforeGrowth call.mode call.skip,
        .error (.denied (.growth steps.prepared) (steps.lastRequest c.limit call.mode))⟩) ∧
      NativeDotDispatch14.run im.dispatch r cell c (funds-beforeGrowth call.mode call.skip) =
        some (.denied call.cell 32 steps.prepared) := by
  rw [skip] at space paid short
  have low : funds - domainCost call.mode - 8 < 32 := by
    simp [price,beforeGrowth,NativeAtomDot14.debit] at short
    omega
  obtain ⟨steps, derived⟩ := NativePlacementPay14.derive valid.heap valid.fence space
  obtain ⟨halt,_⟩ := NativePlacementPay14.run_growth_denied derived paid low
  obtain ⟨before, pre⟩ := derived.caller
  have ⟨denied,_,_⟩ := pre.denied low
  refine ⟨steps,derived,run_stopped routed ?_,?_⟩
  · simpa [skip,beforeGrowth,Nat.sub_sub] using halt
  · have draw : NativeAtomDot14.draw c call.mode call.skip (funds-beforeGrowth call.mode call.skip) =
        some (.denied 32 steps.prepared) := by
      simpa [skip,NativeAtomDot14.draw,beforeGrowth,Nat.sub_sub] using denied
    simp [NativeDotDispatch14.run,routed,draw]


/-- An observation from either funded route determines the same returned
heap, expression owner and final stack in the other route. -/
theorem agreement {im : Image raw manifest} {r : Ref} {cell : InputCell} {c : Caller}
    {call : Call} {funds : Nat} (routed : enter im.dispatch r cell = some call)
    (valid : ValidCaller c) (enough : price call.mode call.skip ≤ funds)
    (space : frontier c.limit call.mode call.skip < 2^63)
    (ret : Returned) (stack : Stack Value) :
    (∃ requests, run im r cell c funds =
      some (call,⟨requests,funds-price call.mode call.skip,.ok ⟨ret,stack,71⟩⟩)) ↔
    NativeDotDispatch14.run im.dispatch r cell c (funds-beforeGrowth call.mode call.skip) =
      some (.done call.cell (funds-price call.mode call.skip) ret stack 71) := by
  obtain ⟨expected, final, requests, ran, legacy, _⟩ := funded routed valid enough space
  constructor
  · rintro ⟨seen, physical⟩
    have eq := Option.some.inj (physical.symm.trans ran)
    have result := congrArg (fun pair => pair.2.outcome) eq
    obtain ⟨rfl,rfl,_⟩ := ReturnedExpr.mk.inj (Except.ok.inj result)
    exact legacy
  · intro original
    obtain ⟨_,_,rfl,rfl,_⟩ := NativeDotDispatch14.Output.done.inj (Option.some.inj (original.symm.trans legacy))
    exact ⟨requests,ran⟩

theorem after_payments {im : Image raw manifest} {r : Ref} {cell : InputCell} {c : Caller}
    {call : Call} {funds balance : Nat} {used : List Request}
    {earlier : NativePlacementPayMeter14.Exec Checkpoint Caller}
    (first : earlier funds = ⟨used,balance,.ok c⟩)
    (routed : enter im.dispatch r cell = some call)
    (valid : ValidCaller c) (enough : price call.mode call.skip ≤ balance)
    (space : frontier c.limit call.mode call.skip < 2^63) :
    ∃ ret stack requests,
      NativePlacementPayMeter14.bind earlier (fun current => atCall current call) funds =
        ⟨used ++ requests,balance-price call.mode call.skip,.ok ⟨ret,stack,71⟩⟩ ∧
      NativeDotDispatch14.run im.dispatch r cell c (balance-beforeGrowth call.mode call.skip) =
        some (.done call.cell (balance-price call.mode call.skip) ret stack 71) := by
  obtain ⟨ret,stack,requests,paid,original,_⟩ := funded routed valid enough space
  simp [run,routed] at paid
  refine ⟨ret,stack,requests,?_,original⟩
  rw [NativePlacementPayMeter14.bind_accepted first,paid]
  rfl


def bumpedCall (cell : InputCell) (s : Cursor Policy) : Call :=
  ⟨updated cell s,s.config.alphabet,s.config.dotMatchesNewline,
    currentOffset s.input s.pos,currentOffset s.input (s.pos+1)⟩

theorem receiver {im : Image raw manifest} {r : Ref} {cell : InputCell} {s : Cursor Policy}
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64) {e : Entry} (found : peek s.input s.pos = some e)
    (dot : e.character = '.') :
    enter im.dispatch r cell = some (bumpedCall cell s) ∧
    read (bumpedCall cell s).cell r = some {s with pos := s.pos+1} := by
  obtain ⟨entered, after, _, _⟩ := NativeDotDispatch14.inputs im.dispatch r cell s
    live exclusive related width found dot
  exact ⟨entered,after⟩

theorem funded_execution {im : Image raw manifest} {r : Ref} {cell : InputCell}
    {s : Cursor Policy} {c : Caller} {funds : Nat}
    (valid : ValidCaller c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive) (related : Related s)
    (width : s.input.utf8ByteSize < 2^64) {e : Entry} (found : peek s.input s.pos = some e)
    (dot : e.character = '.') (enough : price s.config.alphabet s.config.dotMatchesNewline ≤ funds)
    (space : frontier c.limit s.config.alphabet s.config.dotMatchesNewline < 2^63) :
    read (bumpedCall cell s).cell r = some {s with pos := s.pos+1} ∧
    ∃ ret stack requests,
      run im r cell c funds = some (bumpedCall cell s,
        ⟨requests,funds-price s.config.alphabet s.config.dotMatchesNewline,.ok ⟨ret,stack,71⟩⟩) ∧
      NativeDotDispatch14.run im.dispatch r cell c
        (funds-beforeGrowth s.config.alphabet s.config.dotMatchesNewline) =
          some (.done (bumpedCall cell s).cell
            (funds-price s.config.alphabet s.config.dotMatchesNewline) ret stack 71) ∧
      NativeCensus14.Valid ret.state.bytes ret.state.owners (ret.result :: c.kept)
        (frontier c.limit s.config.alphabet s.config.dotMatchesNewline) ∧
      stack c.f.base = .initialized (.ok ret.result (currentOffset s.input s.pos)
        (currentOffset s.input (s.pos+1))) := by
  obtain ⟨routed, after⟩ := receiver (im := im) live exclusive related width found dot
  obtain ⟨ret, stack, requests, ran, old, validCensus⟩ := census routed valid exactly enough space
  have oldEnough : NativeAtomDot14.debit s.config.dotMatchesNewline ≤
      funds-beforeGrowth s.config.alphabet s.config.dotMatchesNewline := by
    unfold price at enough
    omega
  obtain ⟨_, _, observed⟩ := NativeDotDispatch14.execution im.dispatch r cell s c
    (funds-beforeGrowth s.config.alphabet s.config.dotMatchesNewline)
    valid live exclusive related width found dot space
  rcases observed with denied | done
  · have short := denied.2.1
    rw [denied.1] at short
    simp [denied.1, NativeAtomDot14.debit] at oldEnough
    omega
  · obtain ⟨_, actual, final, same, _, expression, _, _⟩ := done
    have sameResult := NativeDotDispatch14.Output.done.inj (Option.some.inj (old.symm.trans same))
    exact ⟨after, ret, stack, requests, ran, old, validCensus, by
      rw [sameResult.2.2.1, sameResult.2.2.2.1]
      exact expression⟩

end RegexRel.SourceMatch.Trust.NativePaidDotRoute14
