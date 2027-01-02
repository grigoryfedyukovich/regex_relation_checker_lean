import RegexRel.OneReader.RefusalFitAssumptionsPrefix

namespace RegexRel.OneReader.RefusalFit

open ReportAssumptions ReportAssumptionsCapture
open MatchJSON (Settings)
set_option maxHeartbeats 10000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

private def afterCast (z : Store) (address : Nat) : Store :=
  putFields z [(58,.rawPointer 8 address slot []),(59,.erasedPointer address),
    (60,.nat address),(61,.nat 7),(62,.nat 0),(63,.bool true)]

private def afterNull (z : Store) (address : Nat) : Store :=
  putFields z [(64,.erasedPointer address),(65,.nat address),(66,.bool true),(67,.bool false),
    (68,.bool false),(69,.bool true)]

private def bodyTail (z : Store) (c : Settings) (address : Nat) (journal : Bool) : Store :=
  let done := putFields (afterNull (afterCast z address) address)
    [(slot,assumptionBox c),(slot,.released),(0,.node "slice" (texts c))]
  (dropAssumption done journal c).set 8 .released

private def bodyOutput (s : Store) (c : Settings) (owner address : Nat) (journal : Bool) : Store :=
  bodyTail (beforeAssumptionCast s c owner address) c address journal

private structure AssumptionCut (s : Store) (c : Settings) (address : Nat) : Prop where
  box : s 2 = boxVal address
  backingAt : s slot = backing
  strings : [s 3,s 5,s 17,s 26,s 35,s 44] = texts c
  alphabet : s 8 = .str (alphabetText c)

private theorem cast_cut (s : Store) (c : Settings) (owner address : Nat) :
    AssumptionCut (beforeAssumptionCast s c owner address) c address := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem putFields_private {s t : Store} {entries : List (Nat × Val)} {bound : Nat}
    (record : entries.all (fun e => decide (e.1 ≤ 91)) = true)
    (wide : 91 < bound) (before : privateUpdate bound s t) :
    privateUpdate bound s (putFields t entries) := by
  apply private_setList before
  intro e member
  have h := of_decide_eq_true (List.all_eq_true.mp record e member)
  omega

private theorem output_private (s : Store) (c : Settings) (owner address : Nat) (journal : Bool)
    {bound : Nat} (wide : 91 < bound) : privateUpdate bound s (bodyOutput s c owner address journal) := by
  have localDrop (t : Store) (h : privateUpdate bound s t) : privateUpdate bound s (dropAssumption t journal c) := by
    cases journal
    · exact h
    · exact private_set h wide _
  unfold bodyOutput bodyTail afterCast afterNull beforeAssumptionCast placedGroup
  apply private_set (i := 8) (localDrop _ ?_) (by omega)
  repeat apply putFields_private (by rfl) wide
  exact private_refl bound s

private theorem cast_step {w : World} {c : Settings} {owner address : Nat}
    {rest : List Val} {journal : Bool} (ops : AssumptionOps w c owner rest address journal)
    (s : Store) (extra : Nat) (box : s 2 = boxVal address)
    (nonzero : 0 < address) (word : address < 2^64) (aligned : address % 8 = 0)
    (masked : Nat.land address 7 = 0) :
    run w assumptionsCode (extra+1) 24 s = run w assumptionsCode extra 27 (afterCast s address) := by
  have al : layoutAlignment w boxType = some 8 := by
    unfold layoutAlignment
    rw [ops.align]
    rfl
  have sub8 : wordBinary "Sub" 64 8 1 = some (.nat 7) := rfl
  have addressWord : address < 18446744073709551616 := word
  have mask : address &&& 7 = 0 := masked
  simp only [boxVal,slot,boxType] at box
  simp only [boxType] at al
  refusalStep [assumptionsCode,Cast.eval,sub8,binaryValue,binary,compareUnsigned,
    unaryValue,mask,addressWord,nonzero,aligned,al,slot,boxType,box,afterCast,putFields]

private theorem null_step {w : World} {c : Settings} {owner address : Nat}
    {rest : List Val} {journal : Bool} (ops : AssumptionOps w c owner rest address journal)
    (s : Store) (extra : Nat) (pointer : s 58 = .rawPointer 8 address slot [])
    (nonzero : 0 < address) (word : address < 2^64) :
    run w assumptionsCode (extra+1) 27 s = run w assumptionsCode extra 28 (afterNull s address) := by
  have si := ops.size
  have zero : (address == 0) = false := Bool.eq_false_iff.mpr (fun h => (by omega : address ≠ 0) (beq_iff_eq.mp h))
  have addressWord : address < 18446744073709551616 := word
  simp only [boxType] at si
  simp only [slot] at pointer
  refusalStep [assumptionsCode,Cast.eval,layoutSize,wordBinary,binaryValue,binary,compareUnsigned,
    unaryValue,addressWord,zero,nonzero,si,slot,boxType,pointer,afterNull,putFields]

private theorem return_tail {w : World} {c : Settings} {owner address : Nat}
    {rest : List Val} {journal : Bool} (ops : AssumptionOps w c owner rest address journal)
    (s : Store) (extra : Nat) (cut : AssumptionCut s c address)
    (pointer : s 58 = .rawPointer 8 address slot [])
    (nonzero : 0 < address) (aligned : address % 8 = 0) :
    let done := putFields s [(slot,assumptionBox c),(slot,.released),(0,.node "slice" (texts c))]
    run w assumptionsCode (extra+3) 28 s = some ((dropAssumption done journal c).set 8 .released) := by
  obtain ⟨box,allocated,strings,alphabet⟩ := cut
  have finish := ops.finish
  have drop := ops.drop
  simp only [boxVal,slot,boxType,assumptionBox] at finish
  simp only [boxVal,slot,boxType] at box
  simp only [slot,backing] at allocated
  simp only [slot] at pointer
  refusalStep [assumptionsCode,slot,backing,boxType,pointer,box,allocated,strings,nonzero,aligned]
  rw [finish]
  rotate_left
  · simp [store_same,slot,strings]
  simp only [Option.bind_some]
  refusalStep [assumptionsCode,slot,alphabet]
  rw [drop]
  rotate_left
  · simp [store_same,store_other,alphabet,slot]
  simp [finishDrop,locate,walk,sub,put,store_same,store_other]
  refusalRet [assumptionsCode,putFields,slot,assumptionBox,dropAssumption,alphabet]

private theorem assumption_tail {w : World} {c : Settings} {owner address : Nat}
    {rest : List Val} {journal : Bool} (ops : AssumptionOps w c owner rest address journal)
    (s : Store) (extra : Nat) (cut : AssumptionCut s c address)
    (nonzero : 0 < address) (word : address < 2^64) (aligned : address % 8 = 0)
    (masked : Nat.land address 7 = 0) :
    run w assumptionsCode (extra+5) 24 s = some (bodyTail s c address journal) := by
  rw [show extra+5 = ((extra+3)+1)+1 from rfl, cast_step ops s _ cut.box nonzero word aligned masked]
  rw [null_step ops (afterCast s address) (extra+3) rfl nonzero word]
  have checkpoint : AssumptionCut (afterNull (afterCast s address) address) c address := by exact ⟨cut.box,cut.backingAt,cut.strings,cut.alphabet⟩
  exact return_tail ops _ extra checkpoint rfl nonzero aligned

private theorem assumption_program {w : World} {c : Settings} {owner address : Nat}
    {rest : List Val} {journal : Bool} (ops : AssumptionOps w c owner rest address journal)
    (s : Store) (extra : Nat) (arg : s 1 = .ref owner [])
    (held : s owner = reportConfig c rest) (unset : s slot = .released) (outside : 91 < owner)
    (nonzero : 0 < address) (word : address < 2^64) (aligned : address % 8 = 0)
    (masked : Nat.land address 7 = 0) :
    run w assumptionsCode (extra+29) 0 s = some (bodyOutput s c owner address journal) := by
  rw [show extra+29 = (extra+5)+24 from rfl, assumption_prefix ops s (extra+5) arg held unset outside]
  exact assumption_tail ops _ extra (cast_cut s c owner address) nonzero word aligned masked

theorem assumptions_body_exact {w : World} {c : Settings} {owner address : Nat}
    {rest : List Val} {journal : Bool} (ops : AssumptionOps w c owner rest address journal)
    (s : Store) {fuel bound : Nat} (enough : 29 ≤ fuel) (wide : 91 < bound) (outside : bound ≤ owner)
    (arg : s 1 = .ref owner []) (held : s owner = reportConfig c rest) (unset : s slot = .released)
    (nonzero : 0 < address) (word : address < 2^64) (aligned : address % 8 = 0) (masked : Nat.land address 7 = 0) :
    ∃ out, run w assumptionsCode fuel 0 s = some out ∧ out 0 = expectedVec c ∧ privateUpdate bound s out := by
  obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le enough
  rw [e,Nat.add_comm 29]
  refine ⟨_,assumption_program ops s extra arg held unset (by omega) nonzero word aligned masked,?_ ,
    output_private s c owner address journal wide⟩
  rw [← model_texts]
  cases journal <;> rfl

end RegexRel.OneReader.RefusalFit
