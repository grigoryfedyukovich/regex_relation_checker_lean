module

public import RegexRel.SourceMatch.Trust.ClassCleanup

/-! The class scanner's successful item stream reaches a checked
`CharSet::union` reservation for each committed unit or range. The amount is
the sum of the *current* and incoming vector lengths. It uses normalized
output from the preceding union, so a previous merge may reduce the next
request. Publication reuses the checked clip and complement bodies. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassAllocation

open PublicPin (pin30035)
open MatchRelA3Charset (pinnedUnion classSlots)
open RustCharsetPrimitives (u32Max)
open RegexSourceLanguage (ClassItem Policy)
open MatchRelB2MirEndpoint (Address)
open RustParserClass (ClassWalk)

structure Site where
  leftLength : String
  rightLength : String
  sum : String
  checkedSum : String
  requested : String
  reserve : String
  deriving DecidableEq

def canonical : Site :=
  ⟨"_5 = Vec::<Interval>::len(move _6) -> [return: bb1, unwind unreachable];",
   "_7 = Vec::<Interval>::len(move _8) -> [return: bb2, unwind unreachable];",
   "_9 = AddWithOverflow(copy _5, copy _7);",
   "assert(!move (_9.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _5, move _7) -> [success: bb3, unwind unreachable];",
   "_4 = move (_9.0: usize);",
   "_3 = Vec::<Interval>::with_capacity(move _4) -> [return: bb4, unwind unreachable];"⟩

def candidate (image : List String) : Option Site := do
  let blocks ← RecursiveCleanup.readBody image pin30035
  let left ← blocks[0]?
  let right ← blocks[1]?
  let sum ← blocks[2]?
  let reserve ← blocks[3]?
  let [arithmetic] := sum.statements | none
  let [amount] := reserve.statements | none
  return ⟨left.terminator,right.terminator,arithmetic,sum.terminator,amount,reserve.terminator⟩

def decode (mir : String) : Bool :=
  let image := Artifact.rows mir
  decide (candidate image = some canonical) && pin30035.check image

theorem decode_exact {mir : String} (checked : decode mir = true) :
    candidate (Artifact.rows mir) = some canonical ∧ PublicPin.Bound pin30035 (Artifact.rows mir) := by
  unfold decode at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨extracted,pinned⟩ := checked
  exact ⟨of_decide_eq_true extracted,PublicPin.Body.check_iff.mp pinned⟩

structure Request where
  classBlock : Nat
  oldSlots : Nat
  itemSlots : Nat
  deriving DecidableEq, Repr

def Request.slots (r : Request) : Nat := r.oldSlots + r.itemSlots

def request (item : ClassItem) (acc incoming : List Interval) : Request :=
  ⟨match item with | .unit _ => 69 | .range _ _ => 65, acc.length, incoming.length⟩

inductive Refusal where
  | frame | overflow (r : Request) | limit (r : Request)
  deriving DecidableEq, Repr

def accumulate (p : ClassCompilation.Program) (limit : Nat) :
    List Interval → List (ClassItem × List Interval) → Except Refusal (List Interval × List Request)
  | acc, [] => .ok (acc,[])
  | acc, (item,incoming) :: rest => do
    let (caller,range) := ClassCompilation.frame p item
    if !caller.owned range then throw .frame else
      let cut := request item acc incoming
      if 2^64 ≤ cut.slots then throw (.overflow cut) else
        if limit < cut.slots then throw (.limit cut) else
          match p.union.run acc incoming with
          | .error _ => throw (.overflow cut)
          | .ok next =>
            let (out,trace) ← accumulate p limit next rest
            return (out,cut :: trace)

theorem accumulate_projects (p : ClassCompilation.Program) (limit : Nat)
    (items : List (ClassItem × List Interval)) (acc : List Interval) {out : List Interval}
    {trace : List Request} (ok : accumulate p limit acc items = .ok (out,trace)) :
    ClassCompilation.accumulate p acc items = some (.ok out) ∧
      ∀ r ∈ trace, r.slots < 2^64 ∧ r.slots ≤ limit := by
  induction items generalizing acc out trace with
  | nil =>
    cases ok
    exact ⟨rfl, by simp⟩
  | cons entry rest ih =>
    rcases entry with ⟨item,incoming⟩
    rw [accumulate] at ok
    let caller := (ClassCompilation.frame p item).1
    let range := (ClassCompilation.frame p item).2
    change (if !caller.owned range then _ else _) = _ at ok
    by_cases frame : caller.owned range = true
    · simp only [frame,Bool.not_true, Bool.false_eq_true, ite_false] at ok
      split at ok
      · contradiction
      rename_i word
      split at ok
      · contradiction
      rename_i room
      cases merged : p.union.run acc incoming with
      | error e => rw [merged] at ok; contradiction
      | ok next =>
        rw [merged] at ok
        dsimp only at ok
        cases h : accumulate p limit next rest with
        | error e =>
          rw [h] at ok
          cases ok
        | ok pair =>
          rcases pair with ⟨remaining,tail⟩
          rw [h] at ok
          cases ok
          obtain ⟨same, limits⟩ := ih next h
          refine ⟨?_,?_⟩
          · rw [ClassCompilation.accumulate]
            change (guard (caller.owned range) >>= _) = _
            simp [frame, merged, same, guard]
          · intro r member
            rcases List.mem_cons.mp member with rfl | inTail
            · exact ⟨Nat.lt_of_not_ge word, Nat.le_of_not_gt room⟩
            · exact limits r inTail
    · have invalid : caller.owned range = false := Bool.eq_false_iff.mpr frame
      simp only [invalid,Bool.not_false,ite_true] at ok
      contradiction

theorem sufficient (items : List (ClassItem × List Interval)) (acc : List Interval) (limit : Nat)
    (room : acc.length + classSlots (items.map Prod.snd) ≤ limit)
    (word : limit < 2^64)
    (ready : RustCharsetNormalize.Bounded u32Max acc ∧ RustIntervals.Normalized acc)
    (admitted : ∀ entry ∈ items, RustCharsetNormalize.Bounded u32Max entry.2 ∧
      RustIntervals.Normalized entry.2) :
    ∃ trace,
      accumulate ClassCompilation.canonical limit acc items =
        .ok ((items.map Prod.snd).foldl (RustCharsetUnion.union u32Max) acc,trace) := by
  induction items generalizing acc with
  | nil => exact ⟨[],rfl⟩
  | cons entry rest ih =>
    rcases entry with ⟨item,incoming⟩
    simp only [classSlots,List.map_cons,List.sum_cons] at room
    let merged := RustCharsetUnion.union u32Max acc incoming
    have reserve : acc.length + incoming.length ≤ limit := by omega
    have fit := Nat.lt_of_le_of_lt reserve word
    obtain ⟨bounds,normal,_,_,_,lengthBound⟩ := RustCharsetUnion.union_contract u32Max acc incoming
      ready.1 (admitted _ List.mem_cons_self).1 ready.2 (admitted _ List.mem_cons_self).2
    change merged.length ≤ acc.length + incoming.length at lengthBound
    have nextRoom : merged.length + classSlots (rest.map Prod.snd) ≤ limit := by
      simp only [classSlots]
      omega
    obtain ⟨tail, ran⟩ := ih merged nextRoom ⟨bounds,normal⟩
      (fun entry present => admitted entry (List.mem_cons_of_mem _ present))
    have owner : (ClassCompilation.frame ClassCompilation.canonical item).1.owned
        (ClassCompilation.frame ClassCompilation.canonical item).2 = true := by
      cases item <;> rfl
    refine ⟨request item acc incoming :: tail,?_⟩
    change (if !(ClassCompilation.frame ClassCompilation.canonical item).1.owned
        (ClassCompilation.frame ClassCompilation.canonical item).2 then _ else _) = _
    have requestFit : ¬ 2^64 ≤ (request item acc incoming).slots := Nat.not_le_of_gt fit
    have requestRoom : ¬ limit < (request item acc incoming).slots := Nat.not_lt_of_ge reserve
    rw [owner]
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,requestFit,requestRoom]
    rw [show ClassCompilation.canonical.union = pinnedUnion by rfl,
      MatchRelA3Charset.pinned_union_exact _ _ fit]
    simp [ran,merged,Bind.bind,Except.bind,Pure.pure,Except.pure]

structure Image (mir : String) where
  base : ClassCleanup.Image mir
  checked : decode mir = true

structure Published where
  ranges : List Interval
  trace : List Request

/-- A checked publication is available when every requested union buffer
fits. The reported cuts are for union reservations between already
constructed class operands and the final clip or complement. -/
def finish (im : Image mir) (a : Address) (policy : Policy) (limit : Nat)
    (invert : Bool) (walked : ClassWalk) : Option (Except Refusal Published) := do
  let base := im.base.base
  let .ok items := walked.entries.mapM (CharsetMatch.lower base a policy) | none
  let program := base.norm.classes.program
  guard (program.init == 9 && program.initEdge == 10)
  match accumulate program limit [] items with
  | .error denied => return .error denied
  | .ok (acc,trace) =>
    let .ok ranges ← CharsetMatch.publish base.ops.program base.norm.program program
      base.norm.classes.sh.program policy.alphabet invert acc | none
    return .ok ⟨ranges,trace⟩

theorem finish_projects (im : Image mir) (a : Address) (policy : Policy)
    (limit : Nat) (invert : Bool) (walked : ClassWalk) (out : Published)
    (ok : finish im a policy limit invert walked = some (.ok out)) :
    CharsetMatch.finish im.base.base a policy invert walked = some (.ok out.ranges) ∧
      ∀ requested ∈ out.trace, requested.slots < 2^64 ∧ requested.slots ≤ limit := by
  unfold finish at ok
  unfold CharsetMatch.finish
  dsimp only at ok ⊢
  generalize walked.entries.mapM (CharsetMatch.lower im.base.base a policy) = prepared at ok ⊢
  cases prepared with
  | error fault => contradiction
  | ok items =>
    dsimp only at ok ⊢
    unfold CharsetMatch.executeClass
    generalize hp : im.base.base.norm.classes.program = program at ok ⊢
    by_cases initialized : (program.init == 9 && program.initEdge == 10) = true
    · simp only [initialized, guard, ite_true, pure, Bind.bind, Option.bind_some] at ok ⊢
      cases ran : accumulate program limit [] items with
      | error denied =>
        rw [ran] at ok
        cases ok
      | ok result =>
        rcases result with ⟨acc,trace⟩
        rw [ran] at ok
        dsimp only at ok
        obtain ⟨merged,checked⟩ := accumulate_projects _ _ _ _ ran
        rw [merged]
        cases pub : CharsetMatch.publish im.base.base.ops.program im.base.base.norm.program program
            im.base.base.norm.classes.sh.program policy.alphabet invert acc with
        | none =>
          rw [pub] at ok
          cases ok
        | some set =>
          rw [pub] at ok
          dsimp only [Option.bind_some] at ok
          cases set with
          | error fault => cases ok
          | ok ranges =>
            cases ok
            exact ⟨by simp only [Option.bind_some,pub]; rfl,checked⟩
    · have failed : (program.init == 9 && program.initEdge == 10) = false := Bool.eq_false_iff.mpr initialized
      simp [failed, guard, Bind.bind, Option.bind] at ok

theorem ranges_projects (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (start limit : Nat) (invert : Bool) (walked : ClassWalk)
    (read : (ClassCleanup.entries im.base.program im.base.base.norm.classes.sh.esc
      policy s start).output = .ok (invert,walked))
    (out : Published) (ok : finish im a policy limit invert walked = some (.ok out)) :
    (ClassCleanup.ranges im.base a policy s start).output = .ok (out.ranges,walked.stop) ∧
      ∀ requested ∈ out.trace, requested.slots < 2^64 ∧ requested.slots ≤ limit := by
  obtain ⟨published,bounds⟩ := finish_projects im a policy limit invert walked out ok
  rw [(ClassCleanup.decode_exact im.base.checked).2.1,ClassCleanup.entries_output] at read
  refine ⟨?_,bounds⟩
  rw [ClassCleanup.ranges_output]
  simp [CharsetMatch.ranges,read,published]

private theorem merge_fold_slots (seen incoming : List Interval) :
    (incoming.foldl (pinnedUnion.merge.push u32Max) seen).length ≤ seen.length + incoming.length := by
  induction incoming generalizing seen with
  | nil => simp
  | cons value rest ih =>
    have step := MatchRelA3Charset.push_size_bound pinnedUnion.merge u32Max seen value
    have tail := ih (pinnedUnion.merge.push u32Max seen value)
    simp only [List.foldl_cons,List.length_cons]
    omega

/-- Every processed prefix fits the original reservation. If another
interval remains, even the append arm has room without growing the buffer. -/
theorem reserved_merge_prefix (left right : List Interval) (processed : Nat) :
    let visits := (pinnedUnion.select left right).take processed
    let live := (visits.foldl (pinnedUnion.merge.push u32Max) []).length
    live ≤ left.length + right.length ∧
      (processed < left.length + right.length → live < left.length + right.length) := by
  dsimp only
  have lengthEq : (pinnedUnion.select left right).length = left.length + right.length := by
    rw [MatchRelA3Charset.pinned_select_exact]
    exact (RustCharsetUnion.selected_perm left right).length_eq.trans List.length_append
  have taken := merge_fold_slots [] ((pinnedUnion.select left right).take processed)
  simp only [List.length_nil, Nat.zero_add, List.length_take, lengthEq] at taken
  exact ⟨taken.trans (Nat.min_le_right _ _),
    fun next => Nat.lt_of_le_of_lt (taken.trans (Nat.min_le_left _ _)) next⟩

theorem reserve_word (r : Request) (fits : r.slots < 2^64) :
    (BitVec.ofNat 64 r.oldSlots + BitVec.ofNat 64 r.itemSlots).toNat = r.slots := by
  simp [BitVec.toNat_add, Request.slots]
  exact fits

end RegexRel.SourceMatch.Trust.ClassAllocation
