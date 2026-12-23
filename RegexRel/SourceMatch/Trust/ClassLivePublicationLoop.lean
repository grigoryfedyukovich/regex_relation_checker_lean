module

public import RegexRel.SourceMatch.Trust.SetPrimitive

/-! Emit publication intervals one at a time. Each accepted interval is
passed to the push callback before the next pair or removal is visited.
The decoded set operations still determine bounds, skips and advances. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassLivePublicationLoop

open MatchRelA3Charset (IntersectProgram SubtractProgram SetFault)
open RustCharsetPrimitives (u32Max)

abbrev Push (α : Type) := Nat → Interval → (Unit → α) → α
abbrev Done (α : Type) := Nat → List Interval → α

def write (push : Push α) (done : Done α) : List Interval → Nat → List Interval → α
  | [], index, accumulated => done index accumulated
  | row :: more, index, accumulated =>
    push index row fun _ => write push done more (index+1) (row :: accumulated)

theorem write_append (push : Push α) (done : Done α) (first last : List Interval)
    (index : Nat) (accumulated : List Interval) :
    write push done (first ++ last) index accumulated =
      write push (fun n rows => write push done last n rows) first index accumulated := by
  induction first generalizing index accumulated with
  | nil => rfl
  | cons row tail ih =>
    rw [List.cons_append,write,write,ih]

def pushes (charge : Nat → (Unit → α) → α) (tail : Unit → α) : Nat → Nat → α
  | _, 0 => tail ()
  | index, count+1 => charge index fun _ => pushes charge tail (index+1) count

theorem write_count (charge : Nat → (Unit → α) → α) (done : Done α)
    (selected : List Interval) (index : Nat) (accumulated : List Interval) :
    write (fun n _ next => charge n next) done selected index accumulated =
      pushes charge (fun _ => done (index + selected.length) (selected.reverse ++ accumulated))
        index selected.length := by
  induction selected generalizing index accumulated with
  | nil => simp [write,pushes]
  | cons row rest ih =>
    rw [write,ih,List.length_cons,pushes]
    congr 1
    funext _
    simp [Nat.add_right_comm,Nat.add_assoc,List.reverse_cons,List.append_assoc]

def overlap (program : IntersectProgram) (push : Push α) (done : Done α)
    (left right : List Interval) (index : Nat) (accumulated : List Interval) : α :=
  match left,right with
  | [],_ | _,[] => done index accumulated
  | a :: as, b :: bs =>
    let interval := program.span a b
    let emit := if program.emitInclusive then decide (interval.lo ≤ interval.hi)
      else decide (interval.lo < interval.hi)
    if program.advanceLeft a b then
      if emit then
        push index interval fun _ => overlap program push done as (b::bs) (index+1) (interval::accumulated)
      else overlap program push done as (b::bs) index accumulated
    else
      if emit then
        push index interval fun _ => overlap program push done (a::as) bs (index+1) (interval::accumulated)
      else overlap program push done (a::as) bs index accumulated
termination_by left.length + right.length
decreasing_by all_goals simp only [List.length_cons]; omega

theorem overlap_exact (program : IntersectProgram) (push : Push α) (done : Done α)
    (left right : List Interval) (index : Nat) (accumulated : List Interval) :
    overlap program push done left right index accumulated =
      write push done (program.walk left right) index accumulated := by
  let size := left.length + right.length
  have measured : left.length + right.length = size := rfl
  clear_value size
  induction size using Nat.strong_induction_on generalizing left right index accumulated with
  | ind size ih =>
    cases left with
    | nil => rw [overlap.eq_def,IntersectProgram.walk.eq_def]; rfl
    | cons a as =>
      cases right with
      | nil => rw [overlap.eq_def,IntersectProgram.walk.eq_def]; rfl
      | cons b bs =>
        have smallerLeft : as.length + (b::bs).length < size := by
          simp only [List.length_cons] at measured ⊢
          omega
        have smallerRight : (a::as).length + bs.length < size := by
          simp only [List.length_cons] at measured ⊢
          omega
        rw [overlap.eq_def,IntersectProgram.walk.eq_def]
        dsimp only
        cases advance : program.advanceLeft a b
        · simp only [Bool.false_eq_true,ite_false,IntersectProgram.emit]
          generalize (if program.emitInclusive then decide ((program.span a b).lo ≤ (program.span a b).hi)
            else decide ((program.span a b).lo < (program.span a b).hi)) = keep
          cases keep
          · simpa only [Bool.false_eq_true,ite_false] using
              ih _ smallerRight (a::as) bs index accumulated rfl
          · simp only [ite_true,write]
            congr 1
            funext _
            exact ih _ smallerRight (a::as) bs (index+1) (program.span a b :: accumulated) rfl
        · simp only [ite_true,IntersectProgram.emit]
          generalize (if program.emitInclusive then decide ((program.span a b).lo ≤ (program.span a b).hi)
            else decide ((program.span a b).lo < (program.span a b).hi)) = keep
          cases keep
          · simpa only [Bool.false_eq_true,ite_false] using
              ih _ smallerLeft as (b::bs) index accumulated rfl
          · simp only [ite_true,write]
            congr 1
            funext _
            exact ih _ smallerLeft as (b::bs) (index+1) (program.span a b :: accumulated) rfl

def removeScan (program : SubtractProgram) (push : Push α) (done : Done α) (bad : SetFault → α)
    (ceiling ending : Nat) : Nat → List Interval → Nat → List Interval → α
  | cursor, [], index, accumulated =>
    write push done (SubtractProgram.tail cursor ending) index accumulated
  | cursor, removed :: rest, index, accumulated =>
    let low := program.removedLower.read removed
    let high := program.removedUpper.read removed
    if high < cursor ∨ ending < low then
      removeScan program push done bad ceiling ending cursor rest index accumulated
    else
      match program.cut cursor low with
      | .error err => bad err
      | .ok produced =>
        write push (fun n prior =>
          let next := max cursor (min ceiling (high + program.saturatingAddend))
          if ending < next then write push done (SubtractProgram.tail next ending) n prior
          else removeScan program push done bad ceiling ending next rest n prior) produced index accumulated

theorem remove_scan_exact (im : SetPrimitive.Image mir) (ceiling ending cursor : Nat)
    (remove : List Interval) :
    ∃ rows,
      im.program.subtract.scan ceiling ending cursor remove = .ok rows ∧
      ∀ {α : Type} (push : Push α) (done : Done α) (bad : SetFault → α) (index : Nat)
        (accumulated : List Interval),
        removeScan im.program.subtract push done bad ceiling ending cursor remove index accumulated =
          write push done rows index accumulated := by
  let p := im.program.subtract
  induction remove generalizing cursor with
  | nil => exact ⟨_,rfl,fun _ _ _ _ _ => rfl⟩
  | cons row rest ih =>
    let low := p.removedLower.read row
    let high := p.removedUpper.read row
    by_cases skip : high < cursor ∨ ending < low
    · obtain ⟨rows,read,same⟩ := ih cursor
      refine ⟨rows,?_,?_⟩
      · rw [SubtractProgram.scan]
        change (if high < cursor ∨ ending < low then p.scan ceiling ending cursor rest else _) = _
        rw [ite_eq_left skip,read]
      · intro α push done bad index accumulated
        rw [removeScan]
        change (if high < cursor ∨ ending < low then _ else _) = _
        rw [ite_eq_left skip]
        exact same push done bad index accumulated
    · obtain ⟨first,emitted⟩ : ∃ rows, p.cut cursor low = .ok rows := by
        by_cases inFront : cursor < low
        · exact ⟨_,SetPrimitive.cut_succeeds im cursor low inFront⟩
        · exact ⟨[],by simp [SubtractProgram.cut,inFront]⟩
      let next := max cursor (min ceiling (high + p.saturatingAddend))
      obtain ⟨remaining,read,same⟩ := ih next
      let tail := if ending < next then SubtractProgram.tail next ending else remaining
      refine ⟨first ++ tail,?_,?_⟩
      · rw [SubtractProgram.scan]
        change (if high < cursor ∨ ending < low then _ else do
          let produced ← p.cut cursor low
          let rest ← if ending < next then .ok (SubtractProgram.tail next ending)
            else p.scan ceiling ending next rest
          return produced ++ rest) = _
        rw [ite_eq_right skip,emitted]
        simp only [Bind.bind,Except.bind,Pure.pure,Except.pure]
        unfold tail
        have found : p.scan ceiling ending next rest = .ok remaining := read
        rw [found]
        split <;> rfl
      · intro α push done bad index accumulated
        rw [removeScan]
        change (if high < cursor ∨ ending < low then _ else
          match p.cut cursor low with
          | .error err => bad err
          | .ok produced => write push (fun n prior =>
              if ending < next then write push done (SubtractProgram.tail next ending) n prior
              else removeScan p push done bad ceiling ending next rest n prior) produced index accumulated) = _
        rw [ite_eq_right skip,emitted,write_append]
        change write push (fun n prior => if ending < next then
          write push done (SubtractProgram.tail next ending) n prior
          else removeScan p push done bad ceiling ending next rest n prior) first index accumulated =
          write push (fun n prior => write push done tail n prior) first index accumulated
        apply congrArg (fun cont => write push cont first index accumulated)
        funext n prior
        unfold tail
        split
        · rfl
        · exact same push done bad n prior

def subtract (program : SubtractProgram) (push : Push α) (done : Done α) (bad : SetFault → α)
    (removed : List Interval) : List Interval → Nat → List Interval → α
  | [], index, accumulated => done index accumulated
  | row :: more, index, accumulated =>
    removeScan program push (fun n prior => subtract program push done bad removed more n prior)
      bad u32Max (program.sourceEnd.read row) (program.initial.read row) removed index accumulated

theorem subtract_exact (im : SetPrimitive.Image mir) (source removed : List Interval) :
    ∃ rows, im.program.subtract.execute source removed = .ok rows ∧
      ∀ {α : Type} (push : Push α) (done : Done α) (bad : SetFault → α) (index : Nat)
        (accumulated : List Interval),
        subtract im.program.subtract push done bad removed source index accumulated =
          write push done rows index accumulated := by
  let p := im.program.subtract
  suffices ∃ parts,
      source.mapM (fun r => p.scan u32Max (p.sourceEnd.read r) (p.initial.read r) removed) = .ok parts ∧
      ∀ {α : Type} (push : Push α) (done : Done α) (bad : SetFault → α) (index : Nat)
        (accumulated : List Interval),
        subtract p push done bad removed source index accumulated = write push done parts.flatten index accumulated by
    obtain ⟨parts,read,same⟩ := this
    refine ⟨parts.flatten,?_,same⟩
    unfold SubtractProgram.execute
    rw [read]
    rfl
  induction source with
  | nil => exact ⟨[],rfl,fun _ _ _ _ _ => rfl⟩
  | cons row rest ih =>
    obtain ⟨first,current,step⟩ := remove_scan_exact im u32Max (p.sourceEnd.read row) (p.initial.read row) removed
    obtain ⟨parts,read,later⟩ := ih
    refine ⟨first :: parts,?_,?_⟩
    · have found : p.scan u32Max (p.sourceEnd.read row) (p.initial.read row) removed = .ok first := current
      simp [List.mapM_cons,found,read,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · intro α push done bad index accumulated
      rw [subtract,step,List.flatten_cons,write_append]
      congr 1
      funext n prior
      exact later push done bad n prior

end RegexRel.SourceMatch.Trust.ClassLivePublicationLoop
