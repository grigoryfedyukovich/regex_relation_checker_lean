module

public import RegexRel.RustOwnedPartition

@[expose] public section

namespace RegexRel.RustOwnedPartitionReuse

open RustOwnedStorage RustOwnedPartition

universe u
variable {T : Type u}

/-- The unwritten scratch gap may retain arbitrary non-owning payload. -/
def vacantView (done left rightRev remaining : List T) (holes : List (Option T))
    (extra : List (Cell T)) (compared : List T) : State T :=
  ⟨⟨releasedSlots done ++ liveSlots remaining,
      liveSlots left ++ holes.map Cell.vacant ++ liveSlots rightRev ++ extra⟩,
    done.length, left.length, compared⟩

private theorem vacantView_read (done left rightRev : List T) (value : T) (tail : List T)
    (holes : List (Option T)) (extra : List (Cell T)) (compared : List T) :
    (vacantView done left rightRev (value :: tail) holes extra compared).buffer.input[
      (vacantView done left rightRev (value :: tail) holes extra compared).scanned]? =
      some (.live value) := by
  simpa only [vacantView, liveSlots, List.map_cons, releasedSlots_length] using
    get_at_append_head (releasedSlots done) (Cell.live value) (liveSlots tail)

private theorem step_false_view (whole : Nat)
    (done left rightRev : List T) (value : T) (tail : List T)
    (holes : List (Option T)) (hole : Option T) (extra : List (Cell T)) (compared : List T)
    (lengthHoles : holes.length = tail.length)
    (size : whole = done.length + (value :: tail).length) :
    step whole false (vacantView done left rightRev (value :: tail) (holes ++ [hole]) extra compared) =
      some (vacantView (done ++ [value]) left (value :: rightRev) tail holes extra compared) := by
  have hs :
      (vacantView done left rightRev (value :: tail) (holes ++ [hole]) extra compared).buffer.input[done.length]? =
        some (.live value) := vacantView_read done left rightRev value tail (holes ++ [hole]) extra compared
  have inputWrite :
      (vacantView done left rightRev (value :: tail) (holes ++ [hole]) extra compared).buffer.input.set
          done.length (.vacant (some value)) =
        releasedSlots (done ++ [value]) ++ liveSlots tail := by
    simp [vacantView, liveSlots, releasedSlots, List.append_assoc,
      set_at_append_head (releasedSlots done) (Cell.live value)
        (Cell.vacant (some value)) (liveSlots tail)]
  have destination : whole - 1 - done.length + left.length = left.length + tail.length := by
    simp only [List.length_cons] at size
    omega
  have scratchShape :
      (vacantView done left rightRev (value :: tail) (holes ++ [hole]) extra compared).buffer.scratch =
        (liveSlots left ++ holes.map Cell.vacant) ++
          .vacant hole :: (liveSlots rightRev ++ extra) := by
    simp only [vacantView, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  have hd :
      (vacantView done left rightRev (value :: tail) (holes ++ [hole]) extra compared).buffer.scratch[
        left.length + tail.length]? = some (.vacant hole) := by
    rw [scratchShape]
    simpa [liveSlots, lengthHoles] using
      get_at_append_head (liveSlots left ++ holes.map Cell.vacant)
        (Cell.vacant hole) (liveSlots rightRev ++ extra)
  have scratchWrite :
      (vacantView done left rightRev (value :: tail) (holes ++ [hole]) extra compared).buffer.scratch.set
          (left.length + tail.length) (.live value) =
        liveSlots left ++ holes.map Cell.vacant ++
          liveSlots (value :: rightRev) ++ extra := by
    rw [scratchShape]
    simpa [liveSlots, lengthHoles, List.append_assoc] using
      set_at_append_head (liveSlots left ++ holes.map Cell.vacant)
        (Cell.vacant hole) (Cell.live value) (liveSlots rightRev ++ extra)
  have moved := moveToScratch_of_cells
    (vacantView done left rightRev (value :: tail) (holes ++ [hole]) extra compared).buffer
    done.length (left.length + tail.length) value hole hs hd
  change
    (match moveToScratch (vacantView done left rightRev (value :: tail) (holes ++ [hole]) extra compared).buffer
        done.length (whole - 1 - done.length + left.length) with
    | none => none
    | some buffer => some (⟨buffer, done.length + 1, left.length, compared⟩ : State T)) =
      some (vacantView (done ++ [value]) left (value :: rightRev) tail holes extra compared)
  rw [destination, moved, inputWrite, scratchWrite]
  simp only [vacantView, List.length_append, List.length_singleton]
private theorem step_true_view (whole : Nat)
    (done left rightRev : List T) (value : T) (tail : List T)
    (holes : List (Option T)) (hole : Option T) (extra : List (Cell T)) (compared : List T)
    (_lengthHoles : holes.length = tail.length)
    (_size : whole = done.length + (value :: tail).length) :
    step whole true (vacantView done left rightRev (value :: tail) (hole :: holes) extra compared) =
      some (vacantView (done ++ [value]) (left ++ [value]) rightRev tail holes extra compared) := by
  have hs :
      (vacantView done left rightRev (value :: tail) (hole :: holes) extra compared).buffer.input[done.length]? =
        some (.live value) := vacantView_read done left rightRev value tail (hole :: holes) extra compared
  have inputWrite :
      (vacantView done left rightRev (value :: tail) (hole :: holes) extra compared).buffer.input.set
          done.length (.vacant (some value)) =
        releasedSlots (done ++ [value]) ++ liveSlots tail := by
    simp [vacantView, liveSlots, releasedSlots, List.append_assoc,
      set_at_append_head (releasedSlots done) (Cell.live value)
        (Cell.vacant (some value)) (liveSlots tail)]
  have scratchShape :
      (vacantView done left rightRev (value :: tail) (hole :: holes) extra compared).buffer.scratch =
        liveSlots left ++ .vacant hole ::
          (holes.map Cell.vacant ++ liveSlots rightRev ++ extra) := by
    simp only [vacantView, List.map_cons, List.cons_append, List.append_assoc]
  have hd :
      (vacantView done left rightRev (value :: tail) (hole :: holes) extra compared).buffer.scratch[
        left.length]? = some (.vacant hole) := by
    rw [scratchShape]
    simpa [liveSlots] using
      get_at_append_head (liveSlots left) (Cell.vacant hole)
        (holes.map Cell.vacant ++ liveSlots rightRev ++ extra)
  have scratchWrite :
      (vacantView done left rightRev (value :: tail) (hole :: holes) extra compared).buffer.scratch.set
          left.length (.live value) =
        liveSlots (left ++ [value]) ++ holes.map Cell.vacant ++
          liveSlots rightRev ++ extra := by
    rw [scratchShape]
    simpa [liveSlots, List.append_assoc] using
      set_at_append_head (liveSlots left) (Cell.vacant hole) (Cell.live value)
        (holes.map Cell.vacant ++ liveSlots rightRev ++ extra)
  have moved := moveToScratch_of_cells
    (vacantView done left rightRev (value :: tail) (hole :: holes) extra compared).buffer
    done.length left.length value hole hs hd
  change
    (match moveToScratch (vacantView done left rightRev (value :: tail) (hole :: holes) extra compared).buffer
        done.length left.length with
    | none => none
    | some buffer => some (⟨buffer, done.length + 1, left.length + 1, compared⟩ : State T)) =
      some (vacantView (done ++ [value]) (left ++ [value]) rightRev tail holes extra compared)
  rw [moved, inputWrite, scratchWrite]
  simp only [vacantView, List.length_append, List.length_singleton]


private theorem step_vacantView (whole : Nat) (towardsLeft : Bool)
    (done left rightRev : List T) (value : T) (tail : List T)
    (holes : List (Option T)) (extra : List (Cell T)) (compared : List T)
    (gap : holes.length = (value :: tail).length)
    (size : whole = done.length + (value :: tail).length) :
    ∃ rest : List (Option T), rest.length = tail.length ∧
      step whole towardsLeft (vacantView done left rightRev (value :: tail) holes extra compared) =
        some (vacantView (done ++ [value])
          (if towardsLeft then left ++ [value] else left)
          (if towardsLeft then rightRev else value :: rightRev)
          tail rest extra compared) := by
  cases towardsLeft with
  | true =>
      cases holes with
      | nil => simp at gap
      | cons hole rest =>
          have len : rest.length = tail.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using gap
          exact ⟨rest, len, step_true_view whole done left rightRev value tail rest hole extra compared len size⟩
  | false =>
      rcases List.eq_nil_or_concat holes with empty | ⟨rest, hole, shape⟩
      · simp [empty] at gap
      · subst holes
        have len : rest.length = tail.length := by
          simpa only [List.concat_eq_append, List.length_append, List.length_singleton,
            List.length_cons, List.length_nil, Nat.zero_add, Nat.add_right_cancel_iff] using gap
        refine ⟨rest, len, ?_⟩
        simpa only [List.concat_eq_append, Bool.false_eq_true, ↓reduceIte] using
          step_false_view whole done left rightRev value tail rest hole extra compared len size

private theorem scan_vacantView (decide : T → Bool) (whole : Nat)
    (done left rightRev entries tail : List T) (holes : List (Option T)) (extra : List (Cell T))
    (compared : List T)
    (balanced : done.length = left.length + rightRev.length)
    (size : whole = done.length + (entries ++ tail).length)
    (gap : holes.length = (entries ++ tail).length) :
    ∃ rest : List (Option T), rest.length = tail.length ∧
    scan decide whole entries.length
        (vacantView done left rightRev (entries ++ tail) holes extra compared) =
      some (vacantView (done ++ entries) (left ++ entries.filter decide)
        ((entries.filter (fun value => !decide value)).reverse ++ rightRev)
        tail rest extra (compared ++ entries)) := by
  induction entries generalizing done left rightRev compared holes with
  | nil =>
      exact ⟨holes, gap, by simp [scan]⟩
  | cons value entries ih =>
      have nextSize : whole = (done ++ [value]).length + (entries ++ tail).length := by
        simp only [List.length_append, List.length_cons] at size
        simp only [List.length_append, List.length_singleton]
        omega
      cases decision : decide value with
      | false =>
          have nextBalanced :
              (done ++ [value]).length = left.length + (value :: rightRev).length := by
            calc
              (done ++ [value]).length = done.length + 1 := by
                simp only [List.length_append, List.length_singleton]
              _ = (left.length + rightRev.length) + 1 :=
                congrArg (fun n : Nat => n + 1) balanced
              _ = left.length + (value :: rightRev).length := by
                simp only [List.length_cons, Nat.add_assoc]
          obtain ⟨nextHoles, nextGap, moved⟩ :=
            step_vacantView whole false done left rightRev value (entries ++ tail)
              holes extra compared gap size
          have nextGap' : nextHoles.length = (entries ++ tail).length := nextGap
          obtain ⟨rest, restGap, continued⟩ := ih (holes := nextHoles) (done := done ++ [value])
            (left := left) (rightRev := value :: rightRev) (compared := compared ++ [value])
            nextBalanced nextSize nextGap'
          refine ⟨rest, restGap, ?_⟩
          change
            (match
              (vacantView done left rightRev (value :: (entries ++ tail)) holes extra compared).buffer.input[
                (vacantView done left rightRev (value :: (entries ++ tail)) holes extra compared).scanned]? with
            | some (.live current) =>
                match step whole (decide current)
                    (vacantView done left rightRev (value :: (entries ++ tail)) holes extra compared) with
                | none => none
                | some next =>
                    scan decide whole entries.length
                      { next with compared := compared ++ [current] }
            | _ => none) = _
          simp only [
            vacantView_read done left rightRev value (entries ++ tail) holes extra compared,
            decision, moved]
          change scan decide whole entries.length
              (vacantView (done ++ [value]) left (value :: rightRev) (entries ++ tail)
                nextHoles extra (compared ++ [value])) = _
          simpa [decision, List.append_assoc] using continued
      | true =>
          have nextBalanced :
              (done ++ [value]).length = (left ++ [value]).length + rightRev.length := by
            calc
              (done ++ [value]).length = done.length + 1 := by
                simp only [List.length_append, List.length_singleton]
              _ = (left.length + rightRev.length) + 1 :=
                congrArg (fun n : Nat => n + 1) balanced
              _ = (left.length + 1) + rightRev.length := Nat.add_right_comm _ _ _
              _ = (left ++ [value]).length + rightRev.length := by
                simp only [List.length_append, List.length_singleton]
          obtain ⟨nextHoles, nextGap, moved⟩ :=
            step_vacantView whole true done left rightRev value (entries ++ tail)
              holes extra compared gap size
          have nextGap' : nextHoles.length = (entries ++ tail).length := nextGap
          obtain ⟨rest, restGap, continued⟩ := ih (holes := nextHoles) (done := done ++ [value])
            (left := left ++ [value]) (rightRev := rightRev) (compared := compared ++ [value])
            nextBalanced nextSize nextGap'
          refine ⟨rest, restGap, ?_⟩
          change
            (match
              (vacantView done left rightRev (value :: (entries ++ tail)) holes extra compared).buffer.input[
                (vacantView done left rightRev (value :: (entries ++ tail)) holes extra compared).scanned]? with
            | some (.live current) =>
                match step whole (decide current)
                    (vacantView done left rightRev (value :: (entries ++ tail)) holes extra compared) with
                | none => none
                | some next =>
                    scan decide whole entries.length
                      { next with compared := compared ++ [current] }
            | _ => none) = _
          simp only [
            vacantView_read done left rightRev value (entries ++ tail) holes extra compared,
            decision, moved]
          change scan decide whole entries.length
              (vacantView (done ++ [value]) (left ++ [value]) rightRev (entries ++ tail)
                nextHoles extra (compared ++ [value])) = _
          simpa [decision, List.append_assoc] using continued


theorem runOn_vacant_view (less : T → T → Bool) (pivot : T) (pivotGoesLeft : Bool)
    (front back : List T) (holes : List (Option T)) (extra : List (Cell T))
    (gap : holes.length = (front ++ pivot :: back).length) :
    let entries := front ++ pivot :: back
    runOn less front.length pivotGoesLeft
        ⟨liveSlots entries, holes.map Cell.vacant ++ extra⟩ =
      some (resultView (RustStablePartition.partition less pivot pivotGoesLeft front back)
        extra) := by
  dsimp only
  let entries := front ++ pivot :: back
  let whole := entries.length
  let decide := fun value => less value pivot
  let leftFront := front.filter decide
  let rightFront := (front.filter (fun value => !decide value)).reverse
  let leftPivot := if pivotGoesLeft then leftFront ++ [pivot] else leftFront
  let rightPivot := if pivotGoesLeft then rightFront else pivot :: rightFront
  let leftFinal := leftPivot ++ back.filter decide
  let rightFinal := (back.filter (fun value => !decide value)).reverse ++ rightPivot
  have frontBalance : front.length = leftFront.length + rightFront.length := by
    simpa only [leftFront, rightFront, List.length_reverse] using filter_lengths decide front
  have pivotBalance : (front ++ [pivot]).length = leftPivot.length + rightPivot.length := by
    cases pivotGoesLeft with
    | false =>
        change (front ++ [pivot]).length =
          leftFront.length + (pivot :: rightFront).length
        calc
          (front ++ [pivot]).length = front.length + 1 := by
            simp only [List.length_append, List.length_singleton]
          _ = (leftFront.length + rightFront.length) + 1 :=
            congrArg (fun n : Nat => n + 1) frontBalance
          _ = leftFront.length + (pivot :: rightFront).length := by
            simp only [List.length_cons, Nat.add_assoc]
    | true =>
        change (front ++ [pivot]).length =
          (leftFront ++ [pivot]).length + rightFront.length
        calc
          (front ++ [pivot]).length = front.length + 1 := by
            simp only [List.length_append, List.length_singleton]
          _ = (leftFront.length + rightFront.length) + 1 :=
            congrArg (fun n : Nat => n + 1) frontBalance
          _ = (leftFront.length + 1) + rightFront.length :=
            Nat.add_right_comm _ _ _
          _ = (leftFront ++ [pivot]).length + rightFront.length := by
            simp only [List.length_append, List.length_singleton]
  have finalBalance : ((front ++ [pivot]) ++ back).length =
      leftFinal.length + rightFinal.length := by
    have backBalance := filter_lengths decide back
    simp only [leftFinal, rightFinal, List.length_append, List.length_reverse]
    simp only [List.length_append] at pivotBalance
    omega
  obtain ⟨frontGap, frontLength, initialScan⟩ :=
    scan_vacantView decide whole [] [] [] front (pivot :: back) holes extra [] rfl
      (by simp only [List.length_nil, Nat.zero_add]; rfl) gap
  simp only [List.nil_append, List.append_nil] at initialScan
  obtain ⟨pivotGap, pivotLength, pivotStep⟩ :=
    step_vacantView whole pivotGoesLeft front leftFront rightFront pivot back frontGap
      extra front frontLength (by simp [whole, entries])
  have size : whole = (front ++ [pivot]).length + (back ++ []).length := by
    simp only [whole, entries, List.length_append, List.length_cons, List.length_nil]
    omega
  obtain ⟨endGap, emptyLength, lastScan⟩ :=
    scan_vacantView decide whole (front ++ [pivot]) leftPivot rightPivot back [] pivotGap
      extra front pivotBalance size (by simpa only [List.append_nil] using pivotLength)
  have emptyGap : endGap = [] := by
    cases endGap with
    | nil => rfl
    | cons first rest => simp at emptyLength
  subst endGap
  simp only [List.append_nil] at lastScan
  have finished : finish (vacantView ((front ++ [pivot]) ++ back) leftFinal rightFinal [] []
      extra (front ++ back)) = _ :=
    finish_view ((front ++ [pivot]) ++ back) leftFinal rightFinal extra (front ++ back) finalBalance
  have observed : (liveSlots entries)[front.length]? = some (.live pivot) := by
    simp only [entries, liveSlots, List.map_append, List.map_cons]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero]
  have space : (liveSlots entries).length ≤
      (holes.map (Cell.vacant (T := T)) ++ extra).length := by
    simp only [liveSlots_length, List.length_append, List.length_map]
    rw [show holes.length = entries.length from gap]
    omega
  have remaining : whole - front.length - 1 = back.length := by
    simp only [whole, entries, List.length_append, List.length_cons]
    omega
  have initial :
      (⟨⟨liveSlots entries, holes.map Cell.vacant ++ extra⟩,
        0, 0, []⟩ : State T) = vacantView [] [] [] entries holes extra [] := by
    simp [vacantView, liveSlots, releasedSlots]
  change runOn less front.length pivotGoesLeft
      ⟨liveSlots entries, holes.map Cell.vacant ++ extra⟩ = _
  unfold runOn
  dsimp only
  rw [ite_eq_left space, observed]
  simp only [liveSlots_length]
  change (match scan decide whole front.length
      ⟨⟨liveSlots entries, holes.map Cell.vacant ++ extra⟩,
        0, 0, []⟩ with
    | none => none
    | some beforePivot =>
        match step whole pivotGoesLeft beforePivot with
        | none => none
        | some withPivot =>
            match scan decide whole (whole - front.length - 1) withPivot with
            | none => none
            | some scanned => finish scanned) = _
  let afterBack : Option (State T) → Option (State T) :=
    fun result =>
      match result with
      | none => none
      | some scanned => finish scanned
  let afterPivot : Option (State T) → Option (State T) :=
    fun result =>
      match result with
      | none => none
      | some withPivot =>
          afterBack (scan decide whole (whole - front.length - 1) withPivot)
  let afterFront : Option (State T) → Option (State T) :=
    fun result =>
      match result with
      | none => none
      | some beforePivot =>
          afterPivot (step whole pivotGoesLeft beforePivot)
  have initialized :=
    (congrArg (scan decide whole front.length) initial).trans initialScan
  have tailScanned :=
    (congrArg
      (fun count : Nat =>
        scan decide whole count
          (vacantView (front ++ [pivot]) leftPivot rightPivot back pivotGap extra front))
      remaining).trans lastScan
  have tailFinished :=
    (congrArg afterBack tailScanned).trans finished
  have pivotFinished :=
    (congrArg afterPivot pivotStep).trans tailFinished
  have allFinished :=
    (congrArg afterFront initialized).trans pivotFinished
  refine allFinished.trans ?_
  apply congrArg some
  have semanticLeft :
      (RustStablePartition.partition less pivot pivotGoesLeft front back).left = leftFinal := by
    rw [RustStablePartition.partition_left]
    cases pivotGoesLeft <;>
      simp [leftFinal, leftPivot, leftFront, decide, List.append_assoc]
  have semanticRightRev :
      (RustStablePartition.partition less pivot pivotGoesLeft front back).rightScratchRev =
        rightFinal := by
    cases pivotGoesLeft <;>
      simp [RustStablePartition.partition, RustStablePartition.scan_rightRev,
        RustStablePartition.step, RustStablePartition.initial,
        rightFinal, rightPivot, rightFront, decide, List.append_assoc]
  have semanticOutput :
      (RustStablePartition.partition less pivot pivotGoesLeft front back).output =
        leftFinal ++ rightFinal.reverse := by
    calc
      (RustStablePartition.partition less pivot pivotGoesLeft front back).output =
          (RustStablePartition.partition less pivot pivotGoesLeft front back).left ++
            (RustStablePartition.partition less pivot pivotGoesLeft front back).rightScratchRev.reverse := rfl
      _ = leftFinal ++ rightFinal.reverse :=
        congrArg₂ List.append semanticLeft (congrArg List.reverse semanticRightRev)
  simp only [resultView, semanticOutput, semanticLeft, semanticRightRev,
    RustStablePartition.partition_scanned,
    RustStablePartition.partition_numLeft_eq_left_length,
    RustStablePartition.partition_compared, List.length_append, List.length_singleton]



private theorem vacant_payloads (slots : List (Cell T))
    (vacant : RustOwnedBulk.allVacant slots = true) :
    ∃ holes : List (Option T), slots = holes.map Cell.vacant := by
  induction slots with
  | nil => exact ⟨[], rfl⟩
  | cons cell rest ih =>
      cases cell with
      | live value => simp [RustOwnedBulk.allVacant] at vacant
      | vacant payload =>
          have tail : RustOwnedBulk.allVacant rest = true := by
            simpa [RustOwnedBulk.allVacant, Cell.owned] using vacant
          obtain ⟨holes, rfl⟩ := ih tail
          exact ⟨payload :: holes, rfl⟩

theorem runOn_allVacant_view (less : T → T → Bool) (pivot : T) (pivotGoesLeft : Bool)
    (front back : List T) (scratch extra : List (Cell T))
    (length : scratch.length = (front ++ pivot :: back).length)
    (vacant : RustOwnedBulk.allVacant scratch = true) :
    runOn less front.length pivotGoesLeft ⟨liveSlots (front ++ pivot :: back), scratch ++ extra⟩ =
      some (resultView (RustStablePartition.partition less pivot pivotGoesLeft front back) extra) := by
  obtain ⟨holes, rfl⟩ := vacant_payloads scratch vacant
  exact runOn_vacant_view less pivot pivotGoesLeft front back holes extra
    (by simpa only [List.length_map] using length)

theorem resultView_scratch_frame (less : T → T → Bool) (pivot : T) (direction : Bool)
    (front back : List T) (extra : List (Cell T)) :
    let entries := front ++ pivot :: back
    let result := resultView (RustStablePartition.partition less pivot direction front back) extra
    result.buffer.scratch.length = entries.length + extra.length ∧
    projectSlots (result.buffer.scratch.take entries.length) = List.replicate entries.length none ∧
    result.buffer.scratch.drop entries.length = extra := by
  dsimp only
  let semantic := RustStablePartition.partition less pivot direction front back
  have activeLength : (releasedSlots (semantic.left ++ semantic.rightScratchRev)).length =
      (front ++ pivot :: back).length := by
    rw [releasedSlots_length]
    exact partition_storage_length less pivot direction front back
  change (_ ++ extra).length = _ ∧ projectSlots ((_ ++ extra).take _) = _ ∧ (_ ++ extra).drop _ = _
  rw [List.length_append, ← activeLength, List.take_append_length, List.drop_append_length,
    project_releasedSlots, releasedSlots_length]
  exact ⟨rfl, rfl, rfl⟩

private theorem liveValues (values : List T) :
    (projectSlots (liveSlots values)).filterMap id = values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      change value :: (projectSlots (liveSlots values)).filterMap id = value :: values
      exact congrArg (List.cons value) ih

private theorem vacantValues (holes : List (Option T)) :
    (projectSlots (holes.map Cell.vacant)).filterMap id = [] := by
  induction holes with
  | nil => rfl
  | cons hole holes ih => exact ih

theorem resultView_owned_perm (less : T → T → Bool) (pivot : T) (direction : Bool)
    (front back : List T) (holes : List (Option T)) (extra : List (Cell T)) :
    let result := resultView (RustStablePartition.partition less pivot direction front back) extra
    result.buffer.owned.Perm (⟨liveSlots (front ++ pivot :: back),
      holes.map Cell.vacant ++ extra⟩ : Buffer T).owned := by
  dsimp only [resultView, Buffer.owned, Buffer.project, RustMergeSlots.Buffer.owned]
  simp only [RustOwnedBulk.projectSlots_append, List.filterMap_append, liveValues, vacantValues,
    List.nil_append]
  have releasedEmpty (values : List T) : (projectSlots (releasedSlots values)).filterMap id = [] := by
    induction values with
    | nil => rfl
    | cons value values ih => exact ih
  rw [releasedEmpty, List.nil_append]
  exact (RustQuickSortRecursiveEval.partition_output_perm_represented
    less pivot direction front back).append_right _

theorem runOn_fresh_view (less : T → T → Bool) (pivot : T) (direction : Bool)
    (front back : List T) (extra : List (Cell T)) :
    let entries := front ++ pivot :: back
    runOn less front.length direction
      ⟨liveSlots entries, List.replicate entries.length (.vacant none) ++ extra⟩ =
      some (resultView (RustStablePartition.partition less pivot direction front back) extra) := by
  simpa only [List.map_replicate] using
    runOn_vacant_view less pivot direction front back
      (List.replicate (front ++ pivot :: back).length none) extra List.length_replicate

end RegexRel.RustOwnedPartitionReuse
