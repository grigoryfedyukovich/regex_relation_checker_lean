module

public import RegexRel.SourceMatch.Trust.ScopedClass

/-! The journal at a refused closing allocation identifies the reached
class, its exact paid publication prefix, and the live interval buffers.
The proof also covers the defensive publisher failure on an arbitrary
input buffer, where only the domain requests are reachable. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.JournalPublication

open ClassLiveReceipt (Receipt follow)
open ClassPublicationTimeline (Cut Stage domainSlots pushSlots)
open ClassUnionStorage (Buffer pushCapacity)
open ClassLivePublication (alphabetRows domain_rows byCount)
open ClassLivePublicationLoop (Push Done write)
open NestedFrames (Attempt Trace)
open ParserReleases (Program)
open SiteSteps (Env)
open MatchRelA3Charset (IntersectProgram)

variable {mir : String}

def published (im : CharsetMatch.Image mir) (alphabet : Alphabet) (inv : Bool)
    (raw : List Interval) : Option (List Interval) :=
  (CharsetMatch.publish im.ops.program im.norm.program im.norm.classes.program im.norm.classes.sh.program
    alphabet inv raw).bind Except.toOption

private theorem rows_project (im : CharsetMatch.Image mir) (alphabet : Alphabet) (inv : Bool)
    (raw : List Interval) (push : Push α) (done : Done α) (bad : Unit → α) :
    ClassLivePublication.rows im inv raw (alphabetRows alphabet) push done bad =
      match published im alphabet inv raw with
      | some rows => write push done rows 0 []
      | none => bad () := by
  cases inv with
  | false =>
    unfold ClassLivePublication.rows published CharsetMatch.publish
    rw [im.norm.classes.expected]
    change (if raw.length < 2^64 ∧ (alphabetRows alphabet).length < 2^64 then
      ClassLivePublicationLoop.overlap im.ops.program.intersect push done raw (alphabetRows alphabet) 0 []
      else bad ()) = (match (ClassMatch.domain im.norm.program im.norm.classes.sh.program alphabet).map
        (SetPrimitive.intersect im.ops.program raw) |>.bind Except.toOption with
        | some out => write push done out 0 []
        | none => bad ())
    rw [domain_rows]
    simp only [Option.map_some,SetPrimitive.intersect,IntersectProgram.execute,Option.bind_some]
    split
    · rw [ClassLivePublicationLoop.overlap_exact]
      rfl
    · rfl
  | true =>
    let domain := alphabetRows alphabet
    obtain ⟨out,ran,stream⟩ := ClassLivePublicationLoop.subtract_exact im.ops domain raw
    have side : im.norm.classes.sh.program.universeRight = false := by rw [im.norm.classes.sh.expected]; rfl
    unfold ClassLivePublication.rows published CharsetMatch.publish
    rw [im.norm.classes.expected]
    change (let pair := if im.norm.classes.sh.program.universeRight then (raw,domain) else (domain,raw)
      ClassLivePublicationLoop.subtract im.ops.program.subtract push done (fun _ => bad ())
        pair.2 pair.1 0 []) =
      (match (CharsetMatch.complement im.ops.program im.norm.program im.norm.classes.sh.program alphabet raw).bind
        Except.toOption with
      | some rows => write push done rows 0 []
      | none => bad ())
    simp only [side,Bool.false_eq_true,ite_false,CharsetMatch.complement,domain_rows,Bind.bind,Option.bind_some,
      Pure.pure,SetPrimitive.subtract]
    rw [show im.ops.program.subtract.execute (alphabetRows alphabet) raw = .ok out from ran]
    exact stream push done (fun _ => bad ()) 0 []

def domainCuts (alphabet : Alphabet) (raw : Buffer) : List Cut :=
  let slots := domainSlots alphabet
  [⟨.copyDomain,raw.capacity+slots⟩,⟨.sortDomain,raw.capacity+slots⟩,
   ⟨.reserveDomain,raw.capacity+2*slots⟩,⟨.releaseInput,raw.capacity+slots⟩]

def cuts (alphabet : Alphabet) (raw : Buffer) : Option (List Interval) → List Cut
  | some rows => ClassPublicationTimeline.cuts alphabet raw rows
  | none => domainCuts alphabet raw

theorem finish_exact (c : Env mir) (prog : Program) (i : Nat) (inv : Bool) (history : Trace)
    (stop count : Nat) (acc : Buffer) :
    let out := published c.im.base.base c.p.alphabet inv acc.rows
    ScopedClass.finish c prog i inv history (.closed stop count acc) =
      follow c.fails ((cuts c.p.alphabet acc out).map (.close i))
        (.pure (out.bind fun rows =>
          NestedFrames.before history (ClassFrames.closeTree prog c.s i stop count acc rows))) := by
  let reserve := ClassLiveSiteCuts.publishCut (α := Attempt) c.fails i
  let next := fun rows => Receipt.pure
    (NestedFrames.before history (ClassFrames.closeTree prog c.s i stop count acc rows))
  let result := published c.im.base.base c.p.alphabet inv acc.rows
  unfold ScopedClass.finish ClassLivePublication.finish ClassLivePublication.finishReversed
  dsimp only
  rw [domain_rows]
  change ClassLivePublication.domainPhase reserve acc.capacity (domainSlots c.p.alphabet) (fun _ =>
    reserve .releaseInput (acc.capacity + domainSlots c.p.alphabet) fun _ =>
    ClassLivePublication.rows c.im.base.base inv acc.rows (alphabetRows c.p.alphabet)
      (ClassLivePublication.writePhase reserve acc.capacity (domainSlots c.p.alphabet))
      (fun size previous => ClassLivePublication.endRowsWithCapacity reserve acc.capacity size
        (fun _ => next previous.reverse)) (fun _ => .pure none)) =
    follow c.fails ((cuts c.p.alphabet acc result).map (.close i))
      (.pure (result.bind fun rows =>
        NestedFrames.before history (ClassFrames.closeTree prog c.s i stop count acc rows)))
  rw [rows_project]
  change _ = follow c.fails ((cuts c.p.alphabet acc result).map (.close i)) _
  cases made : result with
  | none =>
    have absent : published c.im.base.base c.p.alphabet inv acc.rows = none := made
    rw [absent]
    rfl
  | some out =>
    have made : published c.im.base.base c.p.alphabet inv acc.rows = some out := made
    rw [made]
    have streamed :
        ClassLivePublication.domainPhase reserve acc.capacity (domainSlots c.p.alphabet) (fun _ =>
          reserve .releaseInput (acc.capacity + domainSlots c.p.alphabet) fun _ =>
          write (ClassLivePublication.writePhase reserve acc.capacity (domainSlots c.p.alphabet))
            (fun size previous => ClassLivePublication.endRowsWithCapacity reserve acc.capacity size
              (fun _ => next previous.reverse)) out 0 []) =
          byCount reserve c.p.alphabet acc.capacity out.length (fun _ => next out) := by
      unfold byCount
      dsimp only
      apply congrArg (ClassLivePublication.domainPhase reserve acc.capacity (domainSlots c.p.alphabet))
      funext _
      apply congrArg (reserve .releaseInput (acc.capacity+domainSlots c.p.alphabet))
      funext _
      unfold ClassLivePublication.writePhase
      rw [ClassLivePublicationLoop.write_count]
      simp only [Nat.zero_add,List.append_nil,List.reverse_reverse,ClassLivePublication.endRows]
    refine streamed.trans ?_
    have localCount :
        byCount reserve c.p.alphabet acc.capacity out.length (fun _ => next out) =
          ClassLiveSiteCuts.publish c.fails i c.p.alphabet acc.capacity out.length (fun _ => next out) := by
      simp only [reserve,byCount,ClassLivePublication.domainPhase,ClassLivePublication.endRows,
        ClassLivePublication.endRowsWithCapacity,ClassLivePublicationRun.local_pushes,ClassLiveSiteCuts.publish]
    rw [localCount]
    exact ClassLiveSiteCuts.publish_cuts c.fails i c.p.alphabet acc out (fun _ => next out)

inductive Owner where
  | accumulator
  | domainInput
  | normalizedDomain
  | output
  | oldOutput
  | expression
  deriving DecidableEq, Repr

/-- The domain input remains live during its replacement reservation.
An output push counts its old backing block only when growth changes
capacity. Trailing stages show ownership after the named move or drop. -/
def active (raw dom count : Nat) : Stage → List (Owner × Nat)
  | .copyDomain | .sortDomain => [(.accumulator,raw),(.domainInput,dom)]
  | .reserveDomain => [(.accumulator,raw),(.domainInput,dom),(.normalizedDomain,dom)]
  | .releaseInput => [(.accumulator,raw),(.normalizedDomain,dom)]
  | .push j =>
    let old := pushCapacity j
    let next := pushCapacity (j+1)
    if old = next then [(.accumulator,raw),(.normalizedDomain,dom),(.output,next)]
    else [(.accumulator,raw),(.normalizedDomain,dom),(.oldOutput,old),(.output,next)]
  | .releaseDomain => [(.accumulator,raw),(.output,pushCapacity count)]
  | .moveToExpr => [(.accumulator,raw),(.expression,pushCapacity count)]
  | .releaseAccumulator => [(.expression,pushCapacity count)]

theorem old_output_iff_full (raw dom count index : Nat) :
    (Owner.oldOutput,pushCapacity index) ∈ active raw dom count (.push index) ↔ pushCapacity index = index := by
  have ordered : pushCapacity index ≤ pushCapacity (index+1) := by
    change pushCapacity index ≤ SourceRelation.Checked.NativeTarget.grow (pushCapacity index) (index+1) 4
    unfold SourceRelation.Checked.NativeTarget.grow
    split <;> omega
  have grows := ClassUnionStorage.growth_iff_full index
  by_cases same : pushCapacity index = pushCapacity (index+1)
  · have notFull : pushCapacity index ≠ index := fun full => (Nat.ne_of_lt (grows.mpr full)) same
    unfold active
    dsimp only
    rw [ite_eq_left same]
    simp [notFull]
  · have full := grows.mp (Nat.lt_of_le_of_ne ordered same)
    unfold active
    dsimp only
    rw [ite_eq_right same]
    simp [full]

def count (out : Option (List Interval)) : Nat := (out.map List.length).getD 0

def Reached (out : Option (List Interval)) : Stage → Prop
  | .push j => ∃ rows, out = some rows ∧ j < rows.length
  | .releaseDomain | .moveToExpr | .releaseAccumulator => out.isSome = true
  | _ => True

theorem cut_owners (alphabet : Alphabet) (raw : Buffer) (out : Option (List Interval))
    (op : Cut) (listed : op ∈ cuts alphabet raw out) :
    op.slots = ((active raw.capacity (domainSlots alphabet) (count out) op.stage).map Prod.snd).sum ∧
    Reached out op.stage := by
  have initial (q : Cut) (first : q ∈ domainCuts alphabet raw) :
      q.slots = ((active raw.capacity (domainSlots alphabet) (count out) q.stage).map Prod.snd).sum ∧
      Reached out q.stage := by
    simp only [domainCuts,List.mem_cons,List.not_mem_nil,or_false] at first
    rcases first with rfl|rfl|rfl|rfl <;> simp [active,Reached]
    omega
  cases out with
  | none => exact initial op listed
  | some rows =>
    change op ∈ ClassPublicationTimeline.cuts alphabet raw rows at listed
    simp only [ClassPublicationTimeline.cuts,List.mem_append] at listed
    rcases listed with (early|push)|late
    · exact initial op early
    · obtain ⟨j,within,rfl⟩ := List.mem_map.mp push
      refine ⟨?_,⟨rows,rfl,List.mem_range.mp within⟩⟩
      simp only [active,pushSlots]
      split <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] <;>
        omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at late
      rcases late with rfl|rfl|rfl <;> simp [active,count,Reached]

private theorem mapped_find (c : Env mir) (i : Nat) (ops : List Cut) :
    (ops.map (.close i)).find? c.fails =
      (ops.find? (fun op => decide (c.bytes < op.bytes))).map (.close i) := by
  induction ops with
  | nil => rfl
  | cons op tail ih =>
    have same : c.fails (.close i op) = decide (c.bytes < op.bytes) := rfl
    simp only [List.map_cons,List.find?_cons,ih,same]
    split <;> rfl

private theorem recorded_prefix (c : Env mir) (i : Nat) (before rest : List Cut) (op : Cut)
    (good : ∀ prior ∈ before, decide (c.bytes < prior.bytes) = false)
    (short : decide (c.bytes < op.bytes) = true) :
    (((before ++ op :: rest).map (.close i)).takeWhile (fun request => !c.fails request)) =
      before.map (.close i) := by
  induction before with
  | nil => simp [SiteSteps.Env.fails,ParserClassTimeline.denied,short]
  | cons prior tail ih =>
    have paid := good prior List.mem_cons_self
    have later := ih (fun k belongs => good k (List.mem_cons_of_mem _ belongs))
    have here : c.fails (.close i prior) = false := paid
    simp only [List.cons_append,List.map_cons,List.takeWhile,here,Bool.not_false,later]

theorem refusal (c : Env mir) (prog : Program) (i : Nat) (inv : Bool) (history : Trace)
    (stop members : Nat) (acc : Buffer) {cut : ParserClassTimeline.Cut}
    (stopped : (ScopedClass.finish c prog i inv history (.closed stop members acc)).output = .error cut) :
    let out := published c.im.base.base c.p.alphabet inv acc.rows
    ∃ op before after,
      cut = .close i op ∧
      cuts c.p.alphabet acc out = before ++ op :: after ∧
      (ScopedClass.finish c prog i inv history (.closed stop members acc)).admitted = before.map (.close i) ∧
      (∀ prior ∈ before, prior.bytes ≤ c.bytes) ∧ c.bytes < op.bytes ∧ Reached out op.stage ∧
      op.slots = ((active acc.capacity (domainSlots c.p.alphabet) (count out) op.stage).map Prod.snd).sum := by
  let out := published c.im.base.base c.p.alphabet inv acc.rows
  let log := cuts c.p.alphabet acc out
  let finished := ScopedClass.finish c prog i inv history (.closed stop members acc)
  have ran := finish_exact c prog i inv history stop members acc
  have placed : finished = follow c.fails (log.map (.close i))
      (.pure (out.bind fun rows =>
        NestedFrames.before history (ClassFrames.closeTree prog c.s i stop members acc rows))) := ran
  change finished.output = _ at stopped
  rw [placed,ClassLiveReceipt.follow_find,mapped_find c i log] at stopped
  cases first : log.find? (fun op => decide (c.bytes < op.bytes)) with
  | none => rw [first] at stopped; contradiction
  | some op =>
    rw [first] at stopped
    have same := Except.error.inj stopped
    obtain ⟨short,before,after,split,good⟩ := List.find?_eq_some_iff_append.mp first
    have paid (p : Cut) (seen : p ∈ before) : decide (c.bytes < p.bytes) = false := by
      simpa using good p seen
    have cutListed : op ∈ log := List.mem_of_find?_eq_some first
    obtain ⟨total,stage⟩ := cut_owners c.p.alphabet acc out op cutListed
    refine ⟨op,before,after,same.symm,split,?_,fun p h => Nat.le_of_not_gt (of_decide_eq_false (paid p h)),
      of_decide_eq_true short,stage,total⟩
    change finished.admitted = _
    rw [placed,ClassLiveReceipt.follow_find,mapped_find c i log,first]
    change (log.map (.close i)).takeWhile (fun request => !c.fails request) = _
    rw [split]
    exact recorded_prefix c i before after op paid short

theorem refusal_close (c : Env mir) (prog : Program) (i : Nat) (inv : Bool) (history : Trace)
    (stop members : Nat) (acc : Buffer) {cut : ParserClassTimeline.Cut}
    (stopped : (ScopedClass.finish c prog i inv history (.closed stop members acc)).output = .error cut) :
    ∃ op, cut = .close i op := by
  obtain ⟨op,_,_,identified,_⟩ := refusal c prog i inv history stop members acc stopped
  exact ⟨op,identified⟩

end RegexRel.SourceMatch.Trust.JournalPublication
