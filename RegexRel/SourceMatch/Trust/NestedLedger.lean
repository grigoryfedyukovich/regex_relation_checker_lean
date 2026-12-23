module

public import RegexRel.SourceMatch.Trust.NestedAlt

/-! A second description of each return footprint, independent of the
local register machine. Instructions here identify the routine, operation,
MIR block and typed owner. The interpreter also records the number of live
children in each owner. The older event projection retains these counts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedLedger

open RecursiveCleanup (Action Local)
open ParserReleases (Routine)
open NestedFrames (Trace Attempt Answer before)

abbrev Op := Action × Nat × Local

def op (e : RecursiveCleanup.Event) : Op := (e.action,e.block,e.owner.kind)

def released : Op → Option (Nat × Nat)
  | (.drop,block,owner) => some (block,owner.slot)
  | _ => none

def footprint : Routine → Nat → Option (List Op)
  | .alternate,7 => some [(.drop,8,.altSeed)]
  | .alternate,21 => some [(.drop,22,.altItems)]
  | .alternate,31 => some [(.pop,29,.altItems),(.drop,39,.altItems)]
  | .alternate,34 => some [(.transfer,32,.altItems)]
  | .concat,14 => some [(.drop,15,.catItems)]
  | .concat,26 => some [(.drop,35,.catItems)]
  | .concat,28 => some [(.pop,23,.catItems),(.drop,35,.catItems)]
  | .concat,30 => some [(.transfer,22,.catItems)]
  | .repeat,5 => some []
  | .repeat,8 => some [(.transfer,8,.repeatAtom)]
  | .repeat,9 => some [(.transfer,9,.repeatAtom)]
  | .repeat,23 | .repeat,35 | .repeat,52 => some [(.drop,60,.repeatAtom)]
  | .repeat,57 => some [(.transfer,55,.repeatAtom)]
  | .atom,37 | .atom,49 => some [(.drop,70,.groupTree)]
  | .atom,53 => some [(.transfer,50,.groupTree)]
  | .atom,6 | .atom,14 | .atom,16 | .atom,29 | .atom,34 | .atom,56 | .atom,58
  | .atom,60 | .atom,66 | .atom,68 | .atom,69 => some []
  | .characterClass,14 | .characterClass,32 => some [(.drop,75,.classAccumulator)]
  | .characterClass,26 => some [(.transfer,23,.classPublished),(.drop,75,.classAccumulator)]
  | .characterClass,50 => some [(.drop,74,.classLeft),(.drop,75,.classAccumulator)]
  | .characterClass,55 | .characterClass,64 =>
    some [(.drop,73,.classRight),(.drop,74,.classLeft),(.drop,75,.classAccumulator)]
  | .characterClass,66 =>
    some [(.drop,66,.classAccumulator),(.transfer,67,.classAccumulator),
      (.drop,67,.classRange),(.drop,68,.classRight),(.drop,72,.classLeft)]
  | .characterClass,70 =>
    some [(.drop,70,.classAccumulator),(.transfer,71,.classAccumulator),(.drop,72,.classLeft)]
  | _,_ => none

def Conforms (e : ParserFrames.Event) : Prop :=
  ∃ ops, footprint e.routine e.pc = some ops ∧ e.drops = ops.filterMap released ∧
    (e.drops.map Prod.snd).Nodup

/-- The seed transfer is deliberately separate from the final alternate
return because all later arm executions must follow the transfer. -/
inductive Aligned : Trace → Prop
  | empty : Aligned ⟨[],[]⟩
  | seed : Aligned NestedFrames.seedTransfer
  | row {e : ParserFrames.Event} {events : List RecursiveCleanup.Event}
      (site : footprint e.routine e.pc = some (events.map op))
      (order : e.drops = (events.map op).filterMap released)
      (once : (e.drops.map Prod.snd).Nodup) : Aligned ⟨[e],events⟩
  | join {x y : Trace} (left : Aligned x) (right : Aligned y) : Aligned (x.join y)

theorem Aligned.exact {log : Trace} (ok : Aligned log) :
    log.returns.flatMap ParserFrames.Event.drops = (log.events.map op).filterMap released ∧
    ∀ e ∈ log.returns, Conforms e := by
  induction ok with
  | empty => simp
  | seed => exact ⟨rfl,by simp [NestedFrames.seedTransfer]⟩
  | @row e events site order once =>
    refine ⟨by simp [order],?_⟩
    intro x h
    cases List.mem_singleton.mp h
    exact ⟨_,site,order,once⟩
  | join left right ih jk =>
    simp only [Trace.join,List.flatMap_append,List.map_append,List.filterMap_append,
      ih.1,jk.1,List.mem_append]
    exact ⟨trivial,fun e h => h.elim (ih.2 e) (jk.2 e)⟩

def Valid (out : Attempt) : Prop :=
  ∀ answer log, out = some (answer,log) → Aligned log

theorem vacant : Valid none := by intro _ _ h; contradiction

theorem recorded {a : Answer} {log : Trace} (ok : Aligned log) : Valid (some (a,log)) := by
  intro _ _ eq
  cases eq
  exact ok

theorem valid_before {log : Trace} {out : Attempt} (first : Aligned log) (later : Valid out) :
    Valid (before log out) := by
  rcases out with _|⟨a,y⟩
  · exact vacant
  · exact recorded (first.join (later a y rfl))

theorem valid_bind (x : Option α) (k : α → Attempt) (ok : ∀ a, Valid (k a)) :
    Valid (x >>= k) := by
  cases x with
  | none => exact vacant
  | some a => exact ok a

theorem valid_if (p : Prop) [Decidable p] {x y : Attempt} (a : Valid x) (b : Valid y) :
    Valid (if p then x else y) := by split <;> assumption

end RegexRel.SourceMatch.Trust.NestedLedger
