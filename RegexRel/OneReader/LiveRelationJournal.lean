import RegexRel.OneReader.ValueCallFrames

/-! Observe clocks and completed drops at the direct-call boundary of
the pinned Forward relation bodies. The observer's own slots belong to
the selected frame. Its return transfers only the journal observed by
the historical caller. -/
namespace RegexRel.OneReader.LiveRelationJournal
open ValueMemory (Frame)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

inductive Kind where
  | search | stopped | automata | trait | report | validation
  deriving DecidableEq

def kind : String → Option Kind
  | "analysis::search_single" | "analysis::search_product" => some .search
  | "analysis::stopped_result" => some .stopped
  | "<Self as RelationBackend>::analyze_empty"
  | "<Self as RelationBackend>::analyze_binary" => some .automata
  | "<dyn RelationBackend as RelationBackend>::analyze_empty_expr"
  | "<dyn RelationBackend as RelationBackend>::analyze_binary_expr" => some .trait
  | "report_from_empty_outcome" | "report_from_binary_outcome" => some .report
  | "validate_empty_witness" | "validate_binary_witness" => some .validation
  | _ => none

def cursorSlot : Nat := 190
def clockSlot : Nat := 191
def dropSlot : Nat := 192
def boxSlot : Nat := 193
def workerTransfer : Nat := 194
def retirementSlot : Nat := 195
def reportJournalSlot : Nat := 992
def workerJournalSlot : Nat := 993
def validationJournalSlot : Nat := 991

def searchJournal (clock drops : Val) : Val := .node "RelationWorkerJournal" [clock,drops]

def startSearch (s : Store) : Store :=
  ((s.set cursorSlot (.nat 0)).set clockSlot (.node "Clock" [])).set dropSlot (.node "Drops" [])

def clockOf (s : Store) (name : String) (args : List Val) (value : Val) : Option Val :=
  match name,args,value with
  | "Instant::now",[],.nat current => some (.node "Now" [.nat current])
  | "Instant::elapsed",[.ref r p],.nat elapsed => do
    let .nat old ← sub (s r) p | none
    return .node "Elapsed" [.nat old,.nat (old+elapsed),.nat elapsed]
  | _,_,_ => none

def recordClock (before after : Store) (e : Val) : Store :=
  match before cursorSlot,before clockSlot with
  | .nat i,.node "Clock" events =>
    (after.set cursorSlot (.nat (i+1))).set clockSlot (.node "Clock" (events ++ [e]))
  | _,_ => after

def recordDrop (before after : Store) (args : List Val) : Store :=
  match before dropSlot with
  | .node "Drops" events => after.set dropSlot (.node "Drops" (events ++ [.node "Drop" args]))
  | _ => after

def retiredString (s : Store) (args : List Val) : Option Val :=
  match s 1,args with
  | .ref r [],[.ref destination [5,0,1],old@(.str _)] =>
    if r = destination then some (.node "retired" [old]) else none
  | _,_ => none

def returnsUnit : Val → Bool
  | .node "()" [] => true
  | _ => false

def observeOutside (k : Kind) (name : String) (args : List Val) (before : Store) :
    Val × Store → Val × Store
  | (value,after) =>
    let next :=
      if k = .search ∨ k = .stopped then
        match clockOf before name args value with
        | some e => recordClock before after e
        | none =>
          if k = .search ∧ name = "@drop" ∧ returnsUnit value = true then recordDrop before after args
          else after
      else if k = .report ∧ name = "@drop" ∧ returnsUnit value = true then
        recordDrop before after args
      else if k = .validation ∧ name = "@drop" ∧ returnsUnit value = true then
        match retiredString before args with
        | some e => after.set retirementSlot e
        | none => after
      else after
    (value,next)

def observeWorld (callee : String) (world : World) : World :=
  match kind callee with
  | none => world
  | some k => {world with call := fun n args before =>
      (world.call n args before).map (observeOutside k n args before)}

def appendRetirement (log event : Val) : Val :=
  match event with
  | .node "retired" [old] => .node "retired" [old,log]
  | .released => log
  | _ => .node "invalid_retirement" [event,log]

def finishStore (k : Kind) (final caller : Store) : Store :=
  match k with
  | .search => caller.set workerTransfer (searchJournal (final clockSlot) (final dropSlot))
  | .automata => caller.set workerTransfer (final workerTransfer)
  | .trait => caller.set workerJournalSlot (final workerTransfer)
  | .stopped => (caller.set cursorSlot (final cursorSlot)).set clockSlot (final clockSlot)
  | .report => caller.set reportJournalSlot (final dropSlot)
  | .validation => caller.set validationJournalSlot
      (appendRetirement (caller validationJournalSlot) (final retirementSlot))

def startStore (k : Kind) (caller initial : Store) : Store :=
  match k with
  | .search => startSearch initial
  | .stopped => (initial.set cursorSlot (caller cursorSlot)).set clockSlot (caller clockSlot)
  | .report => initial.set dropSlot (.node "Drops" [])
  | .automata | .trait => initial.set workerTransfer .released
  | .validation => initial.set retirementSlot .released

def observeFrame (callee : String) (caller : Store) (f : Frame) : Frame :=
  match kind callee with
  | none => f
  | some k => {f with
    initial := startStore k caller f.initial
    finish := fun final => (f.finish final).map fun (v,s) => (v,finishStore k final s)}

theorem observeFrame_shape (callee : String) (caller : Store) (f : Frame) :
    let g := observeFrame callee caller f
    g.code = f.code ∧ g.fuel = f.fuel ∧ g.pc = f.pc ∧ g.callee = f.callee := by
  cases h : kind callee <;> simp [observeFrame,h]

theorem observeFrame_finish {callee : String} {k : Kind} (identified : kind callee = some k)
    (caller final : Store) (f : Frame) :
    (observeFrame callee caller f).finish final =
      (f.finish final).map (fun (v,s) => (v,finishStore k final s)) := by
  simp [observeFrame,identified]

theorem observeWorld_tags (callee : String) (world : World) :
    (observeWorld callee world).tagNumber = world.tagNumber := by
  cases h : kind callee <;> simp [observeWorld,h]

theorem observeWorld_constants (callee : String) (world : World) :
    (observeWorld callee world).const = world.const := by
  cases h : kind callee <;> simp [observeWorld,h]

theorem successfulOutside {callee : String} {k : Kind} {world : World} {name args before v after}
    (identified : kind callee = some k) (ran : world.call name args before = some (v,after)) :
    (observeWorld callee world).call name args before =
      some (observeOutside k name args before (v,after)) := by
  simp [observeWorld,identified,ran]

theorem refusedOutside {callee : String} {world : World} {name args before}
    (ran : world.call name args before = none) :
    (observeWorld callee world).call name args before = none := by
  cases h : kind callee <;> simp [observeWorld,h,ran]

theorem record_now (before after : Store) (i : Nat) (events : List Val) (now : Nat)
    (cursor : before cursorSlot = .nat i) (clock : before clockSlot = .node "Clock" events) :
    observeOutside .search "Instant::now" [] before (.nat now,after) =
      (.nat now, (after.set cursorSlot (.nat (i+1))).set clockSlot
        (.node "Clock" (events ++ [.node "Now" [.nat now]]))) := by
  simp [observeOutside,clockOf,recordClock,cursor,clock]

theorem record_elapsed (before after : Store) (i : Nat) (events : List Val) (old current : Nat)
    (location : Nat) (path : List Nat) (monotone : old ≤ current)
    (cursor : before cursorSlot = .nat i) (clock : before clockSlot = .node "Clock" events)
    (started : sub (before location) path = some (.nat old)) :
    ∀ k : Kind, (k = .search ∨ k = .stopped) →
      observeOutside k "Instant::elapsed" [.ref location path] before (.nat (current-old),after) =
        (.nat (current-old),(after.set cursorSlot (.nat (i+1))).set clockSlot
          (.node "Clock" (events ++ [.node "Elapsed" [.nat old,.nat current,.nat (current-old)]]))) := by
  intro k h
  have exactTime : old + (current-old) = current := by omega
  simp [observeOutside,h,clockOf,started,recordClock,cursor,clock,exactTime]

theorem record_search_drop (before after : Store) (args events : List Val)
    (drops : before dropSlot = .node "Drops" events) :
    observeOutside .search "@drop" args before (.node "()" [],after) =
      (.node "()" [],after.set dropSlot (.node "Drops" (events ++ [.node "Drop" args]))) := by
  cases args <;> simp [observeOutside,clockOf,recordDrop,drops,returnsUnit]

theorem record_report_drop (before after : Store) (args events : List Val)
    (drops : before dropSlot = .node "Drops" events) :
    observeOutside .report "@drop" args before (.node "()" [],after) =
      (.node "()" [],after.set dropSlot (.node "Drops" (events ++ [.node "Drop" args]))) := by
  simp [observeOutside,recordDrop,drops,returnsUnit]

theorem record_retirement (before after : Store) (owner : Nat) (old : String)
    (report : before 1 = .ref owner []) :
    observeOutside .validation "@drop" [.ref owner [5,0,1],.str old] before (.node "()" [],after) =
      (.node "()" [],after.set retirementSlot (.node "retired" [.str old])) := by
  simp [observeOutside,retiredString,report,returnsUnit]

theorem return_no_retirement (final caller : Store) (unchanged : final retirementSlot = .released) :
    finishStore .validation final caller = caller := by
  funext i
  by_cases same : i = validationJournalSlot <;>
    simp [finishStore,appendRetirement,unchanged,Store.set,same]

theorem return_retirement (final caller : Store) (old : String)
    (event : final retirementSlot = .node "retired" [.str old]) :
    finishStore .validation final caller = caller.set validationJournalSlot
      (.node "retired" [.str old,caller validationJournalSlot]) := by
  simp [finishStore,appendRetirement,event]

theorem search_to_public (callee automata trait caller : Store)
    (nested : automata workerTransfer = searchJournal (callee clockSlot) (callee dropSlot))
    (returned : trait workerTransfer = automata workerTransfer) :
    finishStore .trait trait caller =
      caller.set workerJournalSlot (searchJournal (callee clockSlot) (callee dropSlot)) := by
  simp [finishStore,returned,nested]

end RegexRel.OneReader.LiveRelationJournal
