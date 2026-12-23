module

public import RegexRel.SourceMatch.Trust.OnlinePair

/-! The ordered pair caller retains concrete trees and the first compiler
fragment at its call boundaries. A failed call unwinds its local owners
before returning ownership to the caller for release. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlinePairAudit

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open NestedOperandStorage (Phase)
open OperandRefusal (Ledger Slot buildCallerOwners)
open FrontendPrefix (Stop Pair Certificate Grammar compilerStop)
open CompilerRefusal (Policy)
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)

variable {files : PublicPin.Files}

inductive Event where
  | parse (phase : Phase) (text : String) (held : Nat)
  | retainTree (phase : Phase) (tree : Parsed) (bytes : Nat)
  | build (phase : Phase) (tree : Parsed) (policy : Policy)
  | retainLeftGraph (tree : Parsed) (value : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree))
  | release (slot : Slot) (bytes : Nat)

structure Run where
  events : List Event
  result : Option (Except Stop Pair)

def Run.prepend (prior : List Event) (later : Run) : Run :=
  ⟨prior ++ later.events,later.result⟩

def releases (owners : Ledger) : List Event :=
  owners.map fun (slot,bytes) => .release slot bytes

/-- Each rollback entry identifies both the head slot and its resident
bytes. A partial unwind returns the still-owned suffix. -/
def rollback : Ledger → Ledger → Option Ledger
  | live, [] => some live
  | [], _ :: _ => none
  | owner :: rest, drop :: later =>
    if owner = drop then rollback rest later else none

theorem rollback_exact (live drops : Ledger) :
    rollback live drops = some [] ↔ drops = live := by
  induction live generalizing drops with
  | nil => cases drops <;> simp [rollback]
  | cons owner rest ih =>
    cases drops with
    | nil => simp [rollback]
    | cons drop later =>
      by_cases same : owner = drop
      · subst drop; simp [rollback,ih]
      · simp [rollback,same,Ne.symm same]

theorem rollback_slots {live drops rest : Ledger}
    (done : rollback live drops = some rest) :
    OperandRefusal.release live (drops.map Prod.fst) = some rest := by
  induction drops generalizing live with
  | nil => simpa [rollback,OperandRefusal.release] using done
  | cons drop later ih =>
    cases live with
    | nil => cases done
    | cons owner tail =>
      simp only [rollback] at done
      split at done
      · rename_i same
        subst drop
        simpa [OperandRefusal.release] using ih done
      · cases done

def unwind (stop : Stop) (drops : Ledger) : Run :=
  ⟨releases drops,
    match rollback stop.owners drops with
    | some [] => some (.error stop)
    | _ => none⟩

@[simp] theorem unwind_complete (stop : Stop) :
    unwind stop stop.owners = ⟨releases stop.owners,some (.error stop)⟩ := by
  rw [unwind,(rollback_exact stop.owners stop.owners).mpr rfl]

def build (a b : Parsed) (lbytes rbytes : Nat) (rl rr : Resources) (room : Nat) : Run :=
  let lp : Policy := ⟨rl,room,lbytes + rbytes⟩
  let leftCall := Event.build .leftBuild a lp
  match CompilerPrefix.run a lp with
  | .error fault =>
    let later := buildCallerOwners lbytes rbytes none
    let stop := compilerStop .leftBuild a lp later fault
    (unwind stop (FrontendPrefix.prefixOwners lp fault ++ later)).prepend [leftCall]
  | .ok first =>
    let bytes := resident first.storage.arena
    let rp : Policy := ⟨rr,room,lbytes + rbytes + bytes⟩
    let rightCalls := [leftCall,.retainLeftGraph a first,.build .rightBuild b rp]
    match CompilerPrefix.run b rp with
    | .error fault =>
      let later := buildCallerOwners lbytes rbytes (some bytes)
      let stop := compilerStop .rightBuild b rp later fault
      (unwind stop (FrontendPrefix.prefixOwners rp fault ++ later)).prepend rightCalls
    | .ok second => ⟨rightCalls,some (.ok ⟨a,b,first,second⟩)⟩

def run (c : FrameMatch.Certificate files) (d : Certificate files) (cfg : NativeConfig)
    (left right : String) (rl rr : Resources) (room : Nat) : Run :=
  let leftCall := Event.parse .leftParse left 0
  match OnlinePair.call c d cfg room 0 .leftParse none left with
  | none => ⟨[leftCall],none⟩
  | some (.error stop) => (unwind stop []).prepend [leftCall]
  | some (.ok (a,lbytes)) =>
    let prior := [leftCall,.retainTree .leftParse a lbytes,.parse .rightParse right lbytes]
    match OnlinePair.call c d cfg room lbytes .rightParse (some lbytes) right with
    | none => ⟨prior,none⟩
    | some (.error stop) => (unwind stop [(.leftTree,lbytes)]).prepend prior
    | some (.ok (b,rbytes)) =>
      (build a b lbytes rbytes rl rr room).prepend (prior ++ [.retainTree .rightParse b rbytes])

theorem call_error_owners (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (room held : Nat) (phase : Phase) (left : Option Nat)
    (text : String) {stop : Stop}
    (failed : OnlinePair.call c d cfg room held phase left text = some (.error stop)) :
    stop.owners = OperandRefusal.parserCallerOwners left := by
  unfold OnlinePair.call at failed
  split at failed
  · simp only [Bind.bind,Option.bind] at failed
    split at failed
    · cases failed; rfl
    · split at failed
      · cases failed
      · rename_i a _
        cases a <;> cases failed
        rfl
  · cases failed

@[simp] theorem unwind_compiler (phase : Phase) (tree : Parsed) (p : Policy) (later : Ledger)
    (fault : CompilerPrefix.Failure (ArenaPlan.reserve tree)) :
    unwind (compilerStop phase tree p later fault) (FrontendPrefix.prefixOwners p fault ++ later) =
      ⟨releases (FrontendPrefix.prefixOwners p fault ++ later),
        some (.error (compilerStop phase tree p later fault))⟩ :=
  unwind_complete _

@[simp] theorem build_result (a b : Parsed) (lbytes rbytes : Nat) (rl rr : Resources)
    (room : Nat) :
    (build a b lbytes rbytes rl rr room).result =
      some (FramePrefix.build a b lbytes rbytes rl rr room) := by
  cases h : CompilerPrefix.run a ⟨rl,room,lbytes + rbytes⟩ with
  | error fault => simp [build,FramePrefix.build,h,Run.prepend,Bind.bind,Except.bind,Except.mapError]
  | ok first =>
    cases k : CompilerPrefix.run b ⟨rr,room,lbytes + rbytes + resident first.storage.arena⟩ <;>
      simp [build,FramePrefix.build,h,k,Run.prepend,Bind.bind,Except.bind,Except.mapError,Pure.pure,Except.pure]

theorem result_exact (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (rl rr : Resources) (room : Nat) :
    (run c d cfg left right rl rr room).result = OnlinePair.run c d cfg left right rl rr room := by
  cases h : OnlinePair.call c d cfg room 0 .leftParse none left with
  | none => simp [run,OnlinePair.run,h]
  | some first =>
    cases first with
    | error stop =>
      have owners := call_error_owners c d cfg room 0 .leftParse none left h
      change stop.owners = [] at owners
      simp [run,OnlinePair.run,h,Run.prepend,← owners]
    | ok pair =>
      obtain ⟨a,bytes⟩ := pair
      cases k : OnlinePair.call c d cfg room bytes .rightParse (some bytes) right with
      | none => simp [run,OnlinePair.run,h,k]
      | some second =>
        cases second with
        | error stop =>
          have owners := call_error_owners c d cfg room bytes .rightParse (some bytes) right k
          change stop.owners = [(.leftTree,bytes)] at owners
          simp [run,OnlinePair.run,h,k,Run.prepend,← owners]
        | ok pair =>
          cases pair
          simp [run,OnlinePair.run,h,k,Run.prepend]

theorem reference_exact (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (lw : left.utf8ByteSize < 2^64)
    (rw : right.utf8ByteSize < 2^64) (rl rr : Resources) (room : Nat) :
    (run c d cfg left right rl rr room).result =
      some (FrontendPrefix.run d cfg left right lw rw rl rr room) := by
  rw [result_exact,OnlinePair.run_exact c d cfg left right lw rw]

end RegexRel.SourceMatch.Trust.OnlinePairAudit
