module

public import RegexRel.SourceMatch.Trust.ClassFrames
public import RegexRel.SourceMatch.Trust.LeafErrorExec

/-! The class loop constructs the selected error before consuming the
class accumulator and its initialized operands. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafClassDiagnostics

open ClassFramesCore (Pending Scan fallback merge replace unclosedAt)
open ClassUnionStorage (Buffer)
open MatchRelB2MirEndpoint (Address)
open NestedFrames (Attempt)
open ParserReleases (Program)
open RegexSourceLanguage (Policy)

variable {mir : String}

def construct (errors : FaultReturn.Image mir) (fault : ParserSites.Fault) :=
  (LeafErrorExec.run errors fault.report).map LeafErrorExec.Receipt.output

theorem construct_exact (errors : FaultReturn.Image mir) (fault : ParserSites.Fault) :
    construct errors fault = some (ClassFramesCore.ofFault fault) := by
  rw [construct,LeafErrorExec.run_exact,FaultReturn.before_default_exact]
  rfl

def failure (prog : Program) (errors : FaultReturn.Image mir) (start pc count : Nat)
    (acc : Buffer) (issue : ClassEntry.Issue) (owned : ClassEntry.Owned) : Option Scan := do
  let native ← construct errors issue.source
  let locals ← ClassFramesCore.failureLocals pc acc native owned
  let returned ← ParserReleases.close prog ParserReleases.identityResidual .characterClass pc locals
  let .error err := returned.output | none
  let events := (ClassCleanup.rejectClass ClassCleanup.canonical "" start count
    owned.owners issue.source : RecursiveCleanup.Run RustParserClass.ClassWalk).events
  return ⟨[],[],⟨[⟨.characterClass,start,pc,returned.drops⟩],events⟩,
    .error err (fun _ => issue.source)⟩

theorem failure_exact (prog : Program) (errors : FaultReturn.Image mir) (start pc count : Nat)
    (acc : Buffer) (issue : ClassEntry.Issue) (owned : ClassEntry.Owned) :
    failure prog errors start pc count acc issue owned =
      ClassFramesCore.refusedFailure prog start pc count acc issue owned := by
  simp only [failure,ClassFramesCore.refusedFailure,construct_exact,Bind.bind,Option.bind_some]
  rfl

def exhausted (errors : FaultReturn.Image mir) (s : ClassRoute.Ready) (start i : Nat) : Option Scan := do
  let fault := unclosedAt s start i
  let error ← construct errors fault
  return .empty (.error error (fun _ => fault))

def localFallback (errors : FaultReturn.Image mir) (s : ClassRoute.Ready) (i : Nat) : Option Scan := do
  let fault := ParserSites.abortAt s.state.input i
  let error ← construct errors fault
  return .empty (.error error (fun _ => fault))

theorem local_fallback_exact (errors : FaultReturn.Image mir) (s : ClassRoute.Ready) (i : Nat) :
    localFallback errors s i = fallback s.state.input i := by
  rw [localFallback]
  simp only [construct_exact,Bind.bind,Option.bind_some]
  rfl

def walk (prog : Program) (errors : FaultReturn.Image mir) (im : CharsetMatch.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) (gate : Pending → Bool) (start : Nat) :
    Nat → Bool → Nat → Nat → Buffer → Option Scan
  | 0, _, i, _, _ => exhausted errors s start i
  | n + 1, seen, i, count, acc =>
    let cls := im.norm.classes.sh.esc.cls
    let cursor := cls.cursor.program
    let cfg := ClassRoute.controls cls
    if cls.program.headPeek = 15 then
      match ClassLoop.head cfg seen (ClassRoute.peek cursor s.state i) with
      | 17 => failure prog errors start 14 count acc (ClassEntry.observed (unclosedAt s start i)) .empty
      | 19 =>
        match ClassRoute.take cursor s.state i with
        | some (_, next) =>
          if cls.program.closeBump = 20 then some (Scan.empty (.closed next count acc))
          else localFallback errors s i
        | none => localFallback errors s i
      | 27 =>
        match ClassEntry.select im.norm.classes.sh.esc policy s seen i with
        | .error pc issue owned => failure prog errors start pc count acc issue owned
        | .commit member =>
          match ClassAllocationPrefix.lower im a policy member.entry with
          | .error _ => none
          | .ok (tok,rows) =>
            let req := ClassFramesCore.pending i tok acc rows
            if gate req then do
              let joined ← merge im req tok
              let (next,history) ← replace prog start count req member joined
              let rest ← walk prog errors im a policy s gate start n true member.next (count+1) next
              return rest.prepend member.entry ⟨i,member.next,req.record next⟩ history
            else some (Scan.empty (.refused req))
      | _ => localFallback errors s i
    else localFallback errors s i

theorem walk_exact (prog : Program) (errors : FaultReturn.Image mir) (im : CharsetMatch.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) (gate : Pending → Bool)
    (start fuel : Nat) (seen : Bool) (i count : Nat) (acc : Buffer) :
    walk prog errors im a policy s gate start fuel seen i count acc =
      ClassFramesCore.walk prog im a policy s gate start fuel seen i count acc := by
  induction fuel generalizing seen i count acc with
  | zero => simp only [walk,ClassFramesCore.walk,exhausted,construct_exact,Bind.bind,Option.bind_some]; rfl
  | succ n ih =>
    simp only [walk,ClassFramesCore.walk,failure_exact,local_fallback_exact,ih]
    rfl

def scan (prog : Program) (errors : FaultReturn.Image mir) (im : CharsetMatch.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) (gate : Pending → Bool)
    (i : Nat) : Option (Bool × Scan) := do
  let cls := im.norm.classes.sh.esc.cls
  let comp := im.norm.classes.program
  guard (comp.init == 9 && comp.initEdge == 10)
  match ClassRoute.negate cls.program cls.cursor.program (ClassRoute.controls cls) s.state i with
  | none => do
    let failed ← localFallback errors s i
    return (false,failed)
  | some (invert,next) =>
    let walked ← walk prog errors im a policy s gate i (s.state.input.toList.length + 1)
      false next 0 Buffer.empty
    return (invert,walked)

theorem scan_exact (prog : Program) (errors : FaultReturn.Image mir) (im : CharsetMatch.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) (gate : Pending → Bool) (i : Nat) :
    scan prog errors im a policy s gate i = ClassFrames.scan prog im a policy s gate i := by
  simp only [scan,ClassFrames.scan,local_fallback_exact,walk_exact,fallback,Bind.bind,Option.bind_some]
  rfl

def run (prog : Program) (errors : FaultReturn.Image mir) (im : ClassCleanup.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) : Attempt := do
  let (invert,walked) ← scan prog errors im.base a policy s ClassLoopFrames.always i
  match walked.ending with
  | .error error _ => return (.error error,walked.trace)
  | .refused _ => none
  | .closed stop count acc =>
    NestedFrames.before walked.trace (ClassFrames.finish prog im.base policy s i stop count invert acc)

theorem run_exact (prog : Program) (errors : FaultReturn.Image mir) (im : ClassCleanup.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    run prog errors im a policy s i = ClassFrames.run prog im a policy s i := by
  simp only [run,ClassFrames.run,scan_exact]
  rfl

theorem erase_run (prog : Program) (decoded : ParserReleases.decode mir = some prog)
    (errors : FaultReturn.Image mir) (im : ClassCleanup.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    NestedFrames.erase (run prog errors im a policy s i) =
      some (NestedFrames.project (ClassCleanup.classNode im a policy s i)) := by
  rw [run_exact,ClassFrames.erase_run prog decoded]

end RegexRel.SourceMatch.Trust.LeafClassDiagnostics
