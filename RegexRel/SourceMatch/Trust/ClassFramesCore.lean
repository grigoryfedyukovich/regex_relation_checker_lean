module

public import RegexRel.SourceMatch.Trust.ClassEntry
public import RegexRel.SourceMatch.Trust.ClassUnionBudget
public import RegexRel.SourceMatch.Trust.NestedFrames

/-! Own the accumulator across scanner iterations. The allocation guard
runs before union, and an admitted union resumes only after the decoded
move and drop instructions complete. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassFramesCore

open ClassEntry (Member Owned Issue observed)
open ClassUnionStorage (Buffer)
open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirEndpoint (Address)
open NestedFrames (Trace)
open ParserReleases (Program Value)
open ParserSites (Fault)
open RegexSourceLanguage (ClassItem Policy)

def exitSites : List Nat := [14,26,32,50,55,64]

structure Pending where
  cursor : Nat
  request : ClassAllocation.Request
  before : Buffer
  operand : Buffer
  endpoints : Nat

def pending (i : Nat) (tok : ClassItem) (acc : Buffer) (rows : List Interval) : Pending :=
  ⟨i,ClassAllocation.request tok acc.rows rows,acc,
    ⟨rows,ClassUnionBudget.operandCapacity tok rows.length⟩,ClassUnionBudget.endpointSlots tok⟩

def Pending.record (p : Pending) (after : Buffer) : ClassUnionBudget.Frame :=
  ⟨p.request,p.before,p.operand,p.endpoints,after⟩

def Pending.proposed (p : Pending) : ClassUnionBudget.Frame :=
  p.record ⟨[],p.request.slots⟩

def Pending.liveBytes (p : Pending) : Nat :=
  p.proposed.liveBytes

structure Resumption where
  cursor : Nat
  next : Nat
  frame : ClassUnionBudget.Frame

inductive Ending where
  | error (native : FrontendError) (source : Unit → Fault)
  | refused (request : Pending)
  | closed (stop count : Nat) (accumulator : Buffer)

structure Scan where
  members : List (ClassItem × CharClass)
  unions : List Resumption
  trace : Trace
  ending : Ending

def Scan.empty (ending : Ending) : Scan :=
  ⟨[],[],⟨[],[]⟩,ending⟩

def Scan.prepend (rest : Scan) (item : ClassItem × CharClass)
    (row : Resumption) (trace : Trace) : Scan :=
  ⟨item :: rest.members,row :: rest.unions,trace.join rest.trace,rest.ending⟩

def ofReport (report : MatchCLI.Rejection) : FrontendError :=
  let kind := match MatchCLI.severity report with
    | .syntax => MatchRelA4Unsupported.ErrorKind.syntax
    | .unsupported => MatchRelA4Unsupported.ErrorKind.unsupported
  ⟨kind,MatchCLI.messageOf report,MatchCLI.locationOf report,none⟩

def ofFault (fault : Fault) : FrontendError :=
  MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError fault)

def unclosedAt (s : ClassRoute.Ready) (start i : Nat) : Fault :=
  ParserSites.bad .unterminatedClass (ClassEntrySpans.span s start i) "unterminated character class"

def fallback (input : String) (i : Nat) : Option Scan :=
  let fault := ParserSites.abortAt input i
  some (Scan.empty (.error (ofReport fault.report) (fun _ => fault)))

def set (rows : List Interval) : CharClass :=
  rows.foldr (fun row rest => .union (.interval row) rest) (.complement .universal)

def failureLocals (pc : Nat) (acc : Buffer) (native : FrontendError)
    (owned : Owned) : Option (List (Nat × Value)) :=
  let base := (9, Value.classSet (set acc.rows))
  match pc,owned with
  | 14,.empty => some [base,(11,.error native)]
  | 32,.empty => some [base,(35,.broken native)]
  | 50,.left l => some [base,(34,.classAtom l),(54,.broken native)]
  | 55,.both l r => some [base,(34,.classAtom l),(53,.classAtom r),(69,.error native)]
  | 64,.both l r => some [base,(34,.classAtom l),(53,.classAtom r),(73,.error native)]
  | _,_ => none

def refusedFailure (prog : Program) (start pc count : Nat) (acc : Buffer)
    (issue : Issue) (owned : Owned) : Option Scan := do
  let native := ofFault issue.source
  let locals ← failureLocals pc acc native owned
  let returned ← ParserReleases.close prog ParserReleases.identityResidual .characterClass pc locals
  let .error err := returned.output | none
  let events := (ClassCleanup.rejectClass ClassCleanup.canonical "" start count
    owned.owners issue.source : RecursiveCleanup.Run RustParserClass.ClassWalk).events
  return ⟨[],[],⟨[⟨.characterClass,start,pc,returned.drops⟩],events⟩,
    .error err (fun _ => issue.source)⟩

def merge (im : CharsetMatch.Image mir) (req : Pending) (tok : ClassItem) : Option Buffer := do
  let comp := im.norm.classes.program
  let callee := ClassCompilation.frame comp tok
  guard (callee.1.owned callee.2)
  let .ok rows := comp.union.run req.before.rows req.operand.rows | none
  return ⟨rows,req.request.slots⟩

def replace (prog : Program) (start count : Nat) (req : Pending) (member : ClassEntry.Member)
    (merged : Buffer) : Option (Buffer × Trace) := do
  let current := Value.classSet (set req.before.rows)
  let next := Value.classSet (set merged.rows)
  let left := (34,Value.classAtom member.left)
  let (pc,locals) ←
    match member.entry.1,member.right with
    | .unit _,none => some (70,[(9,current),left,(92,next)])
    | .range ..,some right => some (66,[(9,current),left,(53,.classAtom right),
        (88,next),(91,.classSet (set req.operand.rows))])
    | _,_ => none
  let .resumeClass _ drops ←
    ParserReleases.execute prog ParserReleases.identityResidual .characterClass pc locals | none
  let events ← ClassCleanup.commit ClassCleanup.canonical member.entry.1 count
  return (merged,⟨[⟨.characterClass,start,pc,drops⟩],events⟩)

def walk (prog : Program) (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (gate : Pending → Bool) (start : Nat) :
    Nat → Bool → Nat → Nat → Buffer → Option Scan
  | 0, _, i, _, _ =>
    let fault := unclosedAt s start i
    some (Scan.empty (.error (ofFault fault) (fun _ => fault)))
  | n + 1, seen, i, count, acc =>
    let cls := im.norm.classes.sh.esc.cls
    let cursor := cls.cursor.program
    let cfg := ClassRoute.controls cls
    if cls.program.headPeek = 15 then
      match ClassLoop.head cfg seen (ClassRoute.peek cursor s.state i) with
      | 17 => refusedFailure prog start 14 count acc (observed (unclosedAt s start i)) .empty
      | 19 =>
        match ClassRoute.take cursor s.state i with
        | some (_, next) =>
          if cls.program.closeBump = 20 then some (Scan.empty (.closed next count acc))
          else fallback s.state.input i
        | none => fallback s.state.input i
      | 27 =>
        match ClassEntry.select im.norm.classes.sh.esc policy s seen i with
        | .error pc issue owned => refusedFailure prog start pc count acc issue owned
        | .commit member =>
          match ClassAllocationPrefix.lower im a policy member.entry with
          | .error _ => none
          | .ok (tok,rows) =>
            let req := pending i tok acc rows
            if gate req then do
              let joined ← merge im req tok
              let (next,history) ← replace prog start count req member joined
              let rest ← walk prog im a policy s gate start n true member.next (count+1) next
              return rest.prepend member.entry ⟨i,member.next,req.record next⟩ history
            else some (Scan.empty (.refused req))
      | _ => fallback s.state.input i
    else fallback s.state.input i

end RegexRel.SourceMatch.Trust.ClassFramesCore
