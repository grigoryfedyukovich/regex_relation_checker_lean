module

public import RegexRel.SourceMatch.Trust.OnlinePairFailure
public import RegexRel.SourceMatch.Trust.CompilerRollback

/-! At refusal the live compiler prefix, pending argument, and caller
objects form one rollback order. The right builder releases its own
objects before the left graph, then releases the operand trees. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlinePairAudit

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open FrontendPrefix (Certificate Stop)
open CompilerRefusal (Attempt Policy Reason attempts)
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)
open OperandRefusal (Ledger)

variable {files : PublicPin.Files}

theorem rollback_prefix (own suffix : Ledger) :
    rollback (own ++ suffix) own = some suffix := by
  induction own with
  | nil => simp [rollback]
  | cons owner rest ih => simpa [rollback] using ih

structure Cut {tree : Parsed} (p : Policy) (a : Attempt (ArenaPlan.reserve tree)) (reason : Reason) :
    Prop where
  valid : a.Valid
  paid : attempts a.before = CompilerRollback.paid p (CompilerPrefix.forTree tree)
  priorAdmitted : ∀ earlier ∈ attempts a.before, earlier.blocked p = none
  blocked : a.blocked p = some reason
  next : ∃ later, (CompilerPrefix.forTree tree).schedule = attempts a.before ++ a :: later
  arena : MatchRelC1NfaResource.BuilderPrefix (ArenaPlan.reserve tree) a.before.arena

theorem refused_cut {tree : Parsed} {p : Policy} {a : Attempt (ArenaPlan.reserve tree)} {why : Reason}
    (denied : CompilerPrefix.run tree p = .error (.refused a why)) : Cut p a why := by
  obtain ⟨valid,paid,admitted,reason,next,arena⟩ := CompilerRollback.refusal_exact denied
  exact ⟨valid,paid,admitted,reason,next,arena⟩

theorem left_builder_refusal (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (rl rr : Resources) (room : Nat)
    {a b : Parsed} {lbytes rbytes : Nat}
    (first : OnlinePair.call c d cfg room 0 .leftParse none left = some (.ok (a,lbytes)))
    (second : OnlinePair.call c d cfg room lbytes .rightParse (some lbytes) right =
      some (.ok (b,rbytes)))
    {attempt : Attempt (ArenaPlan.reserve a)} {reason : Reason}
    (failed : CompilerPrefix.run a ⟨rl,room,lbytes+rbytes⟩ = .error (.refused attempt reason)) :
    let p : Policy := ⟨rl,room,lbytes+rbytes⟩
    let localOwners := FrontendPrefix.prefixOwners p (.refused attempt reason)
    let trees : Ledger := [(.rightTree,rbytes),(.leftTree,lbytes)]
    let stop : Stop := ⟨.leftBuild,.builder a p (.refused attempt reason),localOwners ++ trees⟩
    OnlinePair.run c d cfg left right rl rr room = some (.error stop) ∧
    Cut (tree := a) p attempt reason ∧
    rollback stop.owners localOwners = some trees ∧
    rollback trees trees = some [] := by
  have exact := (left_builder_failure c d cfg left right rl rr room first second failed).1
  have result := congrArg Run.result exact
  rw [result_exact] at result
  exact ⟨result,refused_cut failed,rollback_prefix _ _,(rollback_exact _ _).mpr rfl⟩

theorem right_builder_refusal (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (rl rr : Resources) (room : Nat)
    {a b : Parsed} {lbytes rbytes : Nat}
    (first : OnlinePair.call c d cfg room 0 .leftParse none left = some (.ok (a,lbytes)))
    (second : OnlinePair.call c d cfg room lbytes .rightParse (some lbytes) right =
      some (.ok (b,rbytes)))
    {graph : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve a)}
    (built : CompilerPrefix.run a ⟨rl,room,lbytes+rbytes⟩ = .ok graph)
    {attempt : Attempt (ArenaPlan.reserve b)} {reason : Reason}
    (failed : CompilerPrefix.run b ⟨rr,room,lbytes+rbytes+resident graph.storage.arena⟩ =
      .error (.refused attempt reason)) :
    let bytes := resident graph.storage.arena
    let p : Policy := ⟨rr,room,lbytes+rbytes+bytes⟩
    let localOwners := FrontendPrefix.prefixOwners p (.refused attempt reason)
    let graphOwner : Ledger := [(.leftGraph,bytes)]
    let trees : Ledger := [(.rightTree,rbytes),(.leftTree,lbytes)]
    let stop : Stop := ⟨.rightBuild,.builder b p (.refused attempt reason),localOwners ++ graphOwner ++ trees⟩
    OnlinePair.run c d cfg left right rl rr room = some (.error stop) ∧
    Cut (tree := b) p attempt reason ∧
    rollback stop.owners localOwners = some (graphOwner ++ trees) ∧
    rollback (graphOwner ++ trees) graphOwner = some trees ∧
    rollback trees trees = some [] := by
  have exact := (right_builder_failure c d cfg left right rl rr room first second built failed).1
  have result := congrArg Run.result exact
  rw [result_exact] at result
  exact ⟨by simpa [List.append_assoc] using result,refused_cut failed,
    by simp only [List.append_assoc,rollback_prefix],rollback_prefix _ _,(rollback_exact _ _).mpr rfl⟩

end RegexRel.SourceMatch.Trust.OnlinePairAudit
