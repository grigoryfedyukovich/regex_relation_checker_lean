module

public import RegexRel.SourceRelation.Checked.RelationCertificate
public import RegexRel.SourceRelation.Checked.RelationBounds
public import RegexRel.SourceRelation.Checked.RelationOperands

/-! The selected receiver provides the text. Construction follows the live
parser and both size guards, before charging elapsed build time. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Relation42

open SourceMatch SourceMatch.Trust
open BuilderDispatch (Memory)
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open RustNfaBackend (BackendReport project)
open RelationModel (Request)

set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

variable {pin : Canonical.Capture} {m : Memory} {cfg : NativeConfig} {x : Request}

structure Search where
  worker : NativeConfig
  built : Prepared

def prepare (c : Certificate pin) (m : Memory) (cfg : NativeConfig) (x : Request)
    (ms : Nat) : Option (Except Guarded.Issue Search) := do
  let operands ← read c.frontend.live cfg x
  match operands.result with
  | .error issue => return .error issue
  | .ok q =>
    match c.frontend.live.guards.sizes cfg q with
    | .error r => return .error (.build r)
    | .ok counts =>
      let b ← BlockCommand.build c.frontend.blocks m c.command.preparation
        (Size.arena cfg.cap.toNat) q
      match c.frontend.live.guards.build.remaining cfg ms with
      | none =>
        return .error (.build ⟨if counts.right.isSome then .right else .regex,.timeout,counts⟩)
      | some worker => return .ok ⟨worker,b⟩

theorem prepare_exact (c : Certificate pin) (ms : Nat)
    (scope : Scope.Canonical cfg (Guarded.texts x)) (mem : m.Valid) :
    match Guarded.prepare cfg x ms with
    | .error issue => prepare c m cfg x ms = some (.error issue)
    | .ok ready => ∃ b,
        RegexAbsenceCertificate.prepare (Size.arena cfg.cap.toNat) ready.query = some b ∧
        Resource.prepareCheck ready.worker.cap.toNat b = true ∧
        prepare c m cfg x ms = some (.ok ⟨ready.worker,b⟩) := by
  obtain ⟨r,ran,exactRead⟩ := read_exact c.frontend.live scope
  simp only [Guarded.prepare,prepare,ran,Bind.bind,Option.bind_some,exactRead,
    GuardProgram.sizes_eq,BuildGuard.Program.remaining_eq]
  cases parsed : Guarded.read cfg x with
  | error e => rfl
  | ok q =>
    dsimp only
    cases sized : Guarded.sizes cfg q with
    | error r => rfl
    | ok counts =>
      obtain ⟨b,built,safe⟩ := (Resource.preflight_iff ..).mp (preflight_of_sizes scope parsed sized)
      have checked : BlockCommand.build c.frontend.blocks m c.command.preparation
          (Size.arena cfg.cap.toNat) q = some b := by
        rwa [BlockCommand.build_exact c.frontend.blocks mem,TextPreparation.build_exact]
      simp only [checked,Option.bind_some]
      cases remaining : Guarded.remaining cfg ms with
      | none => rfl
      | some worker =>
        have cap := (Guarded.remaining_some remaining).2.2.1
        exact ⟨b,built,by simpa only [cap] using safe,rfl⟩

end RegexRel.SourceRelation.Checked.Relation42
