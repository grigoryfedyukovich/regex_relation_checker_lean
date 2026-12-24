module

public import RegexRel.SourceMatch.Decision
public import RegexRel.SourceMatch.Trust.NestingScan
public import RegexRel.SourceMatch.Trust.SizeCheck
public import RegexRel.SourceMatch.Trust.BuildGuard

/-! Composition of the checked guard bodies. All three certificates refer to
the same compiler image. Construction precedes the remaining-budget test on
this path, even when the measured duration will exhaust the deadline. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust

open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)
open RustNfaBackend (BackendReport)
open RustSearchExpand (ObservationSupply)
open Guarded (Issue Refusal Sizes)

structure GuardProgram (rows : List String) where
  scan : NestingScan.Program rows
  size : SizeCheck.Program rows
  build : BuildGuard.Program rows

namespace GuardProgram
variable {rows : List String} (p : GuardProgram rows)

def parse (cfg : NativeConfig) (text : String) : Except FrontendError Parsed :=
  p.scan.parse cfg text

theorem parse_eq (cfg : NativeConfig) (text : String) : p.parse cfg text = Guarded.parse cfg text := by
  exact p.scan.parse_exact cfg text

theorem parse_split (cfg : NativeConfig) (text : String) :
    p.parse cfg text = match p.scan.run text with
      | .error e => .error e
      | .ok () => Parse.run cfg text :=
  (p.parse_eq cfg text).trans (p.scan.parse_eq cfg text)

def read (cfg : NativeConfig) : Request → Except Issue QueryInput
  | .empty t => match p.parse cfg t with
    | .error e => .error (.parse .regex e)
    | .ok a => .ok (.single (.source t a.expr))
  | .pair k l r => match p.parse cfg l with
    | .error e => .error (.parse .left e)
    | .ok a => match p.parse cfg r with
      | .error e => .error (.parse .right e)
      | .ok b => .ok (.paired k (.source l a.expr) (.source r b.expr))

theorem read_eq (cfg : NativeConfig) (x : Request) : p.read cfg x = Guarded.read cfg x := by
  cases x <;> simp only [read,Guarded.read,parse_eq] <;> rfl

def sizes (cfg : NativeConfig) : QueryInput → Except Refusal Sizes
  | .single a => match p.size.run a.ast cfg.cap.toNat with
    | .error e => .error ⟨.regex,.size e,⟨0,none⟩⟩
    | .ok n => .ok ⟨n,none⟩
  | .paired _ a b => match p.size.run a.ast cfg.cap.toNat with
    | .error e => .error ⟨.left,.size e,⟨0,none⟩⟩
    | .ok n => match p.size.run b.ast cfg.cap.toNat with
      | .error e => .error ⟨.right,.size e,⟨n,none⟩⟩
      | .ok m => .ok ⟨n,some m⟩

theorem sizes_eq (cfg : NativeConfig) (q : QueryInput) : p.sizes cfg q = Guarded.sizes cfg q := by
  cases q <;> simp only [sizes,Guarded.sizes,SizeCheck.Program.run_eq] <;> rfl

def execute (cfg : NativeConfig) (x : Request) (ms : Nat) (clock : ObservationSupply) :
    Option (Except Issue BackendReport) :=
  match p.read cfg x with
  | .error e => some (.error e)
  | .ok q => match p.sizes cfg q with
    | .error r => some (.error (.build r))
    | .ok counts =>
      (RegexAbsenceCertificate.prepare (Size.arena cfg.cap.toNat) q).map fun b =>
        match p.build.remaining cfg ms with
        | none => .error (.build ⟨if counts.right.isSome then .right else .regex,.timeout,counts⟩)
        | some w => .ok (RelationModel.evaluate b w.cap.toNat w.deadline.toNat clock)

variable {cfg : NativeConfig} {x : Request}

theorem execute_eq (scope : Scope.Canonical cfg (Guarded.texts x))
    (ms : Nat) (clock : ObservationSupply) :
    p.execute cfg x ms clock = Guarded.execute cfg x ms clock := by
  cases r : Guarded.read cfg x with
  | error => simp [execute,read_eq,r,Guarded.execute,Guarded.prepare]
  | ok q =>
    cases s : Guarded.sizes cfg q with
    | error => simp [execute,read_eq,r,sizes_eq,s,Guarded.execute,Guarded.prepare]
    | ok counts =>
      obtain ⟨b,h⟩ := Guarded.prepared scope.cap.2 r s
      cases w : Guarded.remaining cfg ms <;>
        simp [execute,read_eq,r,sizes_eq,s,h,BuildGuard.Program.remaining_eq,w,
          Guarded.execute,Guarded.prepare]

theorem refusal_first (scope : Scope.Canonical cfg (Guarded.texts x))
    (ms : Nat) (clock : ObservationSupply) (e : Issue) :
    p.execute cfg x ms clock = some (.error e) ↔ Guarded.FirstOf (Guarded.order cfg x ms) e := by
  rw [p.execute_eq scope, ← Guarded.refusal_first]
  unfold Guarded.execute
  cases Guarded.prepare cfg x ms with
  | error => simp
  | ok r => cases RegexAbsenceCertificate.prepare (Size.arena cfg.cap.toNat) r.query <;> simp

def answer (cfg : NativeConfig) (x : Request) (ms : Nat) (clock : ObservationSupply) :
    Option BackendReport :=
  match p.execute cfg x ms clock with
  | some (.ok o) => some o
  | some (.error (.build r)) => some (p.build.report r).reply
  | _ => none

theorem decision {q : QueryInput} (scope : Scope.Canonical cfg (Guarded.texts x))
    (readOk : p.read cfg x = .ok q) (ms : Nat) (clock : ObservationSupply) :
    ∃ reply, p.answer cfg x ms clock = some reply ∧
      (reply.verdict = some true ↔ Guarded.Admitted cfg q ms ∧ Guarded.Fit' cfg q ms clock ∧
        Request.holds cfg.policy x) ∧
      (reply.verdict = some false ↔ Guarded.Admitted cfg q ms ∧ Guarded.Fit' cfg q ms clock ∧
        ¬ Request.holds cfg.policy x) ∧
      (reply.verdict = none ↔ ¬ (Guarded.Admitted cfg q ms ∧ Guarded.Fit' cfg q ms clock)) := by
  rw [p.read_eq] at readOk
  have eq : p.answer cfg x ms clock = Guarded.answer cfg x ms clock := by
    simp only [answer,p.execute_eq scope,Guarded.answer,BuildGuard.Program.report_eq]
    rfl
  rw [eq]
  exact Guarded.decision scope readOk ms clock

end GuardProgram
end RegexRel.SourceMatch.Trust
