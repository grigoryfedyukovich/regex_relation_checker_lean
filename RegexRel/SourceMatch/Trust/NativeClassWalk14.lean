module

public import RegexRel.SourceMatch.Trust.NativeClassScan14

/-! Relate a scan to the typed and the native paid walks. The list is
used to state and prove the bound. The executable walk examines the next
cursor only inside the accepted continuation of the current union. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassWalk14

open NativeClassScan14 (InputCell Exit edge missing terminal)
open NativeClassJournal14 (Op)
open NativeClassSpace14 (ordered)
open NativeFrame14 (Region)
open NativeLoan14 (Place)
open MirPaidClassWalk14 (Walked)
open MirPaid14 (Meter Exec lift)
open MirPaidClassUnion14 (State)
open MatchRelB2MirEndpoint (Address)
open MirBorrow14 (Ref read)
open ParserSites (Result)

abbrev Physical := NativeClassStep14.Machine

structure Scan where
  ops : List Op
  exit : Exit

def Scan.cons (x : Op) (s : Scan) : Scan := ⟨x :: s.ops,s.exit⟩

def endOfFuel (r : Ref) (start : Nat) (cell : InputCell) : Exit :=
  (read cell r).bind fun s => missing s.input start s.pos

variable {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
  (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
  (a : Address) (r : Ref) (start : Nat)

def scan : Nat → Nat → Bool → InputCell → Scan
  | 0,_,_,cell => ⟨[],endOfFuel r start cell⟩
  | n+1,owner,seen,cell =>
    match edge i route esc a r start owner seen cell with
    | .stop stop => ⟨[],stop⟩
    | .call x next => (scan n (owner+19) true next).cons x

def projected (m : Meter) (code : ClassCompilation.Program) (start owner : Nat) (v : State)
    (s : Scan) : Exec (Result Walked) :=
  MirPaid14.bind (NativeClassJournal14.typed m start code owner s.ops v) (terminal s.exit)

theorem bind_assoc {α β γ : Type} (x : Exec α) (f : α → Exec β) (g : β → Exec γ) :
    MirPaid14.bind (MirPaid14.bind x f) g =
      MirPaid14.bind x (fun v => MirPaid14.bind (f v) g) := by
  rcases x with ⟨paid,hit⟩
  cases hit with
  | error h => rfl
  | ok value =>
    cases value with
    | none => simp [MirPaid14.bind,Journal.Receipt.bind,lift,Journal.Receipt.pure,Journal.Receipt.prepend]
    | some v => exact MirPaid14.bind_prepend paid (f v) g

theorem projected_stop (m : Meter) (code : ClassCompilation.Program)
    (cursor owner : Nat) (v : State) (e : Exit) :
    projected m code cursor owner v ⟨[],e⟩ = terminal e v := by
  simp only [projected,NativeClassJournal14.typed,MirPaid14.pure_bind]

theorem projected_cons (m : Meter) (code : ClassCompilation.Program)
    (cursor owner : Nat) (v : State) (x : Op) (s : Scan) :
    projected m code cursor owner v (s.cons x) =
      MirPaid14.bind (MirPaidClassUnion14.step m code cursor (owner+16) v x.item x.incoming)
        (fun w => projected m code cursor (owner+19) w s) := by
  simp only [projected,Scan.cons,NativeClassJournal14.typed,bind_assoc]

theorem factor (charset : CharsetMatch.Image mir) (m : Meter) (code : ClassCompilation.Program)
    (fuel owner : Nat) (seen : Bool) (v : State) (cell : InputCell) :
    ordered (scan i route esc a r start fuel owner seen cell).ops ∧
    MirPaidClassWalk14.walk m i route esc code a r start fuel owner seen v cell =
      projected m code start owner v (scan i route esc a r start fuel owner seen cell) := by
  induction fuel generalizing owner seen v cell with
  | zero =>
    rw [scan,projected_stop,MirPaidClassWalk14.walk]
    refine ⟨by simp [ordered],?_⟩
    cases e : read cell r <;> simp only [endOfFuel,e,Bind.bind,MirPaid14.lift_none,
      MirPaid14.lift_some] <;> rfl
  | succ n ih =>
    obtain ⟨good,eq⟩ := NativeClassScan14.one m i route esc charset code a r start n owner seen v cell
    rw [eq,scan]
    cases e : edge i route esc a r start owner seen cell with
    | stop stop => exact ⟨by simp [ordered],(projected_stop _ _ _ _ _ _).symm⟩
    | call x next =>
      rw [e] at good
      have tail := (ih (owner+19) true v next).1
      refine ⟨?_,?_⟩
      · intro y mem
        rcases List.mem_cons.mp mem with same | rest
        · subst y; exact good
        · exact tail y rest
      · simp only [NativeClassScan14.edgeRun,projected_cons]
        congr 1
        funext w
        exact (ih (owner+19) true w next).2

structure Returned where
  machine : Physical
  exit : Exit

def finish (e : Exit) (w : Physical) : Exec Returned := MirPaid14.pure ⟨w,e⟩

def walk (m : Meter) (cap : Nat) (f : Region) (kept : List Place) :
    Nat → Nat → Bool → Physical → InputCell → Exec Returned
  | 0,_,_,w,cell => finish (endOfFuel r start cell) w
  | n+1,owner,seen,w,cell =>
    match edge i route esc a r start owner seen cell with
    | .stop e => finish e w
    | .call x next => MirPaid14.bind (NativeClassStep14.advance m start cap f w x kept)
        (fun w' => walk m cap f kept n (owner+19) true w' next)

theorem interleave (m : Meter) (cap : Nat) (f : Region) (kept : List Place)
    (fuel owner : Nat) (seen : Bool) (w : Physical) (cell : InputCell) :
    let plan := scan i route esc a r start fuel owner seen cell
    walk i route esc a r start m cap f kept fuel owner seen w cell =
      MirPaid14.bind (NativeClassJournal14.run m start cap f kept plan.ops w) (finish plan.exit) := by
  dsimp only
  induction fuel generalizing owner seen w cell with
  | zero => simp only [walk,scan,NativeClassJournal14.run,MirPaid14.pure_bind]
  | succ n ih =>
    rw [walk,scan]
    cases e : edge i route esc a r start owner seen cell with
    | stop stop => simp only [NativeClassJournal14.run,MirPaid14.pure_bind]
    | call x next =>
      simp only [Scan.cons,NativeClassJournal14.run,bind_assoc]
      congr 1
      funext t
      exact ih (owner+19) true t next

end RegexRel.SourceMatch.Trust.NativeClassWalk14
