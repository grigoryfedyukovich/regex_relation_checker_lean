module

public import RegexRel.SourceMatch.Trust.NativeClassRefusalCapture14

/-! Retain the typed cursor at the point where the physical payment
requires it. A member gate holds the cursor returned by that item's
captured scan. Publication holds the returned closing-bracket cursor. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistPosition14

open NativeClassRefusalCapture14 (Observed Snapshot)
open NativeClassScan14 (InputCell Exit)
open NativeClassReplay14 (Caller)
open NativeClassJournal14 (Op)
open MirPaid14 (Meter Exec lift)
open MirBorrow14 (Ref)
open MatchRelB2MirEndpoint (Address)
open NativeSuffix14 (nextIndex)

inductive Phase where
  | member
  | publication
  deriving DecidableEq, Repr

structure Reached where
  snapshot : Snapshot
  cursor : InputCell
  phase : Phase

structure Located (α : Type) where
  receipt : Exec α
  live : Option Reached

def Located.erase (x : Located α) : Observed α :=
  ⟨x.receipt,x.live.map Reached.snapshot⟩

def plain (x : Exec α) : Located α := ⟨x,none⟩

def attach (x : Observed α) (cell : InputCell) (phase : Phase) : Located α :=
  ⟨x.receipt,x.live.map fun state => ⟨state,cell,phase⟩⟩

@[simp] theorem erase_plain (x : Exec α) :
    (plain x).erase = NativeClassRefusalCapture14.plain x := by rfl

@[simp] theorem erase_attach (x : Observed α) (cell : InputCell) (phase : Phase) :
    (attach x cell phase).erase = x := by
  cases x
  simp [attach,Located.erase,Option.map_map,Function.comp_def]

def bind (x : Located α) (k : α → Located β) : Located β :=
  let y := NativeClassRefusalCapture14.bind x.erase (fun a => (k a).erase)
  ⟨y.receipt,match x.receipt.output with
    | .error _ => x.live
    | .ok none => none
    | .ok (some a) => (k a).live⟩

@[simp] theorem erase_bind (x : Located α) (k : α → Located β) :
    (bind x k).erase = NativeClassRefusalCapture14.bind x.erase (fun a => (k a).erase) := by
  rcases x with ⟨⟨_,result⟩,_⟩
  cases result with
  | error _ => rfl
  | ok value => cases value <;> rfl

structure Plan where
  terms : List (Op × InputCell)
  exit : Exit

def Plan.erase (x : Plan) : NativeClassWalk14.Scan :=
  ⟨x.terms.map Prod.fst,x.exit⟩

variable {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir))
  (route : ClassRoute.Image mir) (esc : EscapeCursor13.Image (Artifact.rows mir))
  (a : Address) (r : Ref) (start : Nat)

def scan : Nat → Nat → Bool → InputCell → Plan
  | 0,_,_,cell => ⟨[],NativeClassWalk14.endOfFuel r start cell⟩
  | n+1,owner,seen,cell =>
    match NativeClassScan14.edge i route esc a r start owner seen cell with
    | .stop stop => ⟨[],stop⟩
    | .call term next =>
      let tail := scan n (owner+19) true next
      ⟨(term,next)::tail.terms,tail.exit⟩

theorem erase_scan (fuel owner : Nat) (seen : Bool) (cell : InputCell) :
    (scan i route esc a r start fuel owner seen cell).erase =
      NativeClassWalk14.scan i route esc a r start fuel owner seen cell := by
  induction fuel generalizing owner seen cell with
  | zero => rfl
  | succ n ih =>
    rw [scan,NativeClassWalk14.scan]
    cases reached : NativeClassScan14.edge i route esc a r start owner seen cell with
    | stop => rfl
    | call term next =>
      have eq := ih (owner+19) true next
      change (NativeClassWalk14.Scan.cons term (scan i route esc a r start n (owner+19) true next).erase) = _
      rw [eq]

def members (m : Meter) (cursor : Nat) (c : Caller) :
    List (Op × InputCell) → NativeClassStep14.Machine → Located NativeClassStep14.Machine
  | [],w => plain (MirPaid14.pure w)
  | (term,next)::ts,w =>
    let step := NativeClassStep14.advance m cursor c.cap c.f w term c.kept
    let one : Observed NativeClassStep14.Machine :=
      ⟨step,match step.output with
        | .error _ => NativeClassRefusalCapture14.member c w term
        | .ok _ => none⟩
    bind (attach one next .member) (members m cursor c ts)

theorem erase_members (m : Meter) (cursor : Nat) (c : Caller)
    (ts : List (Op × InputCell)) (w : NativeClassStep14.Machine) :
    (members m cursor c ts w).erase = NativeClassRefusalCapture14.members m cursor c (ts.map Prod.fst) w := by
  induction ts generalizing w with
  | nil => rfl
  | cons term rest ih =>
    cases term
    simp only [members,List.map_cons,erase_bind,erase_attach,NativeClassRefusalCapture14.members]
    congr 1
    funext next
    exact ih next

def replay (im : NativeClassReplay14.Image raw manifest) (a : Address) (r : Ref)
    (start fuel owner : Nat) (cell : InputCell) (m : Meter) (c : Caller) : Located NativeClassWalk14.Returned :=
  match NativeClassBoot14.run c.cap c.f c.s c.u.bytes c.u.owners (nextIndex c.limit) with
  | none => plain (lift none)
  | some boot =>
    let plan := scan im.parser im.sets.norm.classes.sh.esc.cls im.esc a r start fuel owner false cell
    bind (members m start c plan.terms (NativeClassSeries14.initial c.limit boot c.locals))
      (fun w => plain (NativeClassWalk14.finish plan.exit w))

theorem erase_replay (im : NativeClassReplay14.Image raw manifest) (a : Address) (r : Ref)
    (start fuel owner : Nat) (cell : InputCell) (m : Meter) (c : Caller) :
    (replay im a r start fuel owner cell m c).erase =
      NativeClassRefusalCapture14.replay im a r start fuel owner cell m c := by
  have plan := erase_scan im.parser im.sets.norm.classes.sh.esc.cls im.esc a r start fuel owner false cell
  cases boot : NativeClassBoot14.run c.cap c.f c.s c.u.bytes c.u.owners (nextIndex c.limit) with
  | none => simp [replay,NativeClassRefusalCapture14.replay,boot]
  | some arrived =>
    simp only [replay,NativeClassRefusalCapture14.replay,boot,erase_bind,erase_members,erase_plain]
    change NativeClassRefusalCapture14.bind (NativeClassRefusalCapture14.members m start c
        (Plan.erase _).ops _) (fun w => NativeClassRefusalCapture14.plain (NativeClassWalk14.finish (Plan.erase _).exit w)) = _
    rw [plan]
    rfl

def finish (m : Meter) (c : Caller) (s : MirCursor14.Cursor RegexSourceLanguage.Policy)
    (start : Nat) (invert : Bool) (out : NativeClassWalk14.Returned) : Located NativeClassEnd14.ReturnedClass :=
  let result := NativeClassRefusalCapture14.finish m c s start invert out
  match out.exit with
  | some (.ok (last,_)) => attach result last .publication
  | _ => plain result.receipt

@[simp] theorem erase_finish (m : Meter) (c : Caller) (s : MirCursor14.Cursor RegexSourceLanguage.Policy)
    (start : Nat) (invert : Bool) (out : NativeClassWalk14.Returned) :
    (finish m c s start invert out).erase = NativeClassRefusalCapture14.finish m c s start invert out := by
  cases result : out.exit with
  | none => simp [finish,NativeClassRefusalCapture14.finish,NativeClassRefusalCapture14.plain,result]
  | some branch =>
    cases branch with
    | error diagnostic => simp [finish,NativeClassRefusalCapture14.finish,NativeClassRefusalCapture14.plain,result]
    | ok pair => cases pair; simp [finish,result]

def parser (im : NativeClassReplay14.Image raw manifest) (m : Meter) (a : Address) (r : Ref)
    (start owner : Nat) (cell : InputCell) (c : Caller) : Located NativeClassEnd14.ReturnedClass :=
  bind (plain (lift (MirBorrow14.read cell r))) fun before =>
  bind (plain (lift (MirClassHead14.negate im.parser im.sets.norm.classes.sh.esc.cls cell r))) fun head =>
  bind (plain (lift (MirBorrow14.read head.cell r))) fun after =>
    bind (replay im a r start (before.input.toList.length+1) owner head.cell m c) (finish m c after start head.chosen)

@[simp] theorem erase_parser (im : NativeClassReplay14.Image raw manifest) (m : Meter) (a : Address) (r : Ref)
    (start owner : Nat) (cell : InputCell) (c : Caller) :
    (parser im m a r start owner cell c).erase = NativeClassRefusalCapture14.parser im m a r start owner cell c := by
  simp only [parser,NativeClassRefusalCapture14.parser,erase_bind,erase_plain,erase_replay,erase_finish]

def atom (im : NativeAtomClass14.Image raw manifest) (m : Meter) (a : Address) (r : Ref)
    (owner : Nat) (cell : InputCell) (c : Caller) : Located NativeClassEnd14.ReturnedClass :=
  bind (plain (lift (NativeAtomClass14.dispatch im r cell))) fun call =>
    parser im.cls.parser m a r call.start owner call.cell c

@[simp] theorem erase_atom (im : NativeAtomClass14.Image raw manifest) (m : Meter) (a : Address) (r : Ref)
    (owner : Nat) (cell : InputCell) (c : Caller) :
    (atom im m a r owner cell c).erase = NativeClassRefusalCapture14.atom im m a r owner cell c := by
  simp only [atom,NativeClassRefusalCapture14.atom,erase_bind,erase_plain,erase_parser]

/-- The added cursor never substitutes a different gate snapshot. -/
theorem locate_atom {raw manifest} {im : NativeAtomClass14.Image raw manifest}
    {m a r owner cell c snap}
    (captured : (NativeClassRefusalCapture14.atom im m a r owner cell c).live = some snap) :
    ∃ reached, (atom im m a r owner cell c).live = some reached ∧ reached.snapshot = snap := by
  have same := congrArg Observed.live (erase_atom im m a r owner cell c)
  exact Option.map_eq_some_iff.mp (same.trans captured)

end RegexRel.SourceMatch.Trust.NativeCoexistPosition14
