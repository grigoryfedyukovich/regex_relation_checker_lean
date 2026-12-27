module

public import RegexRel.SourceMatch.Trust.MirBorrow14
public import RegexRel.RegexConfig
public import RegexRel.MatchRelA4Unsupported
public import RegexRel.MatchReportValidation

/-! The derived Eq bodies read discriminants of the two actual references
in _1/_2. The selected callers obtain one reference through a typed field
projection and the other through the promoted constant. No independent
comparison bit is accepted. The logical tag encoding is subsequently
bound to the captured Debug tables; this is not an ABI theorem. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirEnum14

open MirFrame14
open MirBorrow14 (Cell Ref)
open MatchRelA4Unsupported (ErrorKind FrontendError)
open MatchReportValidation (Verdict)

inductive Value where
  | ref (r : Ref)
  | tag (n : Nat)
  | flag (b : Bool)

def copyable : Value → Bool := fun _ => true

abbrev Locals := Frame Value

def result (left : Cell ρ) (field : ρ → α) (right : Cell α) (tag : α → Nat)
    (f : Locals) : Option Value := do
  let .ref l ← f 1 | none
  let .ref r ← f 2 | none
  let a ← MirBorrow14.read left l
  let b ← MirBorrow14.read right r
  let g ← init f 3 (.tag (tag (field a)))
  let h ← init g 4 (.tag (tag b))
  let (.tag x,h) ← fetch copyable h (.move 3) | none
  let (.tag y,_) ← fetch copyable h (.move 4) | none
  return .flag (x == y)

theorem result_exact (left : Cell ρ) (field : ρ → α) (right : Cell α) (tag : α → Nat)
    (l r : Ref) (a : ρ) (b : α)
    (liveL : MirBorrow14.read left l = some a) (liveR : MirBorrow14.read right r = some b) :
    result left field right tag (args [.ref l,.ref r]) = some (.flag (tag (field a) == tag b)) := by
  simp [result,args,install,put,empty,init,fetch,liveL,liveR]

theorem result_missing_left (left : Cell ρ) (field : ρ → α) (right : Cell α) (tag : α → Nat)
    (l r : Ref) (missing : MirBorrow14.read left l = none) :
    result left field right tag (args [.ref l,.ref r]) = none := by
  simp [result,args,install,put,empty,missing]

structure Slots where
  lhs : Nat
  rhs : Nat
  out : Nat

def Slots.valid (s : Slots) : Prop := s.lhs ≠ s.rhs ∧ s.out ≠ s.lhs ∧ s.out ≠ s.rhs
instance (s : Slots) : Decidable s.valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def callFrame (s : Slots) (l r : Ref) : Locals :=
  put (put empty s.lhs (some (.ref l))) s.rhs (some (.ref r))

/-- MIR's two move operands consume precisely the selected numbered
reference locals. The child does not inherit any other caller local. -/
def invoke (s : Slots) (left : Cell ρ) (field : ρ → α) (right : Cell α) (tag : α → Nat)
    (l r : Ref) : Option Locals :=
  if s.valid then call copyable (result left field right tag) (callFrame s l r)
    [.move s.lhs,.move s.rhs] s.out else none

theorem invoke_exact (s : Slots) (left : Cell ρ) (field : ρ → α) (right : Cell α) (tag : α → Nat)
    (l r : Ref) (a : ρ) (b : α) (valid : s.valid)
    (liveL : MirBorrow14.read left l = some a) (liveR : MirBorrow14.read right r = some b) :
    invoke s left field right tag l r = some (put (put (put (callFrame s l r) s.lhs none) s.rhs none)
      s.out (some (.flag (tag (field a) == tag b)))) := by
  have dif := valid.1
  have outL := valid.2.1
  have outR := valid.2.2
  unfold invoke
  rw [if_pos valid]
  simp [call,collect,fetch,callFrame,init,empty,dif,Ne.symm dif,outL,outR,result_exact _ _ _ _ _ _ _ _ liveL liveR]

/-- A promoted constant has its own live shared reference. The first
argument comes from the supplied live parent and chosen field projection. -/
def compareField (s : Slots) (root : Cell ρ) (r : Ref) (field : ρ → α)
    (constant : α) (tag : α → Nat) : Option Bool := do
  let promoted := MirBorrow14.fresh (root.owner+1) constant
  let (k,cell) ← MirBorrow14.borrow promoted .shared
  let f ← invoke s root field cell tag r k
  let (.flag b,_) ← fetch copyable f (.move s.out) | none
  return b

theorem compare_exact (s : Slots) (root : Cell ρ) (r : Ref) (field : ρ → α)
    (constant : α) (tag : α → Nat) (a : ρ) (valid : s.valid)
    (live : MirBorrow14.read root r = some a) :
    compareField s root r field constant tag = some (tag (field a) == tag constant) := by
  unfold compareField
  dsimp only
  rw [MirBorrow14.borrow_fresh]
  have right := MirBorrow14.read_new (MirBorrow14.fresh (root.owner+1) constant) .shared
  rw [show (MirBorrow14.fresh (root.owner+1) constant).contents = some constant from rfl] at right
  change (invoke s root field (MirBorrow14.push (MirBorrow14.fresh (root.owner+1) constant) .shared)
    tag r (MirBorrow14.handle (MirBorrow14.fresh (root.owner+1) constant) .shared)).bind _ = _
  rw [invoke_exact _ _ _ _ _ _ _ _ _ valid live right]
  simp [fetch]

def orientationTag : RegexConfig.Orientation → Nat
  | .forward => 0 | .reversed => 1 | .auto => 2

def alphabetTag : Alphabet → Nat
  | .ascii => 0 | .unicode => 1

def errorTag : ErrorKind → Nat
  | .syntax => 0 | .unsupported => 1

def verdictTag : Verdict → Nat
  | .yes => 0 | .no => 1 | .unknown => 2 | .unsupported => 3

theorem orientation_eq (a b : RegexConfig.Orientation) : (orientationTag a == orientationTag b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

theorem alphabet_eq (a b : Alphabet) : (alphabetTag a == alphabetTag b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

theorem error_eq (a b : ErrorKind) : (errorTag a == errorTag b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

theorem verdict_eq (a b : Verdict) : (verdictTag a == verdictTag b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- OrientedBackend field 1, represented together with its backend identity. -/
structure Oriented where
  backend : Nat
  orientation : RegexConfig.Orientation

def orient (root : Cell Oriented) (r : Ref) : Option (Bool × Nat) := do
  let clear ← compareField ⟨7,8,6⟩ root r Oriented.orientation .auto orientationTag
  let receiver ← MirBorrow14.read root r
  let dest ← match orientationTag receiver.orientation with
    | 0 => some 5 | 1 => some 6 | 2 => some 5 | _ => none
  return (clear,dest)

theorem orient_exact (root : Cell Oriented) (r : Ref) (a : Oriented)
    (live : MirBorrow14.read root r = some a) :
    orient root r = some (decide (a.orientation = .auto),if a.orientation = .reversed then 6 else 5) := by
  unfold orient
  rw [compare_exact _ _ _ _ _ _ _ (by decide) live,orientation_eq]
  simp only [Option.bind_eq_bind,Option.bind]
  rw [live]
  cases h : a.orientation <;> simp [h,orientationTag]

/-- On the error branch of parsing, project the exact error kind from the
returned FrontendError. The promoted value is Unsupported. -/
def error (root : Cell FrontendError) (r : Ref) : Option Nat :=
  (compareField ⟨13,14,12⟩ root r FrontendError.kind .unsupported errorTag).map
    (fun equal => if equal then 7 else 8)

theorem error_exact (root : Cell FrontendError) (r : Ref) (a : FrontendError)
    (live : MirBorrow14.read root r = some a) :
    error root r = some (if a.kind = .unsupported then 7 else 8) := by
  unfold error
  rw [compare_exact _ _ _ _ _ _ _ (by decide) live,error_eq]
  cases a.kind <;> rfl

/-- Report field 4 comes from the actual report returned by base_report. -/
def report (root : Cell MatchReportValidation.Fields) (r : Ref) : Option Nat :=
  (compareField ⟨32,33,31⟩ root r MatchReportValidation.Fields.verdict .no verdictTag).map
    (fun equal => if equal then 13 else 16)

theorem report_exact (root : Cell MatchReportValidation.Fields) (r : Ref)
    (a : MatchReportValidation.Fields) (live : MirBorrow14.read root r = some a) :
    report root r = some (if a.verdict = .no then 13 else 16) := by
  unfold report
  rw [compare_exact _ _ _ _ _ _ _ (by decide) live,verdict_eq]
  cases a.verdict <;> rfl

/-- Parser field 3 refers to configuration; project config field 0. -/
def alphabet (root : Cell RegexConfig.Config) (r : Ref) : Option Nat :=
  (compareField ⟨5,6,4⟩ root r RegexConfig.Config.alphabet .ascii alphabetTag).map
    (fun equal => if equal then 2 else 10)

theorem alphabet_exact (root : Cell RegexConfig.Config) (r : Ref) (a : RegexConfig.Config)
    (live : MirBorrow14.read root r = some a) :
    alphabet root r = some (if a.alphabet = .ascii then 2 else 10) := by
  unfold alphabet
  rw [compare_exact _ _ _ _ _ _ _ (by decide) live,alphabet_eq]
  cases a.alphabet <;> rfl

/-- The witness validation path inspects the actual report field at bb0.
Unknown/Unsupported never use the replay result. A determining report
uses the actual equality call at bb7 and the observed replay bit at bb8.
A missing replay cannot be treated as successful validation. -/
def witness (root : Cell MatchReportValidation.Fields) (r : Ref) (replay : Option Bool) :
    Option (Bool × Nat) := do
  let report ← MirBorrow14.read root r
  let determines := verdictTag report.verdict == 0 || verdictTag report.verdict == 1
  if !determines then return (true,4)
  else
    let actual ← replay
    let expected ← compareField ⟨9,10,8⟩ root r MatchReportValidation.Fields.verdict .yes verdictTag
    if actual != expected then return (false,9) else return (true,16)

theorem witness_exact (root : Cell MatchReportValidation.Fields) (r : Ref)
    (a : MatchReportValidation.Fields) (replay : Option Bool)
    (live : MirBorrow14.read root r = some a) :
    (witness root r replay).map Prod.fst =
      match MatchReportValidation.claim a.verdict with
      | none => some true
      | some v => replay.map (· == v) := by
  unfold witness
  rw [live]
  have eq := compare_exact ⟨9,10,8⟩ root r MatchReportValidation.Fields.verdict
    .yes verdictTag a (by decide) live
  rw [verdict_eq] at eq
  cases h : a.verdict <;> cases replay <;> simp [h,verdictTag,MatchReportValidation.claim,eq]
  all_goals rename_i b; cases b <;> simp

theorem witness_skip (root : Cell MatchReportValidation.Fields) (r : Ref)
    (a : MatchReportValidation.Fields) (replay : Option Bool)
    (live : MirBorrow14.read root r = some a)
    (skipped : MatchReportValidation.claim a.verdict = none) :
    witness root r replay = some (true,4) := by
  unfold witness
  rw [live]
  cases h : a.verdict <;> simp [h,MatchReportValidation.claim] at skipped
  all_goals simp [h,verdictTag]

end RegexRel.SourceMatch.Trust.MirEnum14
