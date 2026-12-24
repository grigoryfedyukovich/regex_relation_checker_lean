module

public import RegexRel.SourceMatch.Trust.GuardMir
public import RegexRel.SourceMatch.Budget

/-! The normal-return CFG of `remaining_budget`. Each instruction form
fixes its local operands. Edges and comparisons come from the MIR.
The outer option in the interpreter denotes a machine failure. A returned
Rust None is a successful execution that exhausted the deadline. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BudgetMir10

open PublicPin (Body Block Bound)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax)

inductive Compare where
  | ge | gt | le | lt | eq | ne
  deriving DecidableEq, Repr

def Compare.apply (cmp : Compare) (lhs rhs : UInt64) : Bool :=
  match cmp with
  | .ge => decide (rhs ≤ lhs)
  | .gt => decide (rhs < lhs)
  | .le => decide (lhs ≤ rhs)
  | .lt => decide (lhs < rhs)
  | .eq => lhs == rhs
  | .ne => lhs != rhs

/-- Instruction operands have fixed typed places. `test` uses _3 and _8,
`subtract` uses the cloned config _9.2 and _3. -/
inductive Op where
  | millis (next : Nat)
  | convert (next : Nat)
  | unwrap (next : Nat)
  | test (cmp : Compare) (onZero other : Nat)
  | refuse (next : Nat)
  | cloneConfig (next : Nat)
  | subtract (next : Nat)
  | commit (next : Nat)
  | ret
  deriving DecidableEq, Repr

def strip (s before after : String) : Option String := do
  let ["", rest] := s.splitOn before | none
  let [x, ""] := rest.splitOn after | none
  return x

def number (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (toString n == s)
  return n

def gotoTarget (s : String) := (strip s "goto -> bb" ";").bind number

def callTarget (s lhs : String) :=
  (strip s (lhs ++ " -> [return: bb") ", unwind unreachable];").bind number

def readCompare : String → Option Compare
  | "Ge" => some .ge
  | "Gt" => some .gt
  | "Le" => some .le
  | "Lt" => some .lt
  | "Eq" => some .eq
  | "Ne" => some .ne
  | _ => none

def readBlock (b : Block) : Option Op := do
  let t := b.terminator
  match b.statements with
  | ["_6 = &_2;"] =>
    return .millis (← callTarget t "_5 = Duration::as_millis(move _6)")
  | [] =>
    if t == "return;" then return .ret
    if let some n := callTarget t "_4 = <u64 as TryFrom<u128>>::try_from(move _5)" then
      return .convert n
    if let some n := callTarget t "_3 = Result::<u64, TryFromIntError>::unwrap_or(move _4, const core::num::<impl u64>::MAX)" then
      return .unwrap n
    return .cloneConfig (← callTarget t "_9 = <Config as Clone>::clone(copy _1)")
  | ["_8 = copy ((*_1).2: u64);", op] =>
    let cmp ← readCompare (← strip op "_7 = " "(copy _3, move _8);")
    let [onZero, other] := (← strip t "switchInt(move _7) -> [0: bb" "];").splitOn ", otherwise: bb" | none
    return .test cmp (← number onZero) (← number other)
  | ["_0 = std::option::Option::<Config>::None;"] => return .refuse (← gotoTarget t)
  | ["_10 = SubWithOverflow(copy (_9.2: u64), copy _3);"] =>
    let lead := r#"assert(!move (_10.1: bool), "attempt to compute `{} - {}`, which would overflow", copy (_9.2: u64), copy _3) -> [success: bb"#
    return .subtract (← number (← strip t lead ", unwind unreachable];"))
  | ["(_9.2: u64) = move (_10.0: u64);", "_11 = move _9;",
      "_0 = std::option::Option::<Config>::Some(move _11);"] =>
    return .commit (← gotoTarget t)
  | _ => none

abbrev Graph := List Op

def normal : Graph :=
  [.millis 1, .convert 2, .unwrap 3, .test .ge 5 4, .refuse 8,
   .cloneConfig 6, .subtract 7, .commit 8, .ret]

def readGraph (b : Body) : Option Graph := do
  guard (b.signature == "fn remaining_budget(_1: &Config, _2: Duration) -> std::option::Option<Config> {")
  b.blocks.mapM readBlock

def certified (b : Body) : Option {g : Graph // readGraph b = some g ∧ g = normal} :=
  match _h : readGraph b with
  | none => none
  | some g => if ok : g = normal then some ⟨g,rfl,ok⟩ else none

def admit (bodies : List Body) : Bool :=
  (bodies.find? (·.first == 76436)).any (fun b => (certified b).isSome)

/-- Live locals at block boundaries. _1 is read-only throughout.
The Duration contract supplies its whole millisecond count in _5. -/
inductive Live where
  | argument (milliseconds : Nat)
  | u128 (value : Nat)
  | tried (value : Option UInt64)
  | used (value : UInt64)
  | worker (copyOfConfig : NativeConfig) (elapsed : UInt64)
  | subtracted (copyOfConfig : NativeConfig) (difference : UInt64)
  | out (result : Option NativeConfig)

def tryU64 (n : Nat) : Option UInt64 :=
  if n ≤ wordMax then some (UInt64.ofNat n) else none

def tick (cfg : NativeConfig) : Op → Live → Option (Nat × Live)
  | .millis toPC, .argument n => some (toPC, .u128 n)
  | .convert toPC, .u128 x => some (toPC, .tried (tryU64 x))
  | .unwrap toPC, .tried t => some (toPC, .used (t.getD (UInt64.ofNat wordMax)))
  | .test op onZero other, .used n =>
    some (if op.apply n cfg.deadline then other else onZero, .used n)
  | .refuse toPC, .used _ => some (toPC, .out none)
  | .cloneConfig toPC, .used n => some (toPC, .worker cfg n)
  | .subtract toPC, .worker w n =>
    if w.deadline < n then none else some (toPC, .subtracted w (w.deadline - n))
  | .commit toPC, .subtracted w diff =>
    some (toPC, .out (some {w with deadline := diff}))
  | _, _ => none

def run (g : Graph) (cfg : NativeConfig) : Nat → Nat → Live → Option (Option NativeConfig)
  | 0, _, _ => none
  | fuel+1, pc, live => do
    let op ← g[pc]?
    match op, live with
    | .ret, .out answer => some answer
    | _, _ =>
      let (dest, after) ← tick cfg op live
      run g cfg fuel dest after

def exec (g : Graph) (cfg : NativeConfig) (ms : Nat) :=
  run g cfg 8 0 (.argument ms)

theorem converted (ms : Nat) :
    (tryU64 ms).getD (UInt64.ofNat wordMax) = Guarded.usedMillis ms := by
  by_cases h : ms ≤ wordMax
  · simp [tryU64, h, Guarded.usedMillis]
  · simp [tryU64, h, Guarded.usedMillis, Nat.min_eq_right (Nat.le_of_not_ge h)]

theorem normal_exec (cfg : NativeConfig) (ms : Nat) :
    exec normal cfg ms = some (Guarded.remaining cfg ms) := by
  change run normal cfg 5 3 (.used ((tryU64 ms).getD (UInt64.ofNat wordMax))) = _
  rw [converted]
  let used := Guarded.usedMillis ms
  change run normal cfg 4 (if decide (cfg.deadline ≤ used) then 4 else 5) (.used used) = _
  by_cases h : cfg.deadline ≤ used
  · rw [ite_eq_left (decide_eq_true h)]
    unfold Guarded.remaining
    rw [ite_eq_left h]
    rfl
  · rw [ite_eq_right (by simpa using h)]
    change (if cfg.deadline < used then (none : Option (Nat × Live)) else
        some (7, Live.subtracted cfg (cfg.deadline - used))).bind
        (fun pair => run normal cfg 2 pair.1 pair.2) = _
    rw [ite_eq_right (fun lt => h (UInt64.le_of_lt lt))]
    unfold Guarded.remaining
    rw [ite_eq_right h]
    rfl

structure Image (rows : List String) where
  graph : Graph
  body : Body
  position : body.first = 76436
  bound : Bound body rows
  parsed : readGraph body = some graph
  checked : graph = normal

def load (rows : List String) : Option (Image rows) := do
  let some b := Fix04.PublicPin.pinBodies.find? (·.first == 76436) | none
  if pos : b.first = 76436 then
    if ok : b.check rows = true then
      let g ← certified b
      return ⟨g.val,b,pos,Body.check_iff.mp ok,g.property.1,g.property.2⟩
    else none
  else none

theorem Image.correct {rows} (i : Image rows) (cfg : NativeConfig) (ms : Nat) :
    exec i.graph cfg ms = some (Guarded.remaining cfg ms) := by
  rw [i.checked, normal_exec]

theorem Image.instruction_execution {rows} (i : Image rows) (cfg : NativeConfig) (ms : Nat) :
    i.body.codeAt rows = i.body.program ∧ readGraph i.body = some i.graph ∧
      exec i.graph cfg ms = some (Guarded.remaining cfg ms) :=
  ⟨i.bound.code, i.parsed, i.correct cfg ms⟩

end RegexRel.SourceMatch.Trust.BudgetMir10
