module

public import RegexRel.SourceMatch.Trust.Decode
public import RegexRel.SourceMatch.TimedBody

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open MatchRelA4Matches (Operand)
open MatchRelC3Timed (Fault)

structure AdditionSite where
  pairLocal : Nat
  sourceLocal : Nat
  increment : Nat
  successor : Nat
  deriving DecidableEq, Repr

/-- MIR bb20 must compute overflow into tuple field 1, require the negated
flag, repeat the same operands in the diagnostic, and declare unreachable
unwinding. Recognize these pieces independently of the two numeric locals. -/
def decodeAddition (block : PublicPin.Block) : Option AdditionSite := do
  let [statement] := block.statements | none
  let (destination, text) ← splitPair " = " statement
  let pair ← localIndex destination
  let (operand, literal) ← splitPair ", " (← between "AddWithOverflow(" ");" text)
  let .copy source ← decodeOperand operand | none
  let amount ← natural (← between "const " "_usize" literal)
  let assertion ← stripPrefix "assert(!move (" block.terminator
  let (flag, text) ← splitPair
    ".1: bool), \"attempt to compute `{} + {}`, which would overflow\", " assertion
  guard ((← localIndex flag) == pair)
  let (diagnostic, jump) ← splitPair ") -> [success: " text
  let (left, right) ← splitPair ", " diagnostic
  guard (left == operand && right == literal)
  let target ← label (← stripSuffix ", unwind unreachable];" jump)
  return ⟨pair, source, amount, target⟩

def decodeSumRead (block : PublicPin.Block) : Option (Nat × Nat) := do
  let statement ← block.statements.head?
  let (destination, text) ← splitPair " = " statement
  let pair ← localIndex (← between "move (" ".0: usize);" text)
  return (← localIndex destination, pair)

def readsSum (site : AdditionSite) (block : PublicPin.Block) : Bool :=
  decodeSumRead block == some (site.sourceLocal, site.pairLocal)

def AdditionSite.step (site : AdditionSite) (width value : Nat) : Except Fault (Nat × Nat) :=
  let pair := ((value + site.increment) % width, decide (width ≤ value + site.increment))
  if pair.2 then .error .overflow else .ok (site.successor, pair.1)

theorem AdditionSite.step_ok (site : AdditionSite) {width value : Nat}
    (safe : value + site.increment < width) :
    site.step width value = .ok (site.successor, value + site.increment) := by
  simp [AdditionSite.step, Nat.mod_eq_of_lt safe, Nat.not_le_of_gt safe]

theorem AdditionSite.step_abort (site : AdditionSite) {width value : Nat}
    (overflow : width ≤ value + site.increment) :
    site.step width value = .error .overflow := by
  simp [AdditionSite.step, overflow]

def pinnedAddition : AdditionSite := ⟨36, 13, 1, 21⟩

theorem decode_pinned_addition :
    PublicPin.pin6609.blocks[20]?.bind decodeAddition = some pinnedAddition := by
  decide +kernel

theorem reads_pinned_sum :
    (PublicPin.pin6609.blocks[21]?.map (readsSum pinnedAddition)) = some true := by
  decide +kernel

def workerCounterTypes : List String :=
  ["    let mut _36: (usize, bool);", "                    let mut _13: usize;"]

structure WorkerCounterCertificate (rows : List String) where
  body : PublicPin.Bound PublicPin.pin6609 rows
  types : ∀ declaration ∈ workerCounterTypes, declaration ∈ PublicPin.pin6609.localDecls rows
  site : AdditionSite
  decoded : PublicPin.pin6609.blocks[20]?.bind decodeAddition = some site
  sum : PublicPin.pin6609.blocks[site.successor]?.map (readsSum site) = some true

def certifyWorkerCounter (rows : List String) : Option (WorkerCounterCertificate rows) :=
  if checked : PublicPin.pin6609.check rows = true then
    if types : workerCounterTypes.all (PublicPin.pin6609.localDecls rows).contains = true then
      some ⟨PublicPin.Body.check_iff.mp checked,
        fun declaration mem => List.contains_iff_mem.mp (List.all_eq_true.mp types declaration mem),
        pinnedAddition, decode_pinned_addition, reads_pinned_sum⟩
    else none
  else none

theorem certified_worker_counter {rows} (cert : WorkerCounterCertificate rows) (generated : Nat) :
    cert.site.step (2^64) generated =
      let pair := Timed.addOne generated
      if pair.2 then .error .overflow else .ok (21, pair.1) := by
  have fixed := Option.some.inj (cert.decoded.symm.trans decode_pinned_addition)
  rw [fixed]
  rfl

theorem certified_worker_advances_counter {rows} (cert : WorkerCounterCertificate rows)
    {generated : Nat} (safe : generated + 1 < 2^64) :
    cert.site.step (2^64) generated = .ok (21, generated + 1) := by
  rw [certified_worker_counter, Timed.addOne_safe safe]
  rfl

theorem certified_worker_overflow_aborts {rows} (cert : WorkerCounterCertificate rows)
    {generated : Nat} (overflow : 2^64 ≤ generated + 1) :
    cert.site.step (2^64) generated = .error .overflow := by
  rw [certified_worker_counter]
  simp [Timed.addOne_aborts overflow]

end RegexRel.SourceMatch.Trust
