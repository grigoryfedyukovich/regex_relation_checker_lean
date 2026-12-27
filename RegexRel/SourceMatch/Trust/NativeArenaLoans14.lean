module

public import RegexRel.SourceMatch.Trust.NativeArena14
public import RegexRel.SourceMatch.Trust.NativePipeline14

/-! Derive the live two-owner store by two allocator transitions from
empty memory. A result reservation uses a third identity. This model
tracks the identities of the Vec owners separately from their byte regions. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeArenaLoans14
open NativeArena14 (Space l r d)
open NativeLoan14 (Place Allocation allocate borrow push issue store release IdsValid)
open NativeNormalize14 (Memory registered)
open NativeSet14 (Region)
open MirNormalization14 (WordInterval project)

def left : Place := ⟨8,0,0⟩
def right : Place := ⟨32,1,0⟩
def dest : Place := ⟨56,2,0⟩

def owner (r : Region) : Allocation Region := ⟨r.owner,0,0,some r,[]⟩

def first (s : Space) : Memory :=
  ⟨1,fun q => if q = 8 then some (owner s.first) else none⟩

def both (s : Space) : Memory :=
  ⟨2,fun q => if q = 32 then some (owner s.second) else (first s).atAddress q⟩

def create (s : Space) : Option (Place × Place × Memory) := do
  let (a,m) ← allocate NativeLoan14.empty l.header s.first
  let (b,m) ← allocate m r.header s.second
  return (a,b,m)

theorem create_exact (s : Space) :
    create s = some (left,right,both s) ∧
    registered (both s) left = some s.first ∧ registered (both s) right = some s.second ∧
    (both s).atAddress d.header = none ∧ IdsValid (both s) := by
  have a : allocate NativeLoan14.empty 8 s.first = some (left,first s) := rfl
  have b : allocate (first s) 32 s.second = some (right,both s) := rfl
  exact ⟨rfl,rfl,rfl,rfl,NativeLoan14.allocate_idsValid
    (NativeLoan14.allocate_idsValid NativeLoan14.empty_idsValid a) b⟩

def lp (s : Space) := issue 8 (owner s.first) .shared
def rp (s : Space) := issue 32 (owner s.second) .shared
def lockL (s : Space) := store (both s) 8 (some (push (owner s.first) .shared))
def lockR (s : Space) := store (lockL s) 32 (some (push (owner s.second) .shared))
def live (s : Space) : Memory :=
  ⟨3,fun q => if q = 56 then some (owner s.output) else (lockR s).atAddress q⟩

def prepare (s : Space) := do
  let (a,b,m) ← create s
  let (x,m) ← borrow m a.address a .shared
  let (y,m) ← borrow m b.address b .shared
  let (z,m) ← allocate m d.header s.output
  return (x,y,z,m)

theorem prepare_exact (s : Space) :
    prepare s = some (lp s,rp s,dest,live s) ∧
    NativeLoan14.read (live s) 8 (lp s) = some s.first ∧
    NativeLoan14.read (live s) 32 (rp s) = some s.second ∧
    registered (live s) dest = some s.output ∧ IdsValid (live s) := by
  have a : borrow (both s) 8 left .shared = some (lp s,lockL s) := rfl
  have b : borrow (lockL s) 32 right .shared = some (rp s,lockR s) := rfl
  have c : allocate (lockR s) 56 s.output = some (dest,live s) := rfl
  have ids := (create_exact s).2.2.2.2
  exact ⟨rfl,rfl,rfl,rfl,NativeLoan14.allocate_idsValid
    (NativeLoan14.borrow_idsValid (NativeLoan14.borrow_idsValid ids a) b) c⟩

def close (s : Space) : Option Memory := do
  let m ← release (live s) 32 (rp s)
  release m 8 (lp s)

theorem close_exact (s : Space) :
    ∃ m, close s = some m ∧ IdsValid m ∧
      NativeLoan14.read m 8 (lp s) = none ∧ NativeLoan14.read m 32 (rp s) = none ∧
      registered m left = some s.first ∧ registered m right = some s.second ∧
      registered m dest = some s.output := by
  let m := store (live s) 32 (some {owner s.second with nextLoan := 1})
  let final := store m 8 (some {owner s.first with nextLoan := 1})
  have a : release (live s) 32 (rp s) = some m := rfl
  have b : release m 8 (lp s) = some final := rfl
  have ids := (prepare_exact s).2.2.2.2
  exact ⟨final,rfl,NativeLoan14.release_idsValid (NativeLoan14.release_idsValid ids a) b,
    rfl,rfl,rfl,rfl,rfl⟩

theorem loaded {s xs ys} (safe : NativeArena14.ok s xs ys) :
    ∃ mem, NativeArena14.init s xs ys = some mem ∧
      NativeNormalize14.read mem (both s) left = some xs ∧
      NativeNormalize14.read mem (both s) right = some ys ∧
      NativeSet14.Ready mem s.output d s.result := by
  obtain ⟨mem,start,hl,hr,ready⟩ := NativeArena14.init_exact safe
  exact ⟨mem,start,hl,hr,ready⟩

end RegexRel.SourceMatch.Trust.NativeArenaLoans14
