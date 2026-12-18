module

public import RegexRel.RegCommit

@[expose] public section
namespace RegexRel.RegRefusal

open RegFile RegPrefix RegLookup
open RustNfaMatch (Key atLimit)
open MirLocals (Context ms)

def label (s : Store) (n : Nat) :=
  let u := write (write (write s 47 .limit) 48 .absent) 49 .absent
  write (clear (write u 51 (.ptr false 8)) 51) 50 (.word n)

def sample (s : Store) (generated ns : Nat) :=
  let u := write (write s 52 (.word generated)) 56 (.ptr false 4)
  write (clear u 56) 55 (.duration ns)

def convert (s : Store) (elapsed : Nat) :=
  write (clear (write s 54 (.ptr false 55)) 54) 53 (.word elapsed)

def packed (s : Store) (n count elapsed : Nat) :=
  let u := clear (clear (clear (clear (clear (clear s 47) 48) 49) 50) 52) 53
  clear (write u 0 (.report n count elapsed)) 37

variable (c : Context) (cur : Key) (seen : Finset Key) (i : Nat) (a : Scalar) (k : Key)

def tagged := label (checked c cur seen i a k) seen.card
def sampled := sample (tagged c cur seen i a k) (i+1) (c.nanos (i+1))
def converted := convert (sampled c cur seen i a k) (ms c (i+1))
def stopped := packed (converted c cur seen i a k) seen.card (i+1) (ms c (i+1))

theorem length_read :
    tickAt 27 (checked c cur seen i a k) = some (28,tagged c cur seen i a k) ∧
    tagged c cur seen i a k 50 = some (.word seen.card) ∧
    tagged c cur seen i a k 37 = some (.key k) := ⟨rfl,rfl,rfl⟩

theorem timing :
    tickAt 28 (tagged c cur seen i a k) = some (29,sampled c cur seen i a k) ∧
    tickAt 29 (sampled c cur seen i a k) = some (30,converted c cur seen i a k) ∧
    converted c cur seen i a k 52 = some (.word (i+1)) ∧
    converted c cur seen i a k 53 = some (.word (ms c (i+1))) := ⟨rfl,rfl,rfl,rfl⟩

theorem finish :
    let u := stopped c cur seen i a k
    tickAt 30 (converted c cur seen i a k) = some (47,u) ∧
    u 0 = some (.report seen.card (i+1) (ms c (i+1))) ∧
    u 8 = some (.keys seen) ∧ u 7 = some (.key cur) ∧ u 37 = none ∧
    u 47 = none ∧ u 48 = none ∧ u 49 = none ∧ u 50 = none ∧ u 52 = none ∧ u 53 = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem report_agrees (n : Nat) :
    let o := MirEntry.answer c (atLimit ⟨cur,seen,i⟩ k) n
    stopped c cur seen i a k 0 = some (.report o.visited o.generated o.analysisMs) ∧
      o.witness = none ∧ o.relation = none ∧ o.status = .stateLimit k := ⟨rfl,rfl,rfl,rfl⟩

end RegexRel.RegRefusal
