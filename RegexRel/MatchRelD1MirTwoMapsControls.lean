module

public import RegexRel.MatchRelD1MirTwoMapsBackend
public import RegexRel.MatchRelD1MirKeysRefine
public import RegexRel.MatchRelD1MirLiveControls

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

open MatchRelD1MirIntern (Callees Laws)
open MatchRelD1MirKeys (equal equalVector capturedKeys captured_key_eq_exact captured_form_eq_exact)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open RustResidualCache (Entry)
open RustResidualMatch (Model Stop)
open MatchRelD3MirAntimirov (Fault)
open MatchRelD2MemoWalk (PrivateMemo)

def findBucket (same : K → K → Bool) (hash : K → UInt64) (key : K) :
    List (Entry K Nat) → Option Nat
  | [] => none
  | row :: tail => if row.bucket = hash key ∧ same row.key key = true then some row.value
    else findBucket same hash key tail

def keyCallees (same : K → K → Bool) (hash : K → UInt64) : Callees K (List (Entry K Nat)) :=
  ⟨fun ids key => findBucket same hash key ids,fun ids key value => ⟨hash key,key,value⟩ :: ids,
    id,fun states key => states ++ [key]⟩

theorem keyCallees_laws [DecidableEq K] (same : K → K → Bool) (hash : K → UInt64)
    (exactEq : ∀ a b, same a b = true ↔ a = b) : Laws (keyCallees same hash) := by
  refine ⟨?_,fun _ => rfl,fun _ _ => rfl⟩
  intro ids key query value
  by_cases eq : query = key
  · subst query
    simp [keyCallees,findBucket,exactEq]
  · simp [keyCallees,findBucket,exactEq,eq,Ne.symm eq]

def regBuckets (word selector : Reg → UInt64) : Callees Reg (List (Entry Reg Nat)) :=
  keyCallees (equal capturedKeys word) selector

theorem reg_buckets_laws (word selector : Reg → UInt64) : Laws (regBuckets word selector) :=
  keyCallees_laws _ _ (captured_key_eq_exact word)

theorem reg_buckets_projection (word selector : Reg → UInt64) :
    regBuckets word selector = keyCallees (fun a b => decide (a = b)) selector := by
  have comparator : equal capturedKeys word = fun a b => decide (a = b) := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    exact (captured_key_eq_exact word a b).trans (by simp)
  rw [regBuckets,comparator]

def formBuckets (word : Reg → UInt64) (selector : NormalForm → UInt64) :
    Callees NormalForm (List (Entry NormalForm Nat)) :=
  keyCallees (fun a b => equalVector capturedKeys word a.val b.val) selector

theorem form_buckets_laws (word : Reg → UInt64) (selector : NormalForm → UInt64) :
    Laws (formBuckets word selector) := by
  apply keyCallees_laws
  intro a b
  exact (captured_form_eq_exact word a.val b.val).trans Subtype.ext_iff.symm

def edgeSame (a b : EdgeKey) : Bool := decide (a.1 = b.1 ∧ a.2.val = b.2.val)

theorem edge_same_iff (a b : EdgeKey) : edgeSame a b = true ↔ a = b := by
  simp only [edgeSame,decide_eq_true_eq]
  exact ⟨fun h => Prod.ext h.1 (Subtype.ext h.2),fun h => h ▸ ⟨rfl,rfl⟩⟩

def rustEdgeWords (key : EdgeKey) : UInt64 × UInt32 :=
  (UInt64.ofNat key.1,UInt32.ofNat key.2.val)

/-- The selected native tuple fields represent exactly the logical key
under the state-id width bound. Every char fits its native field. -/
theorem rust_edge_words_exact (a b : EdgeKey) (fitsA : a.1 < 2^64) (fitsB : b.1 < 2^64) :
    edgeSame a b = true ↔ rustEdgeWords a = rustEdgeWords b := by
  rw [edge_same_iff]
  constructor
  · exact congrArg rustEdgeWords
  · intro same
    have idEq := congrArg (fun x : UInt64 × UInt32 => x.1.toNat) same
    have charEq := congrArg (fun x : UInt64 × UInt32 => x.2.toNat) same
    simp only [rustEdgeWords,UInt64.toNat_ofNat_of_lt' fitsA,UInt64.toNat_ofNat_of_lt' fitsB] at idEq
    simp only [rustEdgeWords,UInt32.toNat_ofNat_of_lt' (scalar_word_fits a.2),
      UInt32.toNat_ofNat_of_lt' (scalar_word_fits b.2)] at charEq
    exact Prod.ext idEq (Subtype.ext charEq)

def constantOuter : Callees EdgeKey (List (Entry EdgeKey Nat)) := keyCallees edgeSame (fun _ => 0)

theorem constant_outer_laws : Laws constantOuter := keyCallees_laws _ _ edge_same_iff

/-- A diagnostic transition function leaves a count of calls to the
private memo. It allows distinct keys in both maps under a forced bucket. -/
def diagnosticModel : Model Reg where
  step := fun _ _ => .eps
  accept := fun _ => false
  dead := fun _ => false
  language := fun _ => 0
  accepts := by intro k; simp
  rejects := by intro k ignored; rfl
  consumes := by intro k c; simp

def diagnosticMemo : PrivateMemo diagnosticModel Nat where
  Valid := fun _ => True
  resolve := fun n _ _ => (.eps,n + 1)
  exact := by intros; exact ⟨rfl,trivial⟩

abbrev KeyTrace := TwoResult Reg (List (Entry Reg Nat)) (List (Entry EdgeKey Nat)) Nat

def dualCollisionTrace (worker : Worker) (cap : Nat) : Except Fault KeyTrace :=
  executeTwoMaps diagnosticModel worker (regBuckets (fun _ => 0) (fun _ => 0)) [] constantOuter []
    (fun key => [key]) diagnosticMemo ⟨cap,1,2^64 - 1⟩ constantSamples "aaba" .null 0

structure DualSummary where
  stop : Stop
  innerKeys : List (UInt64 × Reg × Nat)
  outerKeys : List (UInt64 × Nat × Nat × Nat)
  charges : Nat
  polls : Nat
  memoCalls : Nat
  deriving DecidableEq

def dualSummary (trace : KeyTrace) : DualSummary :=
  ⟨trace.stop,trace.live.store.ids.map (fun e => (e.bucket,e.key,e.value)),
    trace.live.outer.map (fun e => (e.bucket,e.key.1,e.key.2.val,e.value)),
    trace.live.generated,trace.polls,trace.memo⟩

/-- The final (1,'a') is a genuine outer hit despite a different key in
front of it. Two distinct residual keys also occupy one inner bucket. -/
theorem two_map_full_cap_revisit (worker : Worker) :
    (dualCollisionTrace worker 2).map dualSummary =
      .ok ⟨.decided false,[(0,.eps,1),(0,.null,0)],[(0,1,98,1),(0,1,97,1),(0,0,97,1)],4,4,3⟩ := by
  cases worker <;> with_unfolding_all rfl

theorem two_map_full_cap_refusal (worker : Worker) :
    (dualCollisionTrace worker 1).map dualSummary =
      .ok ⟨.stateLimit,[(0,.null,0)],[],1,1,1⟩ := by
  cases worker <;> with_unfolding_all rfl

end RegexRel.MatchRelD1MirInit
