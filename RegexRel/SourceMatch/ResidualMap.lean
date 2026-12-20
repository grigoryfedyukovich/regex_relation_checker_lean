module

public import RegexRel.MatchRelD1MirTwoMapsControls
public import RegexRel.MatchRelD1MirMemoSharingBudget
public import RegexRel.MatchRelD1MirMemoPeak
public import RegexRel.MatchRelD1MirResidualCounts

/-!
# Concrete maps for the two residual loops

The ordinary Rust table service is specified at its get/insert boundary.
A finite witness keeps the hash, key and native index in an array. Even a
single shared bucket works. Inserts append only after an actual miss in
the loops. Shared keys are compared with the captured structural tests.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Residual

open MatchRelD1MirIntern (Callees Laws)
open MatchRelD1MirInit
open MatchRelD1MirKeys (capturedKeys equal equalVector captured_key_eq_exact captured_form_eq_exact)
open RustResidualCache (Entry)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm initialForm)
open RustResidualMatch (run brzozowski antimirov)
open RustPublicParsedMatch (sourceWord)
open MatchSource (Samples limits clock residualPolls)
open MatchRelD3MirAntimirov (Config Fault)
open MatchReport (RawResult)

structure Key (K : Type) where
  tag : K → UInt64
  same : K → K → Bool
  exact : ∀ a b, same a b = true ↔ a = b

abbrev Rows (K : Type) := Array (Entry K Nat)

variable {K : Type}

def Key.get (k : Key K) (rows : Rows K) (a : K) : Option Nat :=
  findBucket k.same k.tag a rows.toList.reverse

def Key.put (k : Key K) (rows : Rows K) (a : K) (index : Nat) : Rows K :=
  rows.push ⟨k.tag a, a, index⟩

def Key.operations (k : Key K) : Callees K (Rows K) :=
  ⟨k.get,k.put,id,fun states a => (states.toArray.push a).toList⟩

theorem Key.empty (k : Key K) (a : K) : k.operations.get #[] a = none := rfl

theorem Key.put_get [DecidableEq K] (k : Key K) (rows : Rows K) (a b : K) (i : Nat) :
    k.get (k.put rows a i) b = if b = a then some i else k.get rows b := by
  by_cases h : b = a
  · subst b
    simp [get,put,findBucket,k.exact]
  · simp [get,put,findBucket,k.exact,h,Ne.symm h]

theorem Key.laws [DecidableEq K] (k : Key K) : Laws k.operations :=
  ⟨k.put_get, fun _ => rfl, fun s x => by simp [operations]⟩

def regKey (word tag : Reg → UInt64) : Key Reg :=
  ⟨tag,equal capturedKeys word,captured_key_eq_exact word⟩

def formKey (word : Reg → UInt64) (tag : NormalForm → UInt64) : Key NormalForm :=
  ⟨tag,fun a b => equalVector capturedKeys word a.val b.val,
    fun a b => (captured_form_eq_exact word a.val b.val).trans Subtype.ext_iff.symm⟩

def edgeKey (tag : EdgeKey → UInt64) : Key EdgeKey :=
  ⟨tag,edgeSame,edge_same_iff⟩

def reg := regKey (fun _ => 0) (fun _ => 0)
def form := formKey (fun _ => 0) (fun _ => 0)
def edge := edgeKey (fun _ => 0)

theorem native_transition (tag : EdgeKey → UInt64) (a b : EdgeKey)
    (ha : a.1 < 2^64) (hb : b.1 < 2^64) :
    (edgeKey tag).same a b = true ↔ rustEdgeWords a = rustEdgeWords b :=
  rust_edge_words_exact a b ha hb

def brzoRaw (hash : MatchRelD2Steps.MemoKey → UInt64) (start : Reg)
    (input : String) (cfg : Config) (samples : Samples) : Except Fault RawResult :=
  brzozowskiWithTwoMaps reg.operations #[] edge.operations #[] (fun a => [a])
    hash start input cfg samples

theorem brzo_exact (hash : MatchRelD2Steps.MemoKey → UInt64) (start : Reg)
    (input : String) (cfg : Config) (samples : Samples)
    (width : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run brzozowski (limits cfg.cap cfg.deadline samples) start (sourceWord input)
    brzoRaw hash start input cfg samples =
      .ok (MatchOrient.residualRaw input (clock samples (residualPolls report)) report) :=
  brzozowski_with_two_maps_exact reg.operations reg.laws #[] reg.empty
    edge.operations edge.laws #[] edge.empty (fun a => [a]) (fun _ => rfl)
    hash start input cfg samples width

def antiRaw (hash : MatchRelD3MemoWalk.TermKey → UInt64) (start : Reg) (normal : start.Normal)
    (input : String) (cfg : Config) (samples : Samples) : Except Fault RawResult :=
  antimirovWithTwoMaps form.operations #[] edge.operations #[] (fun a => [a])
    hash start normal input cfg samples

theorem anti_exact (hash : MatchRelD3MemoWalk.TermKey → UInt64) (start : Reg) (normal : start.Normal)
    (input : String) (cfg : Config) (samples : Samples)
    (width : (sourceWord input).length ≤ cfg.wordMax) :
    let report := run antimirov (limits cfg.cap cfg.deadline samples) (initialForm start normal)
      (sourceWord input)
    antiRaw hash start normal input cfg samples =
      .ok (MatchOrient.residualRaw input (clock samples (residualPolls report)) report) :=
  antimirov_with_two_maps_exact form.operations form.laws #[] form.empty
    edge.operations edge.laws #[] edge.empty (fun a => [a]) (fun _ => rfl)
    hash start normal input cfg samples width

end RegexRel.SourceMatch.Residual
