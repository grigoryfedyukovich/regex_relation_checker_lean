module

public import RegexRel.SourceMatch.Simulation

/-!
# The pinned CharSet::contains primitive

The translated result starts with the two textual MIR bodies. The source
result additionally checks the Rust method and executes its read-only word
semantics, for every compliant partition-point implementation. Source
interpretation trusts the named frontend, target and library contracts in
the lookup review. The theorem covers one method and its predicate.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open RustAstAdapter RustIntervals MatchRelA1MirCaptured MatchRelA1MirDecode
open Execution (runTrace runBody)
open Storage (Represents Vec)

/-- The decoded MIR has its own acceptance and its own fault channel. -/
def bodyCall (mir : ByteArray) (xs : List Interval) (ch : Scalar) :
    Option MatchRelA1Execute.Outcome :=
  ((Artifact.selectBytes mir).bind Renderer.decode).map fun p => runBody p xs ch

def Member (xs : CheckedSet) (ch : Scalar) : Prop :=
  ∃ i ∈ xs.val, i.lo ≤ ch.val ∧ ch.val ≤ i.hi

variable {src mir : ByteArray} {p : Lookup} {f : Service} {v : Vec} {xs : CheckedSet}

theorem contains_body_iff (selected : Artifact.selectBytes mir = some (Renderer.render captured))
    (xs : CheckedSet) (ch : Scalar) :
    bodyCall mir xs.val ch = some (.ok (test xs.val ch)) ∧
    (bodyCall mir xs.val ch = some (.ok true) ↔ Member xs ch) := by
  have decoded := (Renderer.decode_iff (Renderer.render captured) captured).mpr ⟨rfl, rfl⟩
  have agrees := (MatchRelA1MirRefine.translated_lookup_refines xs ch).1
  have eq : bodyCall mir xs.val ch = some (.ok (test xs.val ch)) := by
    rw [bodyCall, selected, Option.bind_some, decoded, Option.map_some, Execution.simulation, agrees]
  refine ⟨eq, ?_⟩
  rw [eq, Option.some.injEq, Except.ok.injEq]
  exact containsRaw_iff xs.val ch.val xs.property.1 xs.property.2

/-- Both accepted paths terminate without trap. The machine, independent
lowering and source expression return the same bit. Failure of source or
artifact admission is a separate rejection, never a negative match. -/
theorem contains_source_iff (bound : Binding.load src mir = some p)
    (mem : Represents v xs) (valid : Service.Valid f) (ch : Scalar) :
    sourceCall f v ch = some (test xs.val ch) ∧
    wordTrace f v ch = some (runTrace p xs.val ch, test xs.val ch) ∧
    bodyCall mir xs.val ch = some (.ok (test xs.val ch)) ∧
    MatchRelA1Execute.run 7 p.lower xs.val ch = .ok (test xs.val ch) ∧
    (sourceCall f v ch = some true ↔ Member xs ch) ∧
    (sourceCall f v ch = some false ↔ ¬ Member xs ch) := by
  obtain ⟨_, selected, rfl⟩ := Binding.load_iff.mp bound
  obtain ⟨_, b, trace, result, body⟩ := lookup_steps_preserve_state bound mem valid ch
  have translated := (contains_body_iff selected xs ch).1
  have lower := (decoded_body_refines_lowering bound xs.val ch 0).2.2
  have bit : b = test xs.val ch := Except.ok.inj (body.symm.trans
    (lower.trans (MatchRelA1MirRefine.translated_lookup_refines xs ch).1))
  subst b
  refine ⟨result, trace, translated, lower.symm.trans body, ?_, ?_⟩
  · rw [result, Option.some.injEq]
    exact containsRaw_iff xs.val ch.val xs.property.1 xs.property.2
  · have eq : test xs.val ch = true ↔ Member xs ch :=
      containsRaw_iff xs.val ch.val xs.property.1 xs.property.2
    rw [result, Option.some.injEq, ← eq]
    cases test xs.val ch <;> decide

/-- A constructive instance for either physical field layout and any
addressable interval payload. No service result is supplied as a premise. -/
theorem contains_binary_witness (bound : Binding.load src mir = some p)
    (xs : CheckedSet) (size : 8 * xs.val.length < 2^63)
    (width : ∀ e ∈ xs.val, e.hi < 2^32) (swapped : Bool) (ch : Scalar) :
    ∃ store : Vec, store.swapped = swapped ∧ Represents store xs ∧
      (sourceCall binary store ch = some true ↔ Member xs ch) ∧
      (sourceCall binary store ch = some false ↔ ¬ Member xs ch) ∧
      ∃ r, Partition.machine (closure store ch) store.len = some r ∧
        r.slot.toNat = captured.cut xs.val ch ∧ r.reads.length ≤ 61 := by
  obtain ⟨store, layout, h⟩ := (Storage.representable_iff xs swapped).mpr ⟨size, width⟩
  obtain ⟨_, _, _, _, yes, no⟩ := contains_source_iff bound h binary_valid ch
  obtain ⟨r, got, index, _⟩ := binary_reads h ch
  refine ⟨store, layout, h, yes, no, r, got, index, ?_⟩
  have reads : Partition.ReadsCut (closure store ch) xs.val.length (captured.cut xs.val ch) :=
    Storage.probe_nat h ch
  have len : xs.val.length.toUInt64 = store.len := by
    rw [← h.length]
    exact UInt64.ofNat_toNat
  exact Partition.interval_budget reads size (Partition.cut_spec xs ch).bound (by rw [len]; exact got)

end RegexRel.SourceMatch
