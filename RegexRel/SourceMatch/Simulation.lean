module

public import RegexRel.SourceMatch.Service
public import RegexRel.SourceMatch.Execution
public import RegexRel.SourceMatch.Binding

@[expose] public section
namespace RegexRel.SourceMatch

open RustAstAdapter MatchRelA1MirCaptured MatchRelA1MirDecode
open Storage (Vec Represents)
open Execution (Event runBody runTrace)

/-!
# Block observations on the represented allocation

A second execution uses the actual word operations, memory and service.
Compare all caller events with the decoded machine, including the value
captured by the callback and the exact indexed word. An invalid access or
failed service is observable as a missing normal trace.
-/

def afterSearch (v : Vec) (x : UInt32) (k : UInt64) : Option (List Event × Bool) :=
  let pre : List Event := [.deref x.toNat, .partitionPoint x.toNat k.toNat]
  if k > 0 then
    let pair := Storage.subOne k
    if pair.2 then none
    else (v.read pair.1 .finish).map fun last =>
      let bit := decide (last ≥ x)
      (pre ++ [.switchInt true true, .assertion pair.1.toNat pair.2,
        .index pair.1.toNat true, .endpoint last.toNat bit, .ret bit], bit)
  else some (pre ++ [.switchInt false false, .constant false, .ret false], false)

def wordTrace (f : Service) (v : Vec) (ch : Scalar) : Option (List Event × Bool) :=
  (f v.deref.len (closure v ch)).bind (afterSearch v ch.val.toUInt32)

theorem afterSearch_value (v : Vec) (x : UInt32) (k : UInt64) :
    (afterSearch v x k).map Prod.snd = Storage.finish v k x := by
  unfold afterSearch Storage.finish
  dsimp only
  split
  · split
    · rfl
    · cases v.read (Storage.subOne k).1 .finish <;> rfl
  · rfl

theorem wordTrace_value (f : Service) (v : Vec) (ch : Scalar) :
    (wordTrace f v ch).map Prod.snd = sourceCall f v ch := by
  unfold wordTrace sourceCall
  cases f v.deref.len (closure v ch) with
  | none => rfl
  | some k => exact afterSearch_value v ch.val.toUInt32 k

variable {v : Vec} {xs : CheckedSet} {f : Service} {src mir : ByteArray} {p : Lookup}

/-- At a valid physical index, invoking the decoded predicate and loading
the corresponding field through the slice yield the same bit. -/
theorem closure_simulation (mem : Represents v xs) (ch : Scalar) (i : UInt64)
    (hi : i.toNat < xs.val.length) :
    closure v ch i = some (Execution.invoke captured
      ⟨Execution.bindPredicate ch.val.toUInt32.toNat⟩ ⟨xs.val[i.toNat]⟩) := by
  have h := Execution.partition_precondition xs ch i.toNat hi
  rw [MatchRelA2Lookup.scalar_cast_exact] at h
  rw [MatchRelA2Lookup.scalar_cast_exact, h]
  exact Storage.probe_nat mem ch i hi

theorem wordTrace_zero (mem : Represents v xs) (valid : Service.Valid f)
    (ch : Scalar) (zero : captured.cut xs.val ch = 0) :
    wordTrace f v ch = some (runTrace captured xs.val ch, false) ∧
    runBody captured xs.val ch = .ok false := by
  obtain ⟨answer, trace⟩ := Execution.captured_zero xs.val ch zero
  refine ⟨?_, answer⟩
  rw [wordTrace, Service.returns valid (callback_partitioned mem ch), zero, trace]
  change some ([Event.deref ch.val.toUInt32.toNat,
    .partitionPoint ch.val.toUInt32.toNat 0, .switchInt false false, .constant false,
    .ret false], false) = _
  rw [MatchRelA2Lookup.scalar_cast_exact]

theorem wordTrace_positive (mem : Represents v xs) (valid : Service.Valid f)
    (ch : Scalar) (pos : 0 < captured.cut xs.val ch) :
    ∃ edge, xs.val[captured.cut xs.val ch - 1]? = some edge ∧
      wordTrace f v ch = some (runTrace captured xs.val ch, decide (edge.hi ≥ ch.val)) ∧
      runBody captured xs.val ch = .ok (decide (edge.hi ≥ ch.val)) := by
  obtain ⟨edge, found, body, trace⟩ := Execution.captured_positive xs.val ch pos
  have safe := Storage.lookup_safe mem ch
  let k := (captured.cut xs.val ch).toUInt64
  have hp : k > 0 := UInt64.lt_iff_toNat_lt.mpr (safe.cut.symm ▸ pos)
  have step := Storage.positive_path mem hp safe.bound
  obtain ⟨edge', last, stored, load, value⟩ := step.read
  have hk : k.toNat = captured.cut xs.val ch := safe.cut
  rw [hk, found] at stored
  obtain rfl := Option.some.inj stored
  have bit : decide (last ≥ ch.val.toUInt32) = decide (edge.hi ≥ ch.val) := by
    apply decide_eq_decide.mpr
    rw [ge_iff_le, UInt32.le_iff_toNat_le, safe.cast, value]
  refine ⟨edge, found, ?_, body⟩
  rw [wordTrace, Service.returns valid (callback_partitioned mem ch), trace]
  change afterSearch v ch.val.toUInt32 k = _
  simp only [afterSearch, hp, ↓reduceIte, step.checked, Bool.false_eq_true,
    load, Option.map_some, step.predecessor, hk, value, bit, safe.cast]
  rfl

/-- Agreement includes all caller events, an exact return and no fault.
The arbitrary service can select its own legal schedule of predicate reads. -/
theorem lookup_steps_preserve_state (bound : Binding.load src mir = some p)
    (mem : Represents v xs) (valid : Service.Valid f) (ch : Scalar) :
    Storage.Safe v xs ch ∧
    ∃ b, wordTrace f v ch = some (runTrace p xs.val ch, b) ∧
      sourceCall f v ch = some b ∧ runBody p xs.val ch = .ok b := by
  obtain ⟨_, _, rfl⟩ := Binding.load_iff.mp bound
  refine ⟨Storage.lookup_safe mem ch, ?_⟩
  have wrap (b) (h : wordTrace f v ch = some (runTrace captured xs.val ch, b))
      (hb : runBody captured xs.val ch = .ok b) :
      ∃ a, wordTrace f v ch = some (runTrace captured xs.val ch, a) ∧
        sourceCall f v ch = some a ∧ runBody captured xs.val ch = .ok a :=
    ⟨b, h, by rw [← wordTrace_value, h]; rfl, hb⟩
  rcases Nat.eq_zero_or_pos (captured.cut xs.val ch) with zero | pos
  · obtain ⟨ht, hb⟩ := wordTrace_zero mem valid ch zero
    exact wrap _ ht hb
  · obtain ⟨_, _, ht, hb⟩ := wordTrace_positive mem valid ch pos
    exact wrap _ ht hb

/-- The decoder, block machine and existing lowered interpreter can be
composed without a premise relating their answers. Seven steps suffice. -/
theorem decoded_body_refines_lowering (bound : Binding.load src mir = some p)
    (xs : List Interval) (ch : Scalar) (extra : Nat) :
    MatchRelA1Image.decode p.lower = some p.typed ∧
    Execution.result (extra + 7) p xs ch = Execution.result 7 p xs ch ∧
    runBody p xs ch = MatchRelA1Execute.run 7 captured.lower xs ch := by
  obtain ⟨_, _, rfl⟩ := Binding.load_iff.mp bound
  exact ⟨lower_decodes _, Execution.fuel_stable _ _ _ _, Execution.simulation _ _ _⟩

end RegexRel.SourceMatch
