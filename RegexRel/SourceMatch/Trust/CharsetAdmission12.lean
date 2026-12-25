module

public import RegexRel.SourceMatch.Trust.CharsetSubtract12
public import RegexRel.SourceMatch.Trust.CharsetUnion12
public import RegexRel.SourceMatch.Trust.CharsetIntersect12

/-! Semantic admission uses the supplied bodies, both for the release
artifact and regenerated compiler-mutant artifacts. The caller separately
checks that these bodies occur in its actual printed MIR image. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CharsetAdmission12

open PublicPin (Body pin30035 pin30293 pin30460 pin30736)

def templates : List Body := [pin30035, pin30293, pin30460, pin30736]

/-- Check the same selector that feeds the decoders against the captured
rows. This ties the semantic graph to the chosen body independently of
the body's offset in the table. -/
def checkImageBodies (rows : List String) (bodies : List Body) : Bool :=
  templates.all fun template =>
    (CharsetGraph12.bodyFor template bodies).any (·.check rows)

theorem checked_body {rows : List String} {bodies : List Body} {template body : Body}
    (checked : checkImageBodies rows bodies = true) (mem : template ∈ templates)
    (selected : CharsetGraph12.bodyFor template bodies = some body) :
    PublicPin.Bound body rows := by
  have bound := List.all_eq_true.mp checked template mem
  change (CharsetGraph12.bodyFor template bodies).any (·.check rows) = true at bound
  rw [selected] at bound
  exact Body.check_iff.mp bound

structure Program where
  subtract : {p : CharsetSubtract12.Graph // p = CharsetSubtract12.canonical}
  union : {p : CharsetUnion12.Graph // p = CharsetUnion12.canonical}
  intersect : {p : CharsetIntersect12.Graph // p = CharsetIntersect12.canonical}

def decodeBodies (bodies : List Body) : Option Program := do
  return ⟨← CharsetSubtract12.decodeBodies bodies,
    ← CharsetUnion12.decodeBodies bodies, ← CharsetIntersect12.decodeBodies bodies⟩

def admit (bodies : List Body) : Bool := (decodeBodies bodies).isSome

theorem admit_iff (bodies : List Body) :
    admit bodies = true ↔ ∃ program, decodeBodies bodies = some program := by
  simp [admit, Option.isSome_iff_exists]

theorem decoded_components {bodies : List Body} {p : Program}
    (accepted : decodeBodies bodies = some p) :
    CharsetSubtract12.decodeBodies bodies = some p.subtract ∧
      CharsetUnion12.decodeBodies bodies = some p.union ∧
      CharsetIntersect12.decodeBodies bodies = some p.intersect := by
  simp only [decodeBodies, Bind.bind, Pure.pure, Option.bind_eq_some_iff,
    Option.some.injEq] at accepted
  obtain ⟨subtract, hs, union, hu, intersect, hi, rfl⟩ := accepted
  exact ⟨hs, hu, hi⟩

theorem Program.subtract_exact (p : Program) (left right : List Interval) :
    p.subtract.val.run left right = MatchRelA3Charset.pinnedSubtract.execute left right := by
  rw [p.subtract.property, CharsetSubtract12.run_exact]

theorem Program.union_exact (p : Program) (left right : List Interval) :
    p.union.val.run left right = some (MatchRelA3Charset.pinnedUnion.run left right) := by
  rw [p.union.property, CharsetUnion12.run_exact]

theorem Program.intersect_exact (p : Program) (left right : List Interval) :
    p.intersect.val.run left right = some (MatchRelA3Charset.pinnedIntersect.execute left right) := by
  rw [p.intersect.property, CharsetIntersect12.run_exact]

/-- The class complement path passes the alphabet universe as the source
and the accumulated intervals as the removal vector. -/
theorem Program.complement_exact (p : Program) (mode : Alphabet) (ranges : List Interval) :
    p.subtract.val.run (RustCharsetPrimitives.alphabetIntervals mode) ranges =
      .ok (RustCharsetAlphabet.complement mode ranges) := by
  rw [p.subtract_exact, MatchRelA3Charset.pinned_subtract_exact]
  rfl

/-- The clipping call keeps the accumulator as the left operand. Its right
operand is the alphabet universe materialized by the constructor. -/
theorem Program.clipped_exact (p : Program) (mode : Alphabet) (ranges : List Interval)
    (fits : ranges.length < 2^64) :
    p.intersect.val.run ranges (RustCharsetPrimitives.alphabetIntervals mode) =
      some (.ok (RustCharsetAlphabet.clipped mode ranges)) := by
  rw [p.intersect_exact]
  have domainFits : (RustCharsetPrimitives.alphabetIntervals mode).length < 2^64 := by
    cases mode <;> decide
  rw [MatchRelA3Charset.pinned_intersect_exact _ _ fits domainFits]
  rfl

end RegexRel.SourceMatch.Trust.CharsetAdmission12
