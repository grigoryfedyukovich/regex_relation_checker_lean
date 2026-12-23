module
public import RegexRel.SourceMatch.Relocate
public import RegexRel.SourceMatch.PublicPinDigest

/-! The pinned SHA-256 values identify the two original rustc byte streams.
The successful decoder returns the relocation witness as well as the image.
The identity of the Rust build remains the external compiler assumption E1. -/
@[expose] public section
namespace RegexRel.SourceMatch.Fix04.Emission

open Relocate
open PublicPin.Digest (Value sha256)

inductive UnitKind where
  | library
  | command

def identity : UnitKind → Nat × Value
  | .library => (2402322, #[0xf75285d6, 0xc465bafa, 0xfc4ff85f, 0x8b11cad0, 0x281aa904, 0x7e784e2f, 0xcbf12ec0, 0xc969c0e1])
  | .command => (738727, #[0x8a85de5f, 0x1a508189, 0x27863e10, 0x98497b78, 0xe9067d26, 0x44860c99, 0x1b73f6d7, 0x41165e30])

structure Certificate (unit : UnitKind) (bytes : ByteArray) (manifest : String) where
  raw : String
  image : String
  slots : List Slot
  text : List TextSlot
  spans : SpanTable
  size : bytes.size = (identity unit).1
  digest : sha256 bytes = (identity unit).2
  utf8 : String.fromUTF8? bytes = some raw
  parsed : readLayout manifest raw = some (slots, text, spans)
  placed : relocateWith slots text spans raw = some image

def load (unit : UnitKind) (bytes : ByteArray) (manifest : String) :
    Option (Certificate unit bytes manifest) := do
  if n : bytes.size = (identity unit).1 then
    if h : sha256 bytes = (identity unit).2 then
      match utf : String.fromUTF8? bytes with
      | none => none
      | some raw =>
        match p : readLayout manifest raw with
        | none => none
        | some (slots, text, spans) =>
          match ok : relocateWith slots text spans raw with
          | none => none
          | some image => some ⟨raw, image, slots, text, spans, n, h, utf, p, ok⟩
    else none
  else none

theorem reject_changed {bytes : ByteArray} (mismatch : bytes.size ≠ (identity unit).1 ∨
    sha256 bytes ≠ (identity unit).2) : load unit bytes manifest = none := by
  cases load unit bytes manifest with
  | none => rfl
  | some c => exact False.elim (mismatch.elim (· c.size) (· c.digest))

theorem Certificate.bound (c : Certificate unit bytes manifest) :
    Function.Injective c.spans.lookup ∧
    (∀ s ∈ c.slots, ∃! i, headerAt c.raw i = some s.signature ∧
      bodyAt c.image s.first s.height = c.spans.rename (bodyAt c.raw i s.height)) ∧
    (∀ s ∈ c.text, bodyAt c.image s.first s.height =
      c.spans.rename (bodyAt c.raw s.source s.height)) :=
  ⟨spansWith_injective c.placed, fun _ mem => relocateWith_sound c.placed mem,
   fun _ mem => text_sound c.placed mem⟩

end RegexRel.SourceMatch.Fix04.Emission
