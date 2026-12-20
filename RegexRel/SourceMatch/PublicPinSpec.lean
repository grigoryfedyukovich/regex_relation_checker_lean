module

public import RegexRel.SourceMatch.PublicPinDigest
public import RegexRel.SourceMatch.NfaBinding

/-!
# Pinned public Match artifacts

Line numbers are one-based and inclusive. Rust headers use the same exact
span checker as the NFA gate. Each MIR certificate reconstructs the basic
blocks in order, including statement operands, the final terminator of
each block, all successor labels and the function close. This is a check
of the selected printed MIR. The compiler and the interpretation of its
output remain frontend assumptions.
-/

@[expose] public section
namespace RegexRel.SourceMatch.PublicPin

structure Files where
  nfa : NfaPin.Files
  parser : ByteArray
  ast : ByteArray
  main : ByteArray
  cli : ByteArray
  abstraction : ByteArray
  lib : ByteArray

structure File where
  name : String
  read : Files → ByteArray
  size : Nat
  digest : Digest.Value
  spans : List NfaPin.Span

def File.identical (a : File) (f : Files) : Bool :=
  let bs := a.read f
  bs.size == a.size && Digest.sha256 bs == a.digest

theorem File.identical_iff {a : File} {f : Files} :
    a.identical f = true ↔
    (a.read f).size = a.size ∧ Digest.sha256 (a.read f) = a.digest := by
  simp [identical]

structure Block where
  statements : List String
  terminator : String

def Block.render (b : Block) (label : Nat) : String :=
  let ops := b.statements ++ [b.terminator]
  "    bb" ++ toString label ++ ": {\n" ++
    Artifact.join (ops.map ("        " ++ ·)) ++ "\n    }\n"

structure Body where
  first : Nat
  entry : Nat
  last : Nat
  signature : String
  occurrences : Nat
  blocks : List Block

def Body.program (b : Body) : String :=
  Artifact.join (b.blocks.zipIdx.map fun (op, label) => op.render label) ++ "}\n"

def Body.codeAt (b : Body) (ls : List String) : String :=
  Artifact.join ((ls.drop (b.entry - 1)).take (b.last + 1 - b.entry)) ++ "\n"

def preamble (line : String) : Bool :=
  Artifact.indented line && !(line.startsWith "    bb")

def Body.localDecls (b : Body) (ls : List String) : List String :=
  (ls.drop b.first).take (b.entry - (b.first + 1))

/-- The two constructor bodies that rustc emits twice (ordinary and
compile-time variants) are each pinned at their own position. -/
def Body.check (b : Body) (ls : List String) : Bool :=
  0 < b.first && b.first < b.entry && b.entry ≤ b.last && b.last < ls.length &&
  ls[b.first - 1]? == some b.signature && ls.count b.signature == b.occurrences &&
  (b.localDecls ls).all preamble && b.codeAt ls == b.program

def Bound (b : Body) (ls : List String) : Prop :=
  0 < b.first ∧ b.first < b.entry ∧ b.entry ≤ b.last ∧ b.last < ls.length ∧
  ls[b.first - 1]? = some b.signature ∧ ls.count b.signature = b.occurrences ∧
  (∀ l ∈ b.localDecls ls, preamble l = true) ∧ b.codeAt ls = b.program

theorem Body.check_iff {b : Body} {ls} : b.check ls = true ↔ Bound b ls := by
  simp only [check, Bound, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, and_assoc]

theorem Bound.header {b : Body} {ls} (h : Bound b ls) :
    ls[b.first - 1]? = some b.signature := h.2.2.2.2.1

theorem Bound.frequency {b : Body} {ls} (h : Bound b ls) :
    ls.count b.signature = b.occurrences := h.2.2.2.2.2.1

theorem Bound.code {b : Body} {ls} (h : Bound b ls) :
    b.codeAt ls = b.program := h.2.2.2.2.2.2.2

theorem Bound.no_hidden_block {b : Body} {ls} (h : Bound b ls)
    {l} (mem : l ∈ b.localDecls ls) : l.startsWith "    bb" = false := by
  have t := h.2.2.2.2.2.2.1 l mem
  simp only [preamble, Bool.and_eq_true, Bool.not_eq_true'] at t
  exact t.2

def checkImage (bs : ByteArray) (bodies : List Body) : Bool :=
  NfaPin.checkText bs fun ls => bodies.all (·.check ls)

def Image (bs : ByteArray) (bodies : List Body) : Prop :=
  ∃ text : String, bs = text.toUTF8 ∧ ∀ b ∈ bodies, Bound b (Artifact.rows text)

theorem image_iff {bs bodies} :
    checkImage bs bodies = true ↔ Image bs bodies := by
  simp only [checkImage, Image, NfaPin.text_checked, List.all_eq_true, Body.check_iff]

theorem Image.read {s : String} {bodies : List Body} (h : Image s.toUTF8 bodies)
    {b : Body} (mem : b ∈ bodies) : Bound b (Artifact.rows s) := by
  obtain ⟨u, hu, all⟩ := h
  have eq : s = u := by
    cases s
    cases u
    congr
  exact eq.symm ▸ all b mem

theorem reject_program {s : String} {bodies : List Body} {b : Body}
    (mem : b ∈ bodies) (diff : b.codeAt (Artifact.rows s) ≠ b.program) :
    checkImage s.toUTF8 bodies = false :=
  Bool.eq_false_iff.mpr fun ok => diff ((image_iff.mp ok).read mem).code

end RegexRel.SourceMatch.PublicPin
