import RegexRel.OneReader.EscapeLiteralEscapeWorld
import RegexRel.OneReader.EscapeLiteralFacts

namespace RegexRel.OneReader.EscapeLiteral
open RegexSourceLanguage
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem punctAscii (c : Char) (h : c ∈ escapedPunctuation) : c.toNat ≤ 127 := by
  simp [escapedPunctuation] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem escapedLiteralAscii {inside : Bool} {c v : Char}
    (h : RegexSourceLanguage.escape inside c = .ok (.literal v)) : v.toNat ≤ 127 := by
  by_cases h0 : c = 'd'
  · subst c; simp [RegexSourceLanguage.escape] at h
  by_cases h1 : c = 'D'
  · subst c; simp [RegexSourceLanguage.escape] at h
  by_cases h2 : c = 'w'
  · subst c; simp [RegexSourceLanguage.escape] at h
  by_cases h3 : c = 'W'
  · subst c; simp [RegexSourceLanguage.escape] at h
  by_cases h4 : c = 's'
  · subst c; simp [RegexSourceLanguage.escape] at h
  by_cases h5 : c = 'S'
  · subst c; simp [RegexSourceLanguage.escape] at h
  by_cases h6 : c = 'n'
  · subst c; simp [RegexSourceLanguage.escape] at h; subst v; decide
  by_cases h7 : c = 'r'
  · subst c; simp [RegexSourceLanguage.escape] at h; subst v; decide
  by_cases h8 : c = 't'
  · subst c; simp [RegexSourceLanguage.escape] at h; subst v; decide
  by_cases h9 : c = '0'
  · subst c; simp [RegexSourceLanguage.escape] at h; subst v; decide
  by_cases h10 : c = 'b'
  · subst c; cases inside <;> simp [RegexSourceLanguage.escape] at h
    subst v; decide
  rw [RegexSourceLanguage.escape.eq_12 inside c h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10] at h
  split at h
  next punct =>
    injection h with eq
    injection eq
    subst v
    exact punctAscii c (List.contains_iff_mem.mp punct)
  next notPunct =>
    split at h
    · contradiction
    · split at h <;> contradiction

theorem escapedLiteralAdmitted (p : Policy) {inside : Bool} {c v : Char}
    (h : RegexSourceLanguage.escape inside c = .ok (.literal v)) :
    acceptsChar p v = true := by
  rw [admitted_iff]
  have ok := escapedLiteralAscii h
  simp [show ¬ 127 < v.toNat from Nat.not_lt.mpr ok]

theorem escapedLiteralOutput (mode : Alphabet) {inside : Bool} {c v : Char}
    (h : RegexSourceLanguage.escape inside c = .ok (.literal v)) (lo hi : Nat) :
    escapeOutput mode inside c lo hi = literalValue v lo hi := by
  have ok := escapedLiteralAscii h
  simp [escapeOutput,h,show ¬ 127 < v.toNat from Nat.not_lt.mpr ok]

end RegexRel.OneReader.EscapeLiteral
