module

public import RegexRel.MatchRelC2TreePatternSlots

@[expose] public section

namespace RegexRel.MatchRelC2TreePatternControls

open RustAstAdapter (Expr zeroSpan)
open RustNfaCompile (SourceAdmissible stateCost edgeCost)
open MatchRelC2TreePatternSlots (treeSize forestSize stateBound room_of_tree)

def nested : Expr :=
  let branch := Expr.alt [RustNfaCompile.Controls.literalA, .empty zeroSpan] zeroSpan
  .repeat (.repeat branch 1 (some 2) zeroSpan) 2 none zeroSpan

theorem nested_counts :
    (treeSize nested).nodes = 5 ∧ (treeSize nested).repeatDepth = 2 ∧
      stateCost 60 nested = 33 ∧ edgeCost 60 nested = 39 := by
  simp [nested, treeSize, forestSize, RustNfaCompile.Controls.literalA,
    stateCost, edgeCost, RustNfaCompile.plan, RustNfaCompile.plans]

theorem nested_room : MatchArena.Room ⟨60, 120, 60⟩ nested := by
  apply room_of_tree (cap := 2) (nodes := 5) (depth := 2)
  · simp [SourceAdmissible, nested, RustNfaCompile.Controls.literalA,
      RustNfaCompile.plan, RustNfaCompile.plans]
  · exact nested_counts.1.le
  · exact nested_counts.2.1.le
  · decide
  · decide
  · decide

def zeroCapStar : Expr := .repeat (.empty zeroSpan) 0 none zeroSpan

theorem zero_cap_room :
    SourceAdmissible 0 zeroCapStar ∧
      stateCost 6 zeroCapStar = 5 ∧ edgeCost 6 zeroCapStar = 6 ∧
      MatchArena.Room ⟨6, 12, 6⟩ zeroCapStar := by
  have accepted : SourceAdmissible 0 zeroCapStar := by
    simp [SourceAdmissible, zeroCapStar, RustNfaCompile.plan]
  have room : MatchArena.Room ⟨6, 12, 6⟩ zeroCapStar := by
    apply room_of_tree (nodes := 2) (depth := 1) accepted
    · simp [zeroCapStar, treeSize]
    · simp [zeroCapStar, treeSize]
    · decide
    · decide
    · decide
  exact ⟨accepted, by simp [stateCost, zeroCapStar, RustNfaCompile.plan],
    by simp [edgeCost, zeroCapStar, RustNfaCompile.plan], room⟩

theorem descending_repeat_rejected :
    ¬ SourceAdmissible 3 (.repeat (.empty zeroSpan) 2 (some 1) zeroSpan) := by
  simp [SourceAdmissible, RustNfaCompile.plan]

end RegexRel.MatchRelC2TreePatternControls
