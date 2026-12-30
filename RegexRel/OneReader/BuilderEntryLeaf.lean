import RegexRel.OneReader.BuilderEntry
import RegexRel.OneReader.BuilderBuildCharsetFacts

namespace RegexRel.OneReader.BuilderEntry
open RustNfaArena
open BuilderLeaves
open Decimal (bound)

/-- The outer wrapper actually invokes the interpreted Builder::build leaf
body, which in turn invokes the interpreted state and epsilon functions. -/
def leafCall (img : Array String) : BuildCall :=
  fun e b => BuilderBuildLeaf.runLeaf img b e

def encodeNfa (n : Nfa) : Val :=
  nfa (n.states.map stateVal) n.start n.accept

def epsilonTree (kind : String) (sp : Val) : Val :=
  BuilderBuildLeaf.expr (.node kind []) sp

theorem fromExprEpsilon_exact {img : Array String}
    (entry : check img = true) (leaf : BuilderBuildLeaf.gate img = true)
    (sp : Val) (kind : String)
    (tag : kind = "Empty" ∨ kind = "AnchorStart" ∨ kind = "AnchorEnd") :
    ∃ fuel, ∀ k, runEntry img (fuel+k) (leafCall img) (epsilonTree kind sp) =
      some (encodeNfa ⟨[⟨[1],[]⟩,RustNfaBuilderPrimitives.blank],0,1⟩) := by
  apply entry_exact entry
  exact BuilderBuildLeaf.epsilonBranch_exact leaf [] sp kind tag (by decide)

theorem fromExprEpsilon_model {img : Array String}
    (entry : check img = true) (leaf : BuilderBuildLeaf.gate img = true)
    (r : Resources) (slots : 2 ≤ r.stateSlots) (word : 2 ≤ r.wordMax)
    (edges : 0 < r.edgeSlots) (sp : Val) (kind : String)
    (tag : kind = "Empty" ∨ kind = "AnchorStart" ∨ kind = "AnchorEnd") :
    ∃ fuel, ∀ k, runEntry img (fuel+k) (leafCall img) (epsilonTree kind sp) =
      (RustNfaBuilderAtoms.build r [] .epsilon).map encodeNfa := by
  have wf : ArenaWF r [] := by
    constructor <;> simp [edgeCount]
  have m := (RustNfaBuilderAtoms.build_contract r [] .epsilon wf slots word
    (fun _ => by simpa [edgeCount] using edges) rfl).1
  rw [m]
  exact fromExprEpsilon_exact entry leaf sp kind tag

theorem fromExprLiteral_exact {img : Array String}
    (entry : check img = true) (leaf : BuilderBuildLeaf.gate img = true)
    (sp : Val) (ch : Char) :
    ∃ fuel, ∀ k, runEntry img (fuel+k) (leafCall img)
      (BuilderBuildLeaf.expr (BuilderBuildLeaf.literalKind ch) sp) =
      some (encodeNfa ⟨[RustNfaBuilderAtoms.entryState
        (.label (RustNfaBuilderAtoms.literalLabel (RustDebugChar.ofChar ch))) 1,
          RustNfaBuilderPrimitives.blank],0,1⟩) := by
  apply entry_exact entry
  exact BuilderBuildLeaf.literalBranch_exact leaf [] sp ch (by decide)

theorem fromExprCharset_exact {img : Array String}
    (entry : check img = true) (leaf : BuilderBuildLeaf.gate img = true)
    (sp : Val) (label : RustAstAdapter.CheckedSet) :
    ∃ fuel, ∀ k, runEntry img (fuel+k) (leafCall img)
      (BuilderBuildLeaf.expr (BuilderBuildLeaf.charsetKind label) sp) =
      some (encodeNfa ⟨[RustNfaBuilderAtoms.entryState (.label label) 1,
          RustNfaBuilderPrimitives.blank],0,1⟩) := by
  apply entry_exact entry
  exact BuilderBuildLeaf.charsetBranch_exact leaf [] sp label (by decide)

theorem fromExprCharset_model {img : Array String}
    (entry : check img = true) (leaf : BuilderBuildLeaf.gate img = true)
    (r : Resources) (slots : 2 ≤ r.stateSlots) (word : 2 ≤ r.wordMax)
    (sp : Val) (label : RustAstAdapter.CheckedSet)
    (edges : RustNfaBuilderAtoms.needsEdge (.label label) = true → 0 < r.edgeSlots)
    (admitted : labelAdmitted label = true) :
    ∃ fuel, ∀ k, runEntry img (fuel+k) (leafCall img)
      (BuilderBuildLeaf.expr (BuilderBuildLeaf.charsetKind label) sp) =
      (RustNfaBuilderAtoms.build r [] (.label label)).map encodeNfa := by
  have wf : ArenaWF r [] := by
    constructor <;> simp [edgeCount]
  have m := (RustNfaBuilderAtoms.build_contract r [] (.label label) wf slots word
    (fun h => by simpa [edgeCount] using edges h) admitted).1
  rw [m]
  exact fromExprCharset_exact entry leaf sp label

theorem fromExprLiteral_model {img : Array String}
    (entry : check img = true) (leaf : BuilderBuildLeaf.gate img = true)
    (r : Resources) (slots : 2 ≤ r.stateSlots) (word : 2 ≤ r.wordMax)
    (sp : Val) (ch : Char) (edges : 0 < r.edgeSlots)
    (admitted : labelAdmitted (RustNfaBuilderAtoms.literalLabel (RustDebugChar.ofChar ch)) = true) :
    ∃ fuel, ∀ k, runEntry img (fuel+k) (leafCall img)
      (BuilderBuildLeaf.expr (BuilderBuildLeaf.literalKind ch) sp) =
      (RustNfaBuilderAtoms.build r [] (.label (RustNfaBuilderAtoms.literalLabel
        (RustDebugChar.ofChar ch)))).map encodeNfa := by
  have wf : ArenaWF r [] := by
    constructor <;> simp [edgeCount]
  have m := (RustNfaBuilderAtoms.build_contract r [] (.label (RustNfaBuilderAtoms.literalLabel
    (RustDebugChar.ofChar ch))) wf slots word (fun _ => by simpa [edgeCount] using edges) admitted).1
  rw [m]
  exact fromExprLiteral_exact entry leaf sp ch

end RegexRel.OneReader.BuilderEntry
