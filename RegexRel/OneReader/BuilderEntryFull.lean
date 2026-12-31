import RegexRel.OneReader.BuilderEntryLeaf
import RegexRel.OneReader.BuilderRecRepeatRow
namespace RegexRel.OneReader.BuilderEntry
open RustNfaArena RustNfaCompile
open RustAstAdapter (Expr)
open BuilderLeaves BuilderRec BuilderRecRepeat
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def fullCall (img : Array String) (B R depth : Nat) : BuildCall :=
  fun expr owner => runFullTree img B R depth owner expr

/-- Actual checked from_expr wrapper, with the proved complete recursive
builder as its direct callee. This closes the prior leaf-only/model gap. -/
theorem fromExprFull_model {img : Array String} {r : Resources} {B R : Nat} {e : Expr}
    (entry : check img = true) (gate : repeatGate img = true) (fit : WordFit r)
    (eligible : FullTree B R e) (admitted : SourceAdmissible r.wordMax e)
    (envelope : BuildEnvelope r [] e) :
    ∃ fuel, ∀ extra,
      runEntry img (fuel+extra) (fullCall img B R (plan r.wordMax e).depth) (encodeFull e) =
        (fromExpr r e).map encodeNfa := by
  have wf : ArenaWF r [] := by constructor <;> simp [edgeCount]
  obtain ⟨g,ran,_,_,_⟩ := build_exact (plan r.wordMax e).depth r [] e admitted (by omega) wf envelope
  have actual := runFullTree_model gate fit eligible ran
  have called : fullCall img B R (plan r.wordMax e).depth (encodeFull e) (builder []) =
      some (fragment g.start g.accept,builder (g.states.map stateVal)) := by
    simpa [fullCall,builder,vec,builderVal,arenaVal,BuilderLeaves.vec,nfaVal,fragVal,fragment] using actual
  obtain ⟨fuel,run⟩ := entry_exact entry (fullCall img B R (plan r.wordMax e).depth) (encodeFull e)
    (g.states.map stateVal) g.start g.accept called
  exact ⟨fuel,fun extra => by rw [run extra, fromExpr,buildFrom,ran]; rfl⟩

end RegexRel.OneReader.BuilderEntry
