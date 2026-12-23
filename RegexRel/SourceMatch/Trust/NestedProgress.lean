module

public import RegexRel.SourceMatch.Trust.NestedLayer
public import RegexRel.SourceMatch.Trust.NativeVectorFrames
public import RegexRel.SourceMatch.Trust.NestedRoot

/-! Reconstructed predicate used in the surviving step proofs. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedProgress

open ParserFrames (Image raw)
open MatchRelB2MirEndpoint (Address)
open LeafFrames (cursor)
open RustParserRecursive (Parsed Sequence concatNode)
open RegexSourceLanguage (Policy)
open ParserReleases (Program)
open NestedFrames (Attempt Handler)
variable {mir : String}

def Moves (text : String) (inc : Nat) (go : Nat → Attempt) : Prop :=
  ∀ i r log, i ≤ text.toList.length → go i = some (.ok r,log) →
    i + inc ≤ r.next ∧ r.next ≤ text.toList.length

theorem repeat_le (p : Policy) (text : String) (child tree : Parsed)
    (inside : child.next ≤ text.toList.length)
    (ran : MatchRelB2MirCountRefine.repeatWith MatchRelB2MirCountCaptured.captured
      MatchRelB2MirGrammarCaptured.captured p text child = .ok tree) :
    child.next ≤ tree.next ∧ tree.next ≤ text.toList.length := by
  rw [MatchRelB2MirCountRefine.repeat_exact, MatchRelB2MirGrammarCaptured.captured_grammar,
    MatchRelB2MirGrammarRefine.repeat_exact] at ran
  generalize e : ParserSites.repeatAt p text child.expr child.next = result at ran
  rcases result with _|⟨body,j⟩
  · contradiction
  cases ran
  have ok := (ParserSites.repeat_eq p text child.expr child.next).symm.trans
    (congrArg ParserSites.forget e)
  rcases RustParserRepeat.parse_repeat_contract p text child.expr child.next body j ok with
    ⟨_,_,rfl⟩ | ⟨bounds,quant,_,_,rfl,_,_,_⟩
  · exact ⟨le_rfl,inside⟩
  · obtain ⟨ahead,within⟩ := RustParserRepeat.quantifier_progress p text child.next bounds quant
    exact ⟨ahead.le,within⟩

theorem lift_progress (im : Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (n i : Nat) (tree : Parsed)
    (ok : raw (Repetition.afterAtom im.base.number.grammar p s.state.input i
        ((RepeatParser.layer im.base a p s n).leaf i)) = .ok tree) :
    i + 1 ≤ tree.next ∧ tree.next ≤ s.state.input.toList.length := by
  rw [Repetition.after_atom_exact im.base.number.grammarChecked,ChildExtents.layer_to_sites] at ok
  generalize read : (ParserSites.layer p s.state.input n).leaf i = result at ok
  cases result with
  | error e => contradiction
  | ok child =>
    have atom := (ParserSites.layer_eq p s.state.input n).1 i
    rw [read] at atom
    obtain ⟨advance,inside⟩ :=
      (RustParserRecursive.phases_progress p s.state.input n).1 i child atom.symm
    simp only [Bind.bind,Except.bind] at ok
    have re : ∀ v : ParserSites.Result Parsed, raw v = .ok tree → v = .ok tree := by
      intro v h
      cases v with
      | error f => contradiction
      | ok y => exact congrArg Except.ok (Except.ok.inj h)
    obtain ⟨after,within⟩ := repeat_le p s.state.input child tree inside (re _ ok)
    exact ⟨Nat.le_trans advance after,within⟩

theorem moved {program : Program} (decoded : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (a : Address) (p : Policy) (s : ClassRoute.Ready) (atom : Handler)
    (atoms : NestedFrames.HandlerProjects atom (ClassCleanup.atom RecursiveCleanup.canonical cl a p s))
    (n : Nat) :
    let g := NativeVectorFrames.layer program im p s atom n
    Moves s.state.input 1 (fun i => QuantFrames.lift program im p s i (g.leaf i)) ∧
      Moves s.state.input 0 (fun i => g.cat i i []) := by
  let g := NativeVectorFrames.layer program im p s atom n
  let old := NestedFrames.layer program im p s atom n
  let model := RecursiveCleanup.layerWith RecursiveCleanup.canonical (cursor im) p s.state
    (CharsetMatch.layer im.base.charset a p s 0) (ClassCleanup.atom RecursiveCleanup.canonical cl a p s) n
  have sameLayer : NativeVectorFrames.LayersAgree s.state.input g old :=
    NativeVectorFrames.layer_agrees decoded im cl same a p s atom atoms n
  have proj : NestedFrames.Projects s.state.input old model :=
    NestedFrames.layer_exact decoded im a p s atom _ atoms n
  have plain : RecursiveCleanup.Projects model (RepeatParser.layer im.base a p s n) :=
    NativeVectorFrames.cleanup_layer_output im cl same a p s n
  constructor
  · intro i tree trace _ ran
    change QuantFrames.lift program im p s i (g.leaf i) = _ at ran
    rw [sameLayer.1] at ran
    have eq := QuantFrames.lift_exact decoded im p s i _ _ (proj.1 i)
    rw [ran] at eq
    change some (.ok tree,trace.events) = some (NestedFrames.project _) at eq
    have answer := (Prod.mk.inj (Option.some.inj eq)).1.symm
    change raw (RecursiveCleanup.repeatValue RecursiveCleanup.canonical im.base.number.grammar p
      s.state.input i (model.leaf i)).output = .ok tree at answer
    rw [RecursiveCleanup.repeat_output,plain.1 i] at answer
    exact lift_progress im a p s n i tree answer
  · intro i tree trace inside ran
    change g.cat i i [] = _ at ran
    rw [sameLayer.2.1 i i [] (ChildExtents.last_ends_empty _ i)] at ran
    have eq := proj.2.1 i i []
    rw [ran] at eq
    change some (.ok tree,trace.events) = some (NestedFrames.catView _ _ _ _) at eq
    have answer := (Prod.mk.inj (Option.some.inj eq)).1.symm
    change raw ((model.cat i 0).output.map fun tail =>
      ⟨concatNode s.state.input i tail.next ([] ++ tail.expressions),tail.next⟩) = .ok tree at answer
    rw [plain.2.1 i 0,ChildExtents.layer_to_sites] at answer
    cases read : (ParserSites.layer p s.state.input n).cat i with
    | error e => rw [read] at answer; contradiction
    | ok seq =>
      rw [read] at answer
      have eq := Except.ok.inj answer
      rw [← eq]
      have source := ((ParserSites.layer_eq p s.state.input n).2.1 i).symm.trans
        (congrArg ParserSites.forget read)
      obtain ⟨forward,within,_⟩ :=
        (RustParserRecursive.phases_progress p s.state.input n).2.1 i seq inside source
      exact ⟨forward,within⟩

end RegexRel.SourceMatch.Trust.NestedProgress
