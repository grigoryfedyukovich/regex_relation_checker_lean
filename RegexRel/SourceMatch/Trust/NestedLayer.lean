module

public import RegexRel.SourceMatch.Trust.NestedAtom
public import RegexRel.SourceMatch.Trust.NestedAlt
public import RegexRel.SourceMatch.Trust.QuantFrames

/-! Operational layer and callback interfaces reconstructed from the
strict loop and the surviving handler projection. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedFrames

open RustParserRecursive (Parsed)
open RecursiveCleanup (Run)
open ParserFrames (Image raw)
open ParserReleases (Program)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open LeafFrames (cursor)
variable {mir : String}

structure Layer where
  leaf : Nat → Attempt
  cat : Cat
  branches : Branches
  alt : Nat → Attempt

abbrev Prior := (Nat → Run Parsed) → Nat → Run Parsed

def HandlerProjects (atom : Handler) (old : Prior) : Prop :=
  ∀ alt prior, (∀ j, erase (alt j) = some (project (prior j))) →
    ∀ i, erase (atom alt i) = some (project (old prior i))

def initial (s : ClassRoute.Ready) : Layer :=
  let fault := fun i => raw (.error (ParserSites.abortAt s.state.input i))
  let fail := fun i => some (fault i, (⟨[],[]⟩ : Trace))
  ⟨fail,fun _ i _ => fail i,fun _ i _ _ => fail i,fail⟩

def layer (program : Program) (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (atom : Handler) : Nat → Layer
  | 0 => initial s
  | n+1 =>
    let prev := layer program im p s atom n
    let cur := cursor im
    ⟨atom prev.alt,
      cat program cur s (fun i => QuantFrames.lift program im p s i (prev.leaf i)) prev.cat,
      branches program cur s prev.cat prev.branches,
      alternate program cur s prev.cat prev.branches⟩

def Projects (text : String) (actual : Layer) (prior : RecursiveCleanup.Layer) : Prop :=
  (∀ i, erase (actual.leaf i) = some (project (prior.leaf i))) ∧
  CatProjects text actual.cat prior.cat ∧ MoreProjects text actual.branches prior.branches ∧
  (∀ i, erase (actual.alt i) = some (project (prior.alt i)))

theorem quantifier_agreement (im : Image mir) :
    im.base.number.grammar = (cursor im).lexical.parser.base.quant :=
  Option.some.inj (im.base.number.grammarChecked.symm.trans
    (cursor im).lexical.parser.base.repeated)

theorem layer_exact {program : Program} (checked : ParserReleases.decode mir = some program)
    (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (atom : Handler) (old : Prior) (atoms : HandlerProjects atom old) (n : Nat) :
    Projects s.state.input (layer program im p s atom n)
      (RecursiveCleanup.layerWith RecursiveCleanup.canonical (cursor im) p s.state
        (CharsetMatch.layer im.base.charset a p s 0) old n) := by
  have canonical := (ParserReleases.decode_exact checked).1
  subst program
  induction n with
  | zero => exact ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    rcases ih with ⟨leaf,seq,more,alt⟩
    rw [layer,RecursiveCleanup.layerWith]
    refine ⟨atoms _ _ alt,cat_exact (cursor im) p s _ _ ?_ _ _ seq,
      branches_exact (cursor im) s _ _ seq _ _ more,
      alternate_exact (cursor im) s _ _ seq _ _ more⟩
    intro i
    rw [← quantifier_agreement im]
    exact QuantFrames.lift_exact checked im p s i _ _ (leaf i)

end RegexRel.SourceMatch.Trust.NestedFrames
