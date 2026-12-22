module
public import RegexRel.SourceMatch.Trust.LiteralCosts

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CostProjection
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter Pending indexBytes)
open MatchRelG3RawNfa (NativeConfig)
open RecursiveFrames (Lower)
open VectorFrames (suffix)
open LiteralCosts (finish cuts pushes)

def retained (n : Nat) := (finish Pending.empty n).retained

def trail (text : String) (n : Nat) (bad : Bool) :=
  let c := indexBytes text
  let r := retained n
  ParserLimits.peak text ::
    ((cuts Pending.empty n bad).map (fun x => c + (48 + x)) ++
      if bad then [] else [c + (48 + r),c + (48 + r),c + r,c + r])

open RustParserRecursive (Parsed Sequence nextChar altNode)
open VectorFrames (pieces seqAnswer head_drop)
open LiteralCosts (summary)

private theorem noAnchorParts (text : String) (cs : List Char) (size i start : Nat) :
    ((pieces text i cs).zipIdx start).findSome? (RustParserAnchors.checkPart size) = none := by
  induction cs generalizing i start with
  | nil => rfl
  | cons c cs ih =>
    rw [pieces, List.zipIdx_cons, List.findSome?_cons]
    have clear : RustParserAnchors.checkPart size ((RepeatFrames.literal text i c).expr,start) = none := by
      simp [RepeatFrames.literal, AtomFrames.literal, RustParserAnchors.checkPart,
        RustParserAnchors.nested, RustSourceCandidates.subexprs, RustParserAnchors.isAnchor]
    rw [clear]
    exact ih (i + 1) (start + 1)

private theorem noAnchors (text : String) (cs : List Char) :
    ParserSites.anchor (RecursiveFrames.tree text cs) = .ok (RecursiveFrames.tree text cs) := by
  unfold ParserSites.anchor
  suffices clear : RustParserAnchors.validateAnchors (RecursiveFrames.tree text cs).expr = none by
    rw [clear]
  cases cs with
  | nil => simp [RecursiveFrames.tree, RustParserRecursive.concatNode, pieces,
      RustParserAnchors.validateAnchors, RustParserAnchors.nested,
      RustSourceCandidates.subexprs, RustParserAnchors.isAnchor]
  | cons c rest =>
    cases rest with
    | nil => simp [RecursiveFrames.tree, RustParserRecursive.concatNode, pieces,
        RepeatFrames.literal, AtomFrames.literal, RustParserAnchors.validateAnchors,
        RustParserAnchors.nested, RustSourceCandidates.subexprs, RustParserAnchors.isAnchor]
    | cons d ds =>
      exact noAnchorParts text (c :: d :: ds) (pieces text 0 (c :: d :: ds)).length 0 0

private theorem measured_aux {files : PublicPin.Files} (c : NestedParserStorage.Certificate files)
    (cfg : NativeConfig) (text : String) (w : text.utf8ByteSize < 2^64)
    (cs : List Char) (bad : Bool) (eq : text.toList = cs ++ suffix bad)
    (n : Nat) (fuelEq : 6 * (text.toList.length + 1) = n + 1 + 1)
    (cat : (NestedParserStorage.layer (ParserClassAllocation.classImage c.base) cfg.policy text
      (ClassRoute.boot (ParserClassAllocation.classImage c.base).base.base.norm.classes.sh.esc.cls text w)
      (n + 1)).concat Pending.empty 0 = summary text Pending.empty 0 cs bad) :
    let m := NestedParserStorage.measure c cfg text w
    m.cuts = trail text (pushes cs bad) bad ∧
    m.retained = if bad then 0 else retained (pushes cs bad) := by
  let im := ParserClassAllocation.classImage c.base
  let ready := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text w
  let g := NestedParserStorage.layer im cfg.policy text ready (n + 1)
  change g.concat Pending.empty 0 = _ at cat
  dsimp only
  rw [NestedParserStorage.measure, fuelEq]
  let final (m : Meter Parsed) : Meter Parsed := ((m.after fun t bytes =>
    Meter.charge (ParserSites.complete text t >>= ParserSites.anchor) bytes).hold (indexBytes text)).observe
      (2 * indexBytes text)
  let raw := SourceMatch.Resource.FrontendLifetime.Grammar.alt text g 0
  change (final raw).cuts = trail text (pushes cs bad) bad ∧
    (final raw).retained = if bad then 0 else retained (pushes cs bad)
  dsimp only [final, raw]
  rw [SourceMatch.Resource.FrontendLifetime.Grammar.alt, cat]
  cases bad with
  | true =>
    simp only [summary, seqAnswer, ite_true, Except.map, Meter.after, Meter.hold, Meter.observe,
      Meter.retained, trail, ParserLimits.peak, List.map_map, Function.comp_def,
      List.append_nil, Bind.bind, Except.bind]
    exact ⟨rfl, trivial⟩
  | false =>
    have eof : nextChar text cs.length = none := by
      rw [head_drop, eq]
      simp [suffix]
    let r := retained cs.length
    have branch : g.branches (Pending.first r) cs.length =
        ⟨.ok ((⟨[],cs.length⟩ : Sequence),r),[48+r]⟩ := by
      change SourceMatch.Resource.FrontendLifetime.Grammar.branches text
        (NestedParserStorage.layer im cfg.policy text ready n) (Pending.first r) cs.length = _
      rw [SourceMatch.Resource.FrontendLifetime.Grammar.branches, ite_eq_right (by simp [eof])]
      change (Meter.done (⟨[],cs.length⟩ : Sequence) r).hold ((48+r) - r) = _
      rw [Nat.add_sub_cancel]
      rfl
    have eofTree : nextChar text (RecursiveFrames.tree text cs).next = none := eof
    have complete : ParserSites.complete text (RecursiveFrames.tree text cs) =
        .ok (RecursiveFrames.tree text cs) := by
      rw [ParserSites.complete, eofTree]
    have treeEq : (⟨altNode text 0 cs.length
        (RustParserRecursive.concatNode text 0 cs.length (pieces text 0 cs)) [], cs.length⟩ : Parsed) =
        RecursiveFrames.tree text cs := rfl
    simp only [summary, seqAnswer, Bool.false_eq_true, ite_false, Except.map, Meter.after,
      Meter.hold, Meter.observe, Nat.zero_add, Bind.bind, Except.bind, pushes]
    rw [show (finish Pending.empty cs.length).retained = r from rfl, branch]
    simp only [Meter.retained, Meter.done, Meter.charge, Except.map, trail,
      ParserLimits.peak, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
      Bool.false_eq_true, ite_false, treeEq, complete, noAnchors]
    constructor
    · simp only [List.append_assoc]
      rfl
    · rfl

theorem measured {files : PublicPin.Files} (c : NestedParserStorage.Certificate files)
    (cfg : NativeConfig) (text : String) (w : text.utf8ByteSize < 2^64)
    (cs : List Char) (bad : Bool) (eq : text.toList = cs ++ suffix bad)
    (live : cs ≠ []) (low : Lower cs) :
    let m := NestedParserStorage.measure c cfg text w
    m.cuts = trail text (pushes cs bad) bad ∧
    m.retained = if bad then 0 else retained (pushes cs bad) := by
  let n := 6 * (text.toList.length + 1) - 2
  have fuelEq : 6 * (text.toList.length + 1) = n + 1 + 1 := by
    unfold n
    omega
  have room : cs.length + 2 ≤ n + 1 := by
    have len := congrArg List.length eq
    rw [List.length_append] at len
    unfold n
    omega
  let im := ParserClassAllocation.classImage c.base
  let ready := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text w
  have cat := LiteralCosts.concat_cost im cfg.policy text ready (n + 1) 0 Pending.empty cs bad
    (by simpa using eq) (fun _ => live) (RecursiveFrames.lower_admitted cfg.policy low)
    (RecursiveFrames.fits cfg) room
  exact measured_aux c cfg text w cs bad eq n fuelEq cat

end RegexRel.SourceMatch.Trust.CostProjection
