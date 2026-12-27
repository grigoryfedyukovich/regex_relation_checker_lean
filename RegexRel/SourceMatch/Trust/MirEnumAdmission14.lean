module

public import RegexRel.SourceMatch.Trust.MirEnum14
public import RegexRel.SourceMatch.Trust.MirLookupAdmission14
public import RegexRel.SourceMatch.Trust.EnumBridge12

/-! Bind the typed enum call frames to the actual four Eq bodies, the
four promoted constants, each selected caller projection/call/branch,
and the independently recovered Debug tag tables. Scope ends at the
selected continuation; effects in that continuation remain separate. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirEnumAdmission14

open MirCursorAdmission14 (Template BoundTemplate check)
open MirIntervalAdmission14 (select blockShape)
open MirEnum14
open MirBorrow14 (Cell Ref)
open MatchRelA4Unsupported (FrontendError ErrorKind)
open MatchReportValidation (Verdict)

def eqShape : List (List String × String) :=
  [(["_3 = discriminant((*_1));","_4 = discriminant((*_2));","_0 = Eq(move _3, move _4);"],"return;")]

def orientationEq : Template := ⟨PublicPin.pin5613,eqShape⟩
def alphabetEq : Template := ⟨PublicPin.pin33053,eqShape⟩
def errorEq : Template := ⟨PublicPin.pin52975,eqShape⟩
def verdictEq : Template := ⟨PublicPin.pin64098,eqShape⟩

def promotedShape (constant : String) : List (List String × String) :=
  [(["_1 = " ++ constant ++ ";","_0 = &_1;"],"return;")]

def orientationConstant : Template := ⟨PublicPin.pin9137,promotedShape "Orientation::Auto"⟩
def errorConstant : Template := ⟨PublicPin.pin15145,promotedShape "FrontendErrorKind::Unsupported"⟩
def verdictConstant : Template := ⟨PublicPin.pin15354,promotedShape "Verdict::No"⟩
def alphabetConstant : Template := ⟨PublicPin.pin57271,promotedShape "Alphabet::Ascii"⟩

def witnessConstant : Template := ⟨PublicPin.pin14879,promotedShape "Verdict::Yes"⟩

def leaves : List Template := [orientationEq,alphabetEq,errorEq,verdictEq,
  orientationConstant,errorConstant,verdictConstant,alphabetConstant,witnessConstant]

structure Site where
  body : PublicPin.Body
  blocks : List (Nat × (List String × String))

def orientationSite : Site := ⟨PublicPin.pin9032,[
  (0,(["_7 = &((*_1).1: analysis::Orientation);",
    "_8 = const <analysis::OrientedBackend<'_> as analysis::RelationBackend>::match_input::promoted[0];"],
    "_6 = <Orientation as PartialEq>::eq(move _7, move _8) -> [return: bb1, unwind unreachable];")),
  (1,([],"switchInt(move _6) -> [0: bb3, otherwise: bb2];")),
  (3,(["_10 = discriminant(((*_1).1: analysis::Orientation));"],
    "switchInt(move _10) -> [0: bb5, 1: bb6, 2: bb5, otherwise: bb4];"))]⟩

def errorSite : Site := ⟨PublicPin.pin14920,[
  (2,(["_8 = discriminant(_7);"],"switchInt(move _8) -> [0: bb5, 1: bb4, otherwise: bb3];")),
  (4,(["_11 = &((_7 as Err).0: parser::FrontendError);",
    "_13 = &((*_11).0: parser::FrontendErrorKind);",
    "_14 = const analysis::analyze_match_with_backend::promoted[0];"],
    "_12 = <FrontendErrorKind as PartialEq>::eq(move _13, move _14) -> [return: bb6, unwind unreachable];")),
  (6,([],"switchInt(move _12) -> [0: bb8, otherwise: bb7];"))]⟩

def verdictSite : Site := ⟨PublicPin.pin15156,[
  (10,(["_30 = std::option::Option::<usize>::None;"],
    "_26 = base_report(move _27, copy _8, copy _9, copy _10, copy _11, move _28, move _30, copy _3, copy _4, copy _5, copy _6, copy _7) -> [return: bb11, unwind unreachable];")),
  (11,(["_32 = &(_26.4: report::Verdict);","_33 = const analysis::report_from_match_outcome::promoted[0];"],
    "_31 = <Verdict as PartialEq>::eq(move _32, move _33) -> [return: bb12, unwind unreachable];")),
  (12,([],"switchInt(move _31) -> [0: bb16, otherwise: bb13];"))]⟩

def alphabetSite : Site := ⟨PublicPin.pin57159,[
  (0,(["_22 = no_retag copy ((*_1).3: &config::Config);","_5 = &((*_22).0: config::Alphabet);",
    "_6 = const parser::Parser::<'_>::literal_expr::promoted[0];"],
    "_4 = <Alphabet as PartialEq>::eq(move _5, move _6) -> [return: bb1, unwind unreachable];")),
  (1,([],"switchInt(move _4) -> [0: bb10, otherwise: bb2];"))]⟩

def witnessSite : Site := ⟨PublicPin.pin14671,[
  (0,(["_5 = discriminant(((*_1).4: report::Verdict));"],"switchInt(move _5) -> [0: bb2, 1: bb2, otherwise: bb1];")),
  (1,(["_4 = const false;"],"goto -> bb3;")),
  (2,(["_4 = const true;"],"goto -> bb3;")),
  (3,([],"switchInt(move _4) -> [0: bb4, otherwise: bb5];")),
  (4,(["_0 = Result::<(), AnalyzeError>::Ok(const ());"],"goto -> bb25;")),
  (6,([],"_7 = Nfa::matches(copy _2, copy _3) -> [return: bb7, unwind unreachable];")),
  (7,(["_9 = &((*_1).4: report::Verdict);","_10 = const analysis::validate_match_witness::promoted[0];"],
    "_8 = <Verdict as PartialEq>::eq(move _9, move _10) -> [return: bb8, unwind unreachable];")),
  (8,(["_11 = Ne(copy _7, copy _8);"],"switchInt(move _11) -> [0: bb16, otherwise: bb9];"))]⟩

def sites : List Site := [orientationSite,errorSite,verdictSite,alphabetSite,witnessSite]

def Site.check (rows : List String) (s : Site) : Bool :=
  (select s.body Fix04.PublicPin.pinBodies).any fun b =>
    b.check rows && s.blocks.all (fun (i,shape) => b.blocks[i]?.map blockShape == some shape)

def Site.Bound (rows : List String) (s : Site) : Prop :=
  ∃ b, select s.body Fix04.PublicPin.pinBodies = some b ∧ PublicPin.Bound b rows ∧
    ∀ p ∈ s.blocks, b.blocks[p.1]?.map blockShape = some p.2

structure Image (rows : List String) where
  parser : ParserBranch12.Image rows
  enums : EnumBridge12.Image parser
  leavesBound : leaves.all (check rows) = true
  sitesBound : sites.all (Site.check rows) = true

def load (rows : List String) : Option (Image rows) := do
  let parser ← ParserBranch12.load rows
  let enums ← EnumBridge12.load parser
  if hl : leaves.all (check rows) = true then
    if hs : sites.all (Site.check rows) = true then some ⟨parser,enums,hl,hs⟩ else none
  else none

theorem Image.leaf (im : Image rows) (t : Template) (member : t ∈ leaves) :
    BoundTemplate rows t := by
  have h := List.all_eq_true.mp im.leavesBound t member
  unfold check at h
  cases got : select t.body Fix04.PublicPin.pinBodies with
  | none => simp [got] at h
  | some b =>
    simp only [got,Option.any_some,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨b,got,PublicPin.Body.check_iff.mp h.1,h.2⟩

theorem Image.site (im : Image rows) (s : Site) (member : s ∈ sites) : Site.Bound rows s := by
  have h := List.all_eq_true.mp im.sitesBound s member
  unfold Site.check at h
  cases got : select s.body Fix04.PublicPin.pinBodies with
  | none => simp [got] at h
  | some b =>
    simp only [got,Option.any_some,Bool.and_eq_true] at h
    exact ⟨b,got,PublicPin.Body.check_iff.mp h.1,fun p mem => beq_iff_eq.mp (List.all_eq_true.mp h.2 p mem)⟩

theorem Image.orientation_tag (im : Image rows) (o : RegexConfig.Orientation) :
    im.enums.orientation.tags.lookup (EnumBridge12.orientationName o) = some (orientationTag o) := by
  rw [im.enums.orientation.canonical]
  cases o <;> rfl

theorem Image.error_tag (im : Image rows) (e : ErrorKind) :
    im.enums.errorKind.tags.lookup (EnumBridge12.errorName e) = some (errorTag e) := by
  rw [im.enums.errorKind.canonical]
  cases e <;> rfl

theorem Image.verdict_tag (im : Image rows) (v : Verdict) :
    im.enums.verdict.tags.lookup (EnumBridge12.verdictName v) = some (verdictTag v) := by
  rw [im.enums.verdict.canonical]
  cases v <;> rfl

theorem Image.alphabet_tag (im : Image rows) (a : Alphabet) :
    im.enums.alphabet.tags.lookup (EnumBridge12.alphabetName a) = some (alphabetTag a) := by
  rw [im.enums.alphabet.canonical]
  cases a <;> rfl

theorem Image.orientation_execution (im : Image rows) (root : Cell Oriented) (r : Ref) (a : Oriented)
    (live : MirBorrow14.read root r = some a) :
    Site.Bound rows orientationSite ∧ BoundTemplate rows orientationEq ∧
      BoundTemplate rows orientationConstant ∧
      orient root r = some (decide (a.orientation = .auto),if a.orientation = .reversed then 6 else 5) :=
  ⟨im.site orientationSite (by simp [sites]),im.leaf orientationEq (by simp [leaves]),
    im.leaf orientationConstant (by simp [leaves]),orient_exact root r a live⟩

theorem Image.error_execution (im : Image rows) (root : Cell FrontendError) (r : Ref) (a : FrontendError)
    (live : MirBorrow14.read root r = some a) :
    Site.Bound rows errorSite ∧ BoundTemplate rows errorEq ∧ BoundTemplate rows errorConstant ∧
      error root r = some (if a.kind = .unsupported then 7 else 8) :=
  ⟨im.site errorSite (by simp [sites]),im.leaf errorEq (by simp [leaves]),
    im.leaf errorConstant (by simp [leaves]),error_exact root r a live⟩

theorem Image.report_execution (im : Image rows) (root : Cell MatchReportValidation.Fields) (r : Ref)
    (a : MatchReportValidation.Fields) (live : MirBorrow14.read root r = some a) :
    Site.Bound rows verdictSite ∧ BoundTemplate rows verdictEq ∧ BoundTemplate rows verdictConstant ∧
      report root r = some (if a.verdict = .no then 13 else 16) :=
  ⟨im.site verdictSite (by simp [sites]),im.leaf verdictEq (by simp [leaves]),
    im.leaf verdictConstant (by simp [leaves]),report_exact root r a live⟩

theorem Image.alphabet_execution (im : Image rows) (root : Cell RegexConfig.Config) (r : Ref)
    (a : RegexConfig.Config) (live : MirBorrow14.read root r = some a) :
    Site.Bound rows alphabetSite ∧ BoundTemplate rows alphabetEq ∧ BoundTemplate rows alphabetConstant ∧
      alphabet root r = some (if a.alphabet = .ascii then 2 else 10) :=
  ⟨im.site alphabetSite (by simp [sites]),im.leaf alphabetEq (by simp [leaves]),
    im.leaf alphabetConstant (by simp [leaves]),alphabet_exact root r a live⟩

theorem Image.witness_execution (im : Image rows) (root : Cell MatchReportValidation.Fields) (r : Ref)
    (a : MatchReportValidation.Fields) (replay : Option Bool) (live : MirBorrow14.read root r = some a) :
    Site.Bound rows witnessSite ∧ BoundTemplate rows verdictEq ∧ BoundTemplate rows witnessConstant ∧
      (witness root r replay).map Prod.fst =
        (match MatchReportValidation.claim a.verdict with | none => some true | some v => replay.map (· == v)) :=
  ⟨im.site witnessSite (by simp [sites]),im.leaf verdictEq (by simp [leaves]),
    im.leaf witnessConstant (by simp [leaves]),witness_exact root r a replay live⟩

end RegexRel.SourceMatch.Trust.MirEnumAdmission14
