module

public import RegexRel.SourceMatch.Trust.ParserReleases

/-! Audit the selected parser bodies from the original MIR. Every captured
residual call receives a Break payload of the same FrontendError type
and returns an Err of that type. The complete check follows the producing
Try call, discriminant, Break target, moved payload and return address. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafResidualCalls

open PublicPin (Body Block)
open ParserReleases (Routine)

structure Site where
  branch : Nat
  switch : Nat
  failure : Nat
  input : Nat
  control : Nat
  discriminant : Nat
  residual : Nat
  continuation : Nat
  success : Nat
  impossible : Nat
  inType : String
  outType : String
  deriving DecidableEq, Repr

def Site.branchTerm (s : Site) : String :=
  s!"_{s.control} = <Result<{s.inType}, FrontendError> as Try>::branch(move _{s.input}) -> [return: bb{s.switch}, unwind unreachable];"

def Site.discriminantStep (s : Site) : String :=
  s!"_{s.discriminant} = discriminant(_{s.control});"

def Site.switchTerm (s : Site) : String :=
  s!"switchInt(move _{s.discriminant}) -> [0: bb{s.success}, 1: bb{s.failure}, otherwise: bb{s.impossible}];"

def Site.payloadStep (s : Site) : String :=
  s!"_{s.residual} = move ((_{s.control} as Break).0: std::result::Result<!, parser::FrontendError>);"

def Site.residualTerm (s : Site) : String :=
  s!"_0 = <Result<{s.outType}, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _{s.residual}) -> [return: bb{s.continuation}, unwind unreachable];"

def Site.check (bs : List Block) (s : Site) : Option Unit := do
  let entered ← bs[s.branch]?
  let choice ← bs[s.switch]?
  let failure ← bs[s.failure]?
  let _ ← bs[s.continuation]?
  guard (entered.terminator == s.branchTerm && choice.statements == [s.discriminantStep])
  guard (choice.terminator == s.switchTerm && failure.statements == [s.payloadStep] &&
    failure.terminator == s.residualTerm)

def containsPhrase (phrase : List Char) : List Char → Bool
  | [] => phrase.isEmpty
  | c :: rest => phrase.isPrefixOf (c :: rest) || containsPhrase phrase rest

def residualPCs (bs : List Block) : List Nat :=
  bs.zipIdx.filterMap fun (b,pc) =>
    if containsPhrase " as FromResidual<".toList b.terminator.toList then some pc else none

/-- The return payload type may vary. Every Try/FromResidual operand here
uses the concrete parser error on both sides of the conversion. -/
def inventory : List (Body × List Site) := [
  (PublicPin.pin53732, [
    ⟨2, 3, 6, 6, 5, 8, 9, 23, 5, 4, "Expr", "Expr"⟩,
    ⟨18, 19, 21, 31, 30, 33, 34, 22, 20, 4, "()", "Expr"⟩]),
  (PublicPin.pin54102, [
    ⟨3, 4, 7, 8, 7, 9, 10, 8, 6, 5, "Expr", "Expr"⟩,
    ⟨18, 19, 21, 20, 19, 21, 22, 22, 20, 5, "Expr", "Expr"⟩]),
  (PublicPin.pin54411, [
    ⟨10, 11, 14, 13, 12, 14, 15, 15, 13, 12, "Expr", "Expr"⟩]),
  (PublicPin.pin54657, [
    ⟨1, 2, 5, 4, 3, 5, 6, 58, 4, 3, "Expr", "Expr"⟩,
    ⟨20, 21, 23, 31, 30, 32, 33, 61, 22, 3, "(usize, std::option::Option<usize>, usize)", "Expr"⟩]),
  (PublicPin.pin55151, [
    ⟨3, 4, 7, 10, 9, 11, 12, 77, 6, 5, "std::option::Option<usize>", "(usize, std::option::Option<usize>, usize)"⟩,
    ⟨8, 9, 11, 8, 7, 17, 18, 77, 10, 5, "usize", "(usize, std::option::Option<usize>, usize)"⟩,
    ⟨19, 20, 22, 26, 25, 27, 28, 77, 21, 5, "std::option::Option<usize>", "(usize, std::option::Option<usize>, usize)"⟩,
    ⟨36, 37, 39, 52, 51, 56, 57, 77, 38, 5, "(usize, char)", "(usize, std::option::Option<usize>, usize)"⟩]),
  (PublicPin.pin55894, [
    ⟨9, 10, 13, 15, 14, 25, 26, 16, 12, 11, "usize", "std::option::Option<usize>"⟩]),
  (PublicPin.pin56131, [
    ⟨2, 3, 6, 5, 4, 8, 9, 71, 5, 4, "(usize, char)", "Expr"⟩,
    ⟨31, 32, 34, 30, 29, 31, 32, 71, 33, 4, "Expr", "Expr"⟩]),
  (PublicPin.pin57282, [
    ⟨28, 29, 32, 36, 35, 38, 39, 75, 31, 30, "ClassAtom", "Expr"⟩,
    ⟨47, 48, 50, 55, 54, 56, 57, 74, 49, 30, "ClassAtom", "Expr"⟩]),
  (PublicPin.pin57855, [
    ⟨2, 3, 6, 7, 6, 11, 12, 32, 5, 4, "(usize, char)", "ClassAtom"⟩,
    ⟨16, 17, 19, 23, 22, 24, 25, 32, 18, 4, "Expr", "ClassAtom"⟩,
    ⟨25, 26, 28, 39, 38, 41, 42, 32, 27, 4, "Expr", "ClassAtom"⟩]),
  (PublicPin.pin58181, [
    ⟨22, 23, 24, 27, 26, 28, 29, 25, 8, 10, "()", "()"⟩]),
  (PublicPin.pin58374, [
    ⟨14, 15, 16, 15, 14, 16, 17, 17, 9, 11, "()", "()"⟩])]

def checkBody (blocks : List Block) (sites : List Site) : Bool :=
  residualPCs blocks == sites.map Site.failure &&
    sites.all (fun site => (site.check blocks).isSome)

def bodyCheck (rows : List String) (body : Body) (sites : List Site) : Bool :=
  body.check rows &&
    ((RecursiveCleanup.readBody rows body).map (fun blocks => checkBody blocks sites)).getD false

def candidate (rows : List String) : Option (List (Nat × List Site)) :=
  if inventory.all fun (body, sites) => bodyCheck rows body sites then
    some (inventory.map fun (body, sites) => (body.first, sites))
  else none

structure Certificate (mir : String) where
  extracted : List (Nat × List Site)
  decoded : candidate (Artifact.rows mir) = some extracted

def certify (mir : String) : Option (Certificate mir) :=
  match h : candidate (Artifact.rows mir) with
  | none => none
  | some found => some ⟨found,h⟩

theorem Certificate.extracted_exact {mir : String} (certificate : Certificate mir) :
    certificate.extracted = inventory.map (fun (body, sites) => (body.first, sites)) := by
  have checked := certificate.decoded
  unfold candidate at checked
  split at checked
  · exact (Option.some.inj checked).symm
  · contradiction

theorem Certificate.body_exact {mir : String} (certificate : Certificate mir)
    (body : Body) (sites : List Site) (listed : (body, sites) ∈ inventory) :
    PublicPin.Bound body (Artifact.rows mir) ∧
      ∃ blocks, RecursiveCleanup.readBody (Artifact.rows mir) body = some blocks ∧
        checkBody blocks sites = true := by
  have checked := certificate.decoded
  unfold candidate at checked
  split at checked
  · rename_i all
    have accepted := List.all_eq_true.mp all (body,sites) listed
    simp only [bodyCheck, Bool.and_eq_true, PublicPin.Body.check_iff] at accepted
    refine ⟨accepted.1, ?_⟩
    cases read : RecursiveCleanup.readBody (Artifact.rows mir) body with
    | none => simp [read] at accepted
    | some blocks => exact ⟨blocks,rfl,by simpa only [read, Option.map_some, Option.getD_some] using accepted.2⟩
  · contradiction

theorem call_count : (inventory.flatMap Prod.snd).length = 21 := by decide

def bodyNumber (r : Routine) := (ParserReleases.source r).first

def releaseSites : List (Nat × Nat × Nat × Nat) :=
  ParserReleases.canonical.flatMap fun (routine, blocks) =>
    blocks.filterMap fun (pc, block) =>
      match block.tail with
      | .residual src next => some (bodyNumber routine, pc, src, next)
      | _ => none

def catalogueFrames : List (Nat × Nat × Nat × Nat) :=
  inventory.flatMap fun (body, sites) =>
    if ParserReleases.routines.any (fun r => bodyNumber r == body.first) then
      sites.map fun s => (body.first, s.failure, s.residual, s.continuation)
    else []

theorem covers_releases : releaseSites = catalogueFrames := by decide

end RegexRel.SourceMatch.Trust.LeafResidualCalls
