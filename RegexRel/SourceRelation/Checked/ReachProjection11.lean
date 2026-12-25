module

public import RegexRel.SourceRelation.Checked.ReachCatalog11

/-! Bind the forward relation call projection to both compiler images. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Reach11

open SourceMatch
open SourceMatch.Trust
open Reach (Target)

def libraryBodies : List Body :=
  Reach.image ++ supplements

def cliBodies : List Body :=
  Fix04.PublicPin.cliBodies.filter fun body => cliAddresses.contains body.first

def fromCli (viaCLI : Bool) (first : Nat) : Bool :=
  viaCLI && cliAddresses.contains first

def bodyAt (viaCLI : Bool) (first : Nat) : Option Body :=
  Reach.bodyAt (if fromCli viaCLI first then cliBodies else libraryBodies) first

def reference (name : String) : List Target :=
  match relationAliases.lookup name with
  | some first => [.body first]
  | none => Reach.reference name

def direct (viaCLI : Bool) (caller : Nat) (name : String) : List Target :=
  let oriented := if viaCLI && wrappedCallers.contains caller then cliAliases.lookup name else none
  let base := match oriented <|> relationAliases.lookup name with
    | some first => [.body first]
    | none => Reach.direct name
  base ++ (relationHooks.lookup name).getD []

def blocks (viaCLI : Bool) (body : Body) : List PublicPin.Block :=
  let forward := if viaCLI then forwardBlocks.lookup body.first else none
  match forward with
  | none => body.blocks
  | some indices => (body.blocks.zipIdx.filter (fun p => indices.contains p.2)).map Prod.fst

def bodyTargets (viaCLI : Bool) (body : Body) : List Target :=
  (blocks viaCLI body).flatMap (blockTargets (direct viaCLI body.first) reference)

def validRow (viaCLI : Bool) : Row → Bool :=
  checkRow (bodyAt viaCLI) (bodyTargets viaCLI)

/-- Calls from shared worker bodies use the same receiver and the same
complete blocks in both projections. The tree predecessor is independent
of the edge extraction. -/
theorem validRow_reuse (row : Row) (parent : Option Nat)
    (localBody : cliAddresses.contains row.first = false)
    (directReceiver : wrappedCallers.contains row.first = false)
    (fullBody : forwardBlocks.lookup row.first = none) :
    validRow true { row with parent := parent } = validRow false row := by
  have sameImage : bodyAt true row.first = bodyAt false row.first := by
    simp only [bodyAt, fromCli, Bool.true_and, Bool.false_and, localBody, Bool.false_eq_true,
      ite_false]
  simp only [validRow, checkRow, sameImage]
  split
  · rename_i body lookup
    have id : body.first = row.first := by
      unfold bodyAt Reach.bodyAt at lookup
      exact beq_iff_eq.mp (List.find?_some (p := fun b : Body => b.first == row.first) lookup)
    have sameCalls : direct true body.first = direct false body.first := by
      funext name
      simp only [direct, id, Bool.true_and, Bool.false_and, directReceiver, Bool.false_eq_true,
        ite_false]
    have sameBlocks : blocks true body = blocks false body := by
      simp [blocks, id, fullBody]
    simp only [bodyTargets, sameCalls, sameBlocks]
  · rfl

/-- Active discriminants in the canonical CLI adapter. At the command
switch, the four values are Empty, Overlap, Includes and Equivalent.
The first switch in the unary Forward expression adapter tests equality
with Auto. Its false branch precedes the Forward orientation switch. -/
def switchTags : List (Nat × List (Nat × List Nat)) := [
  (26049, [(49, [0]), (67, [0, 2, 3, 4])]),
  (7230, [(0, [0])]),
  (8629, [(0, [0])]),
  (8703, [(0, [0])]),
  (8897, [(0, [0])]),
  (73643, [(1, [0]), (3, [0])])]

def readLabel (text : List Char) : Option Nat :=
  let digits := text.takeWhile Char.isDigit
  if digits.isEmpty then none
  else some (digits.foldl (fun n digit => 10 * n + (digit.toNat - '0'.toNat)) 0)

def switchDestinations (tags : List Nat) (terminator : String) : Option (List Nat) := do
  let chars := terminator.toList
  guard ("switchInt(".toList.isPrefixOf chars && [';', ']'].isPrefixOf chars.reverse)
  let [_, arms] := Reach.splitChars " -> [".toList chars | none
  let entries := Reach.splitChars ", ".toList arms
  tags.mapM fun tag => do
    let entry ← entries.find? (fun text => readLabel text == some tag)
    let [_, label] := Reach.splitChars ": bb".toList entry | none
    readLabel label

def projectedSuccessors (body : Body) (index : Nat) : Option (List Nat) := do
  let block ← body.blocks[index]?
  match (switchTags.lookup body.first).getD [] |>.lookup index with
  | some tags => switchDestinations tags block.terminator
  | none => ((Reach.splitChars "bb".toList block.terminator.toList).drop 1).mapM readLabel

def adapterEntry (first : Nat) : Nat :=
  if first == 26049 then 49 else 0

def adapterReturn (first : Nat) : Option Nat :=
  if first == 26049 then some 83 else none

def visitBlocks (body : Body) (stop : Option Nat) :
    Nat → List Nat → List Nat → List Nat
  | 0, _, visited | _, [], visited => visited
  | fuel + 1, block :: rest, visited =>
    if stop == some block || visited.contains block then visitBlocks body stop fuel rest visited
    else
      let next := (projectedSuccessors body block).getD []
      visitBlocks body stop fuel (next ++ rest) (block :: visited)

/-- No projected successor is discarded except at a selected switch or at
the explicit continuation. Every listed block is reachable in the projection. -/
def checkForward (body : Body) (indices : List Nat) : Bool :=
  let stop := adapterReturn body.first
  let closed := indices.all fun index =>
    (projectedSuccessors body index).any fun next =>
      next.all fun pc => indices.contains pc || stop == some pc
  let visited := visitBlocks body stop (indices.length * indices.length + 1)
    [adapterEntry body.first] []
  closed && indices.all visited.contains && visited.all indices.contains

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem forward_successors_checked :
    forwardBlocks.all (fun (first, indices) =>
      (bodyAt true first).any (checkForward · indices)) = true := by decide +kernel

theorem successor_covered {body : Body} {indices : List Nat}
    (lookup : bodyAt true body.first = some body) (chosen : (body.first, indices) ∈ forwardBlocks)
    {index next : Nat} {continuations : List Nat}
    (active : index ∈ indices) (targets : projectedSuccessors body index = some continuations)
    (edge : next ∈ continuations) :
    next ∈ indices ∨ adapterReturn body.first = some next := by
  have checked := List.all_eq_true.mp forward_successors_checked _ chosen
  simp only [lookup, Option.any_some] at checked
  simp only [checkForward, Bool.and_eq_true] at checked
  have covered := List.all_eq_true.mp checked.1.1 _ active
  simp only [targets, Option.any_some] at covered
  simpa only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] using
    (List.all_eq_true.mp covered next edge)

/-- The live compiler artifacts supply every selected body and its complete
MIR block sequence. The CLI adapter uses a subset of those checked blocks. -/
structure Image (mir cli : String) : Type where
  libraryBound : PublicPin.Image mir.toUTF8 libraryBodies
  cliBound : PublicPin.Image cli.toUTF8 cliBodies

def decode (mir cli : String) : Option (Image mir cli) :=
  if libraryOk : PublicPin.checkImage mir.toUTF8 libraryBodies = true then
    if cliOk : PublicPin.checkImage cli.toUTF8 cliBodies = true then
      some ⟨PublicPin.image_iff.mp libraryOk, PublicPin.image_iff.mp cliOk⟩
    else none
  else none

def capture (viaCLI : Bool) (first : Nat) (mir cli : String) : String :=
  if fromCli viaCLI first then cli else mir

theorem Image.body_bound {mir cli : String} (image : Image mir cli)
    {viaCLI : Bool} {first : Nat} {body : Body}
    (lookup : bodyAt viaCLI first = some body) :
    PublicPin.Bound body (Artifact.rows (capture viaCLI first mir cli)) := by
  unfold bodyAt capture at *
  split at lookup
  · rename_i cliSource
    rw [ite_eq_left cliSource]
    exact image.cliBound.read (List.mem_of_find?_eq_some lookup)
  · rename_i notCli
    rw [ite_eq_right notCli]
    exact image.libraryBound.read (List.mem_of_find?_eq_some lookup)

end RegexRel.SourceRelation.Checked.Reach11
