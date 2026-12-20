module

public import RegexRel.SourceMatch.Trust.Typing

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open MatchRelA4Matches (Block pinnedMatches)

def matchesPreamble : List String := [
  "    debug self => _1;",
  "    debug input => _2;",
  "    let mut _0: bool;",
  "    let mut _3: std::vec::Vec<usize>;",
  "    let mut _4: std::str::Chars<'_>;",
  "    let mut _5: std::str::Chars<'_>;",
  "    let mut _7: std::option::Option<char>;",
  "    let mut _8: &mut std::str::Chars<'_>;",
  "    let mut _9: isize;",
  "    let mut _11: std::vec::Vec<usize>;",
  "    let _12: &[usize];",
  "    let _13: &std::vec::Vec<usize>;",
  "    let mut _14: bool;",
  "    let mut _15: &std::vec::Vec<usize>;",
  "    let _16: &[usize];",
  "    let _17: &std::vec::Vec<usize>;",
  "    scope 1 {",
  "        debug subset => _3;",
  "        let mut _6: std::str::Chars<'_>;",
  "        scope 2 {",
  "            debug iter => _6;",
  "            let _10: char;",
  "            scope 3 {",
  "                debug ch => _10;",
  "            }",
  "        }",
  "    }",
  ""]

def matchesLocals : Locals :=
  [(1, .receiver), (2, .subject), (0, .boolean), (3, .vector), (4, .iterator),
   (5, .iterator), (7, .optionChar), (8, .iteratorMut), (9, .tag), (11, .vector),
   (12, .slice), (13, .vectorRef), (14, .boolean), (15, .vectorRef), (16, .slice),
   (17, .vectorRef), (6, .iterator), (10, .char)]

theorem decode_matches_locals : decodeLocals matchesPreamble = some matchesLocals := by
  decide +kernel

theorem typed_matches : checkProgram matchesLocals matchesContracts pinnedMatches = true := by
  decide +kernel

/-- Opens a checked body where the exact header, local declarations and
printed basic blocks authorize the typed register program. -/
structure MatchesCertificate (rows : List String) where
  program : List Block
  locals : Locals
  body : PublicPin.Bound PublicPin.pin51832 rows
  preamble : PublicPin.pin51832.localDecls rows = matchesPreamble
  decodedLocals : decodeLocals (PublicPin.pin51832.localDecls rows) = some locals
  decodedBlocks : PublicPin.pin51832.blocks.mapM decodeBlock = some program
  typed : checkProgram locals matchesContracts program = true

def certifyMatches (rows : List String) : Option (MatchesCertificate rows) :=
  if full : PublicPin.pin51832.check rows = true then
    if preamble : PublicPin.pin51832.localDecls rows = matchesPreamble then
      some ⟨pinnedMatches, matchesLocals, PublicPin.Body.check_iff.mp full, preamble,
        (by rw [preamble, decode_matches_locals]), decode_matches_program, typed_matches⟩
    else none
  else none

theorem certify_matches_iff {rows : List String} :
    (certifyMatches rows).isSome = true ↔
      PublicPin.Bound PublicPin.pin51832 rows ∧
      PublicPin.pin51832.localDecls rows = matchesPreamble := by
  unfold certifyMatches
  split
  · rename_i full
    have bound := PublicPin.Body.check_iff.mp full
    split
    · rename_i preamble
      exact ⟨fun _ => ⟨bound, preamble⟩, fun _ => rfl⟩
    · rename_i malformed
      simp [malformed]
  · rename_i notFull
    have invalid : ¬ PublicPin.Bound PublicPin.pin51832 rows :=
      fun bound => notFull (PublicPin.Body.check_iff.mpr bound)
    simp [invalid]

theorem certified_program {rows : List String} (cert : MatchesCertificate rows) :
    cert.program = pinnedMatches :=
  Option.some.inj (cert.decodedBlocks.symm.trans decode_matches_program)

theorem certified_locals {rows : List String} (cert : MatchesCertificate rows) :
    cert.locals = matchesLocals := by
  have decoded := cert.decodedLocals
  rw [cert.preamble, decode_matches_locals] at decoded
  exact Option.some.inj decoded.symm

theorem reject_matches_locals {rows : List String}
    (changed : PublicPin.pin51832.localDecls rows ≠ matchesPreamble) :
    certifyMatches rows = none := by
  cases h : certifyMatches rows with
  | none => rfl
  | some cert => exact False.elim (changed cert.preamble)

theorem reject_matches_blocks {rows : List String}
    (changed : PublicPin.pin51832.codeAt rows ≠ PublicPin.pin51832.program) :
    certifyMatches rows = none := by
  cases h : certifyMatches rows with
  | none => rfl
  | some cert => exact False.elim (changed cert.body.code)

theorem reject_matches_signature {rows : List String}
    (changed : rows[PublicPin.pin51832.first - 1]? ≠ some PublicPin.pin51832.signature) :
    certifyMatches rows = none := by
  cases h : certifyMatches rows with
  | none => rfl
  | some cert => exact False.elim (changed cert.body.header)

end RegexRel.SourceMatch.Trust
