module

public import RegexRel.SourceMatch.ParseSafety
public import RegexRel.SourceMatch.PublicPin

/-!
# Parser entry block execution

The parser's outer call and inner return paths can be checked against
the selected program blocks. The arithmetic branch at bb13 runs on a
64-bit sum. No normal execution can visit the unreachable switch arm.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Parse

open MatchRelG3RawNfa (NativeConfig)
open MatchRelB2MirEndpoint (Address fullAlt)
open MatchRelB2MirCaptured (captured)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)
open RustParserStream (Entry peek)
open PublicPin (Body pin53713 pin53732 pinBodies)

def endOffset (entry : Entry) : Option Nat :=
  let width := entry.character.utf8Size
  let stop := BitVec.ofNat 64 entry.offset + BitVec.ofNat 64 width
  if stop.toNat < entry.offset then none else some stop.toNat

theorem end_offset_exact {s : String} {i : Nat} {e : Entry} (h : Ready s)
    (read : peek s i = some e) :
    endOffset e = some (e.offset + e.character.utf8Size) := by
  have fit := (read_cell s i h.index e read).2.2.2
  unfold MatchRelB2MirSafety.wordLimit at fit
  have lt : e.offset + e.character.utf8Size < 2^64 := by omega
  dsimp only [endOffset]
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, ite_eq_right (by omega)]

def validate (tree : Parsed) : Exit :=
  match MatchRelB2MirAnchorWalk.finish captured tree with
  | .error f => .anchor f
  | .ok checked => .accepted checked

/-- The outer option distinguishes an invalid byte traversal or checked
addition failure from the normal Result, including syntax errors. -/
def machine (a : Address) (cfg : NativeConfig) (s : String) : Option Exit := do
  let parser ← new cfg s
  match fullAlt a parser with
  | .error f => return .grammar f
  | .ok tree =>
    match atWord s (.ofNat 64 tree.next) with
    | none => return validate tree
    | some entry =>
      let stop ← endOffset entry
      return .trailing (ParserSites.bad .unmatchedGroup ⟨entry.offset, stop⟩
        ("unexpected character " ++ MatchCLI.showChar entry.character))

theorem machine_exact (a : Address) (cfg : NativeConfig) (s : String) (h : Ready s) :
    machine a cfg s = some (execute a cfg s) := by
  rw [machine, new_exact, execute]
  dsimp only [bind, Option.bind]
  cases grammar : fullAlt a (captured.new s cfg.policy) with
  | error f => rfl
  | ok tree =>
    have pos := (before_checks _ _ _ _ grammar).1
    dsimp only
    rw [lookup s tree.next (position s tree.next h.index pos).1,
      MatchRelB2MirParse.Plan.complete]
    have cursor :
        ({captured.new s cfg.policy with pos := tree.next} : MatchRelB2MirParse.Parser).peek =
        peek s tree.next := rfl
    rw [cursor]
    cases seen : peek s tree.next with
    | none => rfl
    | some entry =>
      dsimp only
      rw [end_offset_exact h seen]
      rfl

def entry (a : Address) (cfg : NativeConfig) (s : String) : Option (Except FrontendError Parsed) :=
  (machine a cfg s).map fun x => x.result.mapError diagnostic

theorem entry_exact (a : Address) (cfg : NativeConfig) (s : String) (h : Ready s) :
    entry a cfg s = some (run cfg s) := by
  rw [entry, machine_exact _ _ _ h, Option.map_some, run, execute_exact, execute_exact]

/-- Read basic block references from the pinned terminators. Their label
numbers are below 100. Any additional decimal digit makes this reference
invalid. No conversion through a host string parser is used. -/
def blockNumber (rest : List Char) : Option Nat :=
  match rest with
  | [] => none
  | c :: cs =>
    if c.isDigit then
      let digit := c.toNat - 48
      match cs with
      | d :: ds =>
        if d.isDigit then
          if ds.head?.any Char.isDigit then none else some (10 * digit + (d.toNat - 48))
        else some digit
      | [] => some digit
    else none

def labels : List Char → List (Option Nat)
  | 'b' :: 'b' :: rest => blockNumber rest :: labels rest
  | _ :: rest => labels rest
  | [] => []

/-- A successful walk in a body terminates at a return, and each pair of
adjacent labels is present in the terminator of the original block. -/
def walk (body : Body) : List Nat → Bool
  | [] => false
  | [i] => (body.blocks[i]?.map fun op => op.terminator == "return;").getD false
  | i :: j :: rest =>
    (body.blocks[i]?.map fun op => (labels op.terminator.toList).contains (some j)).getD false &&
      walk body (j :: rest)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem outer_blocks : walk pin53713 [0,1,2] = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem inner_blocks (e : Exit) :
    walk pin53732 e.blocks = true ∧ 4 ∉ e.blocks ∧ e.blocks.length ≤ 18 := by
  cases e <;> simp only [Exit.blocks] <;> decide +kernel

theorem lifecycle (e : Exit) :
    (20 ∈ e.blocks ↔ ∃ t, e.result = .ok t) ∧
    (23 ∈ e.blocks ↔ ∃ f, e.result = .error f) ∧
    (22 ∈ e.blocks ↔ 5 ∈ e.blocks ∧ 23 ∈ e.blocks) := by
  cases e <;> simp [Exit.blocks, Exit.result]

theorem entry_bodies {f : PublicPin.Files} {p} (loaded : PublicPin.load f = some p) :
    ∃ text : String, f.nfa.mir = text.toUTF8 ∧
      PublicPin.Bound pin53713 (Artifact.rows text) ∧
      PublicPin.Bound pin53732 (Artifact.rows text) := by
  obtain ⟨text, same, inside⟩ := PublicPin.library_bound loaded
  exact ⟨text, same, inside pin53713 (List.mem_of_getElem? (i := 127) rfl),
    inside pin53732 (List.mem_of_getElem? (i := 128) rfl)⟩

/-- A loader-accepted library contains both exact entry bodies, their
observed normal path returns, and the byte-based, checked execution
refines the same total parser for every valid interval address. -/
theorem linked {f : PublicPin.Files} {p} (loaded : PublicPin.load f = some p)
    (a : Address) (cfg : NativeConfig) (s : String) (h : Ready s) :
    ∃ text : String, f.nfa.mir = text.toUTF8 ∧
      PublicPin.Bound pin53713 (Artifact.rows text) ∧
      PublicPin.Bound pin53732 (Artifact.rows text) ∧
      walk pin53713 [0,1,2] = true ∧ walk pin53732 (execute a cfg s).blocks = true ∧
      entry a cfg s = some (run cfg s) := by
  obtain ⟨text, same, outer, inner⟩ := entry_bodies loaded
  exact ⟨text, same, outer, inner, outer_blocks, (inner_blocks _).1, entry_exact _ _ _ h⟩

/-- Every parser implementation body in the selected library, including
the implicit closures for the constructors and numeric operation. -/
def parserBodies : List Body :=
  pinBodies.filter fun b => 53573 ≤ b.first && b.first ≤ 58374

theorem all_bodies {f : PublicPin.Files} {p} (loaded : PublicPin.load f = some p) :
    ∃ text : String, f.nfa.mir = text.toUTF8 ∧
      ∀ body ∈ parserBodies, PublicPin.Bound body (Artifact.rows text) := by
  obtain ⟨text, same, inside⟩ := PublicPin.library_bound loaded
  exact ⟨text, same, fun body mem => inside body (List.mem_filter.mp mem).1⟩

theorem entry_classification (a : Address) (cfg : NativeConfig) (s : String) (h : Ready s) :
    (∃ tree, entry a cfg s = some (.ok tree) ∧ Accepted cfg s tree) ∨
    (∃ e, entry a cfg s = some (.error e) ∧ e.kind = .syntax ∧ Rejected cfg s e) ∨
    (∃ e, entry a cfg s = some (.error e) ∧ e.kind = .unsupported ∧ Rejected cfg s e) := by
  simp only [entry_exact a cfg s h, Option.some.injEq]
  exact parse_source_classification cfg s

end RegexRel.SourceMatch.Parse
