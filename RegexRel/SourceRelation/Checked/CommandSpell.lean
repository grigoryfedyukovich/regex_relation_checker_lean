module

public import RegexRel.RelationModel.Endpoint
public import RegexRel.SourceMatch.ArgvSelections
public import Std.Data.String.ToInt

/-! Canonical Fix 04 argument spellings and a recognizer for their typed fields. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open MatchRelG3CliEndpoint (Options)
open SourceMatch.Argv.Syntax
  (alphabet alphabetName backend backendName inner innerName orientation orientationName rule boolArg)

inductive Request where
  | relation (request : RelationModel.Request)
  | matchText (pattern subject : String)
  deriving DecidableEq

def Request.command : Request → String
  | .relation (.empty _) => "empty"
  | .relation (.pair .inclusion _ _) => "includes"
  | .relation (.pair .overlap _ _) => "overlap"
  | .relation (.pair .equivalence _ _) => "equivalent"
  | .matchText _ _ => "match"

def Request.texts : Request → List String
  | .relation (.empty t) => [t]
  | .relation (.pair _ l r) | .matchText l r => [l, r]

/-- Clap requires a nonempty explicit path. Native argv separately accounts
for addressability and the Unix NUL restriction. -/
structure Settings where
  options : Options := {}
  explicitNonempty : options.explicit ≠ some "" := by simp

structure Fields where
  options : Options
  request : Request

def fields (s : Settings) (x : Request) : Fields := ⟨s.options, x⟩

namespace Spelling

abbrev Block := String × Option String

def Block.token (b : Block) : String :=
  match b.2 with
  | none => b.1
  | some value => b.1 ++ "=" ++ value

def block (key : String) (write : α → String) (value : Option α) : List Block :=
  value.toList.map fun v => (key, some (write v))

def switch (key : String) (on : Bool) : List Block :=
  if on then [(key, none)] else []

def ruleName : MatchCLI.Rule → String
  | .never => "never"
  | .no => "no"
  | .unknown => "unknown"
  | .nonYes => "non-yes"

def boolName (b : Bool) : String :=
  if b then "true" else "false"

def blocks (o : Options) : List Block :=
  block "--config" id o.explicit ++
  block "--alphabet" alphabetName o.flags.alphabet ++
  block "--max-states" (fun n => Nat.repr n.toNat) o.flags.states ++
  block "--timeout-ms" (fun n => Nat.repr n.toNat) o.flags.timeout ++
  block "--max-repeat" (fun n => Nat.repr n.toNat) o.flags.repetition ++
  block "--dot-matches-newline" boolName o.flags.dot ++
  block "--ci-exit-code" (fun n => Int.repr n.toInt) o.flags.exit ++
  block "--fail-on" ruleName o.rule ++
  block "--backend" backendName o.backend ++
  block "--abstraction-inner" innerName o.inner ++
  block "--orientation" orientationName o.orientation ++
  switch "--stats" o.stats ++
  switch "--print-config" o.printConfig ++
  switch "--json" o.json

def unsigned (s : String) : Option UInt64 := do
  let n ← s.toNat?
  guard (n < 2^64)
  return UInt64.ofNat n

def signed (s : String) : Option Int32 := do
  let n ← s.toInt?
  guard (-(2^31 : Int) ≤ n ∧ n < 2^31)
  return Int32.ofInt n

def path (s : String) : Option String :=
  if s.isEmpty then none else some s

/-- Split once, since all remaining equals signs belong to the value. -/
def splitFlag (token : String) : Block :=
  let key := token.toList.takeWhile (· != '=')
  match token.toList.drop key.length with
  | [] => (String.ofList key, none)
  | _ :: value => (String.ofList key, some (String.ofList value))

def readValue (value : Option (Option String)) (parse : String → Option α) :
    Option (Option α) :=
  match value with
  | some (some raw) => (parse raw).map some
  | _ => some none

def readField (bs : List Block) (key : String) (parse : String → Option α) :
    Option (Option α) :=
  readValue (bs.lookup key) parse

def readSwitch (bs : List Block) (key : String) : Bool :=
  bs.lookup key == some none

def readBlocks (bs : List Block) : Option Options := do
  let explicit ← readField bs "--config" path
  let a ← readField bs "--alphabet" alphabet
  let states ← readField bs "--max-states" unsigned
  let timeout ← readField bs "--timeout-ms" unsigned
  let repetition ← readField bs "--max-repeat" unsigned
  let dot ← readField bs "--dot-matches-newline" boolArg
  let exit ← readField bs "--ci-exit-code" signed
  let fail ← readField bs "--fail-on" rule
  let outer ← readField bs "--backend" backend
  let method ← readField bs "--abstraction-inner" inner
  let direction ← readField bs "--orientation" orientation
  return {explicit, flags := ⟨a, states, timeout, repetition, dot, exit⟩,
          backend := outer, inner := method, orientation := direction, rule := fail,
          stats := readSwitch bs "--stats", printConfig := readSwitch bs "--print-config",
          json := readSwitch bs "--json"}

/-- Require the fixed order, option names and number spellings of blocks.
The checks reject duplicates and unfamiliar or malformed options. -/
def readFlags (tokens : List String) : Option Options := do
  let flags ← readBlocks (tokens.map splitFlag)
  guard ((blocks flags).map Block.token == tokens)
  return flags

private theorem read_unsigned (n : UInt64) : unsigned (Nat.repr n.toNat) = some n := by
  simp [unsigned, Nat.toNat?_repr, n.toNat_lt, guard]

private theorem read_signed (n : Int32) : signed (Int.repr n.toInt) = some n := by
  have lo : -(2147483648 : Int) ≤ n.toInt := n.le_toInt
  have hi : n.toInt < (2147483648 : Int) := n.toInt_lt
  simp [signed, Int.toInt?_repr, lo, hi, guard]

private theorem read_rule (r : MatchCLI.Rule) : rule (ruleName r) = some r := by
  cases r <;> rfl

private theorem read_bool (b : Bool) : boolArg (boolName b) = some b := by
  cases b <;> rfl

private theorem split_value (key value : String) (clean : ∀ c ∈ key.toList, c != '=') :
    splitFlag (Block.token (key, some value)) = (key, some value) := by
  have take : ((key ++ "=" ++ value).toList.takeWhile (· != '=')) = key.toList := by
    simp only [String.toList_append, List.append_assoc, List.takeWhile_append_of_pos clean]
    have empty : (("=" ++ value).toList.takeWhile (· != '=')) = [] := by
      rw [String.toList_append]
      rfl
    rw [String.toList_append] at empty
    rw [empty, List.append_nil]
  simp only [Block.token, splitFlag, take]
  rw [String.toList_append, String.toList_append, List.append_assoc, List.drop_left]
  change (String.ofList key.toList, some (String.ofList value.toList)) = _
  simp

private theorem split_switch (key : String) (clean : ∀ c ∈ key.toList, c != '=') :
    splitFlag (Block.token (key, none)) = (key, none) := by
  have take : key.toList.takeWhile (· != '=') = key.toList := by
    simpa using List.takeWhile_append_of_pos (l₂ := ([] : List Char)) clean
  simp [Block.token, splitFlag, take]

private theorem split_block (key : String) (write : α → String) (value : Option α)
    (clean : key.toList.all (· != '=') = true) :
    ((block key write value).map Block.token).map splitFlag = block key write value := by
  cases value <;> simp [block, split_value _ _ (List.all_eq_true.mp clean)]

private theorem split_switch_block (key : String) (on : Bool)
    (clean : key.toList.all (· != '=') = true) :
    ((switch key on).map Block.token).map splitFlag = switch key on := by
  cases on <;> simp [switch, split_switch _ (List.all_eq_true.mp clean)]

private theorem split_blocks (o : Options) :
    ((blocks o).map Block.token).map splitFlag = blocks o := by
  simp (disch := decide) only [blocks, List.map_append, split_block, split_switch_block]

private theorem lookup_block (key other : String) (write : α → String) (v : Option α) :
    (block other write v).lookup key = if key == other then v.map (some ∘ write) else none := by
  cases v <;> cases h : key == other <;> simp [block, List.lookup_cons, h]

private theorem lookup_switch (key other : String) (on : Bool) :
    (switch other on).lookup key = if key == other && on then some none else none := by
  cases on <;> cases h : key == other <;> simp [switch, List.lookup_cons, h]

private theorem read_value (v : Option α) (write : α → String) (read : String → Option α)
    (inverse : ∀ x, v = some x → read (write x) = some x) :
    readValue (v.map (some ∘ write)) read = some v := by
  cases v <;> simp [readValue, inverse]

private theorem read_switch (on : Bool) :
    ((if on then some (none : Option String) else none) == some none) = on := by
  cases on <;> rfl

private theorem read_blocks (s : Settings) : readBlocks (blocks s.options) = some s.options := by
  have hp (p : String) (present : s.options.explicit = some p) : path (id p) = some p := by
    have h : p ≠ "" := fun eq => s.explicitNonempty (eq ▸ present)
    simp [path, String.isEmpty_iff, h]
  unfold readBlocks blocks readField readSwitch
  simp only [List.lookup_append, lookup_block, lookup_switch, Bool.and_eq_true, beq_iff_eq,
    String.reduceEq, true_and, false_and, ↓reduceIte, Option.or_none, Option.none_or]
  simp only [read_value _ _ _ hp, read_value _ _ _ (fun n _ => read_unsigned n),
    read_value _ _ _ (fun n _ => read_signed n), read_value _ _ _ (fun r _ => read_rule r),
    read_value _ _ _ (fun b _ => read_bool b),
    read_value _ _ _ (fun a _ => SourceMatch.Argv.Syntax.alphabet_name a),
    read_value _ _ _ (fun b _ => SourceMatch.Argv.Syntax.backend_name b),
    read_value _ _ _ (fun i _ => SourceMatch.Argv.Syntax.inner_name i),
    read_value _ _ _ (fun o _ => SourceMatch.Argv.Syntax.orientation_name o),
    read_switch, Bind.bind, Option.bind_some, pure]

theorem read_flags (s : Settings) :
    readFlags ((blocks s.options).map Block.token) = some s.options := by
  simp [readFlags, split_blocks, read_blocks, Bind.bind, guard, -List.map_map]

end Spelling

def spellPrefix (s : Settings) (x : Request) : List String :=
  "regexrel" :: ((Spelling.blocks s.options).map Spelling.Block.token ++ [x.command])

def spell (s : Settings) (x : Request) : List String :=
  spellPrefix s x ++ "--" :: x.texts

def spellUnseparated (s : Settings) (x : Request) : List String :=
  spellPrefix s x ++ x.texts

/-- The last one or two tokens are operands, regardless of their contents. -/
def splitRequest (rev : List String) : Option (List String × Request) :=
  match rev with
  | r :: l :: "--" :: "includes" :: revFlags => some (revFlags.reverse, .relation (.pair .inclusion l r))
  | r :: l :: "--" :: "overlap" :: revFlags => some (revFlags.reverse, .relation (.pair .overlap l r))
  | r :: l :: "--" :: "equivalent" :: revFlags => some (revFlags.reverse, .relation (.pair .equivalence l r))
  | t :: "--" :: "empty" :: revFlags => some (revFlags.reverse, .relation (.empty t))
  | t :: p :: "--" :: "match" :: revFlags => some (revFlags.reverse, .matchText p t)
  | _ => none

def recognize (argv : List String) : Option Fields := do
  let (flags, request) ← splitRequest argv.reverse
  let _ :: tokens := flags | none
  let options ← Spelling.readFlags tokens
  return ⟨options, request⟩

private theorem split_spelling (front : List String) (x : Request) :
    splitRequest (front ++ x.command :: "--" :: x.texts).reverse = some (front, x) := by
  cases x with
  | matchText => simp [Request.command, Request.texts, splitRequest]
  | relation request =>
    cases request with
    | empty => simp [Request.command, Request.texts, splitRequest]
    | pair kind => cases kind <;> simp [Request.command, Request.texts, splitRequest]

theorem spell_recognized (s : Settings) (x : Request) :
    recognize (spell s x) = some (fields s x) := by
  unfold recognize
  have spelled : spell s x =
      ("regexrel" :: (Spelling.blocks s.options).map Spelling.Block.token) ++
        x.command :: "--" :: x.texts := by
    simp [spell, spellPrefix]
  rw [spelled, split_spelling]
  simp [fields, Spelling.read_flags]

end RegexRel.SourceRelation.Checked.Command42
