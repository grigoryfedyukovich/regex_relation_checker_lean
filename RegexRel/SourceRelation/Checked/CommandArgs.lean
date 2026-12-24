module

public import RegexRel.SourceRelation.Checked.CommandSpell

/-! Fix 04 runs benchmark selection against the raw argv and then rewrites
the selected argv, respecting the separator in each operation. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

namespace Argv

abbrev Native := SourceMatch.Argv.Native

def starts (head token : String) : Bool :=
  head.toList.isPrefixOf token.toList

def separated (token : String) : Bool :=
  token.toList == "--".toList

def drawFlag (token : String) : Bool :=
  token.toList == "--draw".toList

def drawInline (token : String) : Bool :=
  starts "--draw=" token

def kindFollows (args : List String) : Bool :=
  args.head?.any fun kind => !starts "-" kind

/-- Both successful rewrite arms copy the remaining suffix verbatim. -/
def rewriteTail : List String → List String
  | [] => []
  | token :: tail =>
    if separated token then token :: tail
    else if drawInline token then
      let kind := String.ofList (token.toList.drop "--draw=".length)
      if kind.isEmpty then "draw" :: tail else "draw" :: kind :: tail
    else if drawFlag token && kindFollows tail then "draw" :: tail
    else token :: rewriteTail tail

/-- Skip argv[0] as a draw candidate. Rust checks the stop token at every
index, including zero. -/
def rewrite : List String → List String
  | [] => []
  | exe :: tail => if separated exe then exe :: tail else exe :: rewriteTail tail

private theorem follows_stops (before rest : List String) :
    kindFollows (before ++ "--" :: rest) = kindFollows before := by
  cases before <;> rfl

private theorem separated_iff (token : String) : separated token = true ↔ token = "--" := by
  rw [separated, beq_iff_eq, String.toList_inj]

private theorem rewriteTail_stops (before rest : List String) (fresh : "--" ∉ before) :
    rewriteTail (before ++ "--" :: rest) = rewriteTail before ++ "--" :: rest := by
  induction before with
  | nil => rfl
  | cons token tail ih =>
    have tailFresh : "--" ∉ tail := fun mem => fresh (List.mem_cons_of_mem _ mem)
    have keep : separated token = false := by
      apply Bool.eq_false_of_not_eq_true
      intro yes
      have eq := (separated_iff token).mp yes
      exact fresh (eq ▸ List.mem_cons_self)
    simp only [List.cons_append, rewriteTail, keep, Bool.false_eq_true, ↓reduceIte, follows_stops]
    split
    · split <;> rfl
    · split
      · rfl
      · rw [ih tailFresh, List.cons_append]

def reserved : List String :=
  ["empty", "match", "overlap", "includes", "equivalent", "syntax", "draw", "help"]

/-- Projection of the raw prefix Clap parse. Help and version display, like
parse errors, do not return a parsed Cli value. -/
inductive PrefixResult where
  | rejected
  | parsed (hasCommand hasDraw : Bool)
  deriving DecidableEq

def PrefixResult.commandPosition : PrefixResult → Bool
  | .rejected => false
  | .parsed hasCommand hasDraw => !hasCommand && !hasDraw

/-- A candidate is returned only when Rust would reach Path::is_file.
The Clap call occurs before the draw rewrite and sees the entire prefix
including argv[0]. -/
def pathToProbe (parsePrefix : List String → PrefixResult) (args : List String) :
    Option String :=
  if args.length < 2 then none
  else do
    let candidate ← args.getLast?
    guard (!starts "-" candidate && !reserved.contains candidate && !args.tail.contains "--")
    guard ((parsePrefix args.dropLast).commandPosition)
    return candidate

theorem path_no_separator_probe (parsePrefix : List String → PrefixResult) {argv : List String}
    (separator : "--" ∈ argv.tail) : pathToProbe parsePrefix argv = none := by
  unfold pathToProbe
  split
  · rfl
  · cases argv.getLast? <;> simp [separator, guard]

theorem path_no_prefix_probe (parsePrefix : List String → PrefixResult) (args : List String)
    (blocked : (parsePrefix args.dropLast).commandPosition = false) :
    pathToProbe parsePrefix args = none := by
  unfold pathToProbe
  split
  · rfl
  · cases args.getLast? <;> simp [blocked, guard]

private def safe (token : String) : Bool :=
  !separated token && !drawInline token && !drawFlag token

private theorem rewriteTail_safe {args : List String} (clean : args.all safe = true) :
    rewriteTail args = args := by
  induction args with
  | nil => rfl
  | cons token tail ih =>
    simp only [List.all_cons, safe, Bool.and_eq_true, Bool.not_eq_true'] at clean
    obtain ⟨⟨⟨hs, hi⟩, hf⟩, ht⟩ := clean
    simp [rewriteTail, hs, hi, hf, ih ht]

private theorem safe_block (key : String) (write : α → String) (value : Option α)
    (safeValue : ∀ v, safe (key ++ "=" ++ v) = true) :
    ((Spelling.block key write value).map Spelling.Block.token).all safe = true := by
  cases value <;> simp [Spelling.block, Spelling.Block.token, safeValue]

private theorem safe_switch (key : String) (on : Bool) (safeKey : safe key = true) :
    ((Spelling.switch key on).map Spelling.Block.token).all safe = true := by
  cases on <;> simp [Spelling.switch, Spelling.Block.token, safeKey]

private theorem safe_flags (s : Settings) :
    ((Spelling.blocks s.options).map Spelling.Block.token).all safe = true := by
  simp only [Spelling.blocks, List.map_append, List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals first
    | apply safe_block
      intro v
      unfold safe separated drawInline drawFlag starts
      simp only [String.toList_append]
      rfl
    | apply safe_switch
      decide

private theorem safe_command (x : Request) : safe x.command = true := by
  cases x with
  | matchText => rfl
  | relation r =>
    cases r with
    | empty => rfl
    | pair k => cases k <;> rfl

private theorem spellPrefix_safe (s : Settings) (x : Request) :
    (spellPrefix s x).tail.all safe = true := by
  simp only [spellPrefix, List.tail_cons, List.all_append, List.all_cons, safe_flags, safe_command,
    List.all_nil, Bool.and_self]

end Argv

theorem rewrite_stops (before rest : List String) (fresh : "--" ∉ before) :
    Argv.rewrite (before ++ "--" :: rest) = Argv.rewrite before ++ "--" :: rest := by
  cases before with
  | nil => rfl
  | cons exe tail =>
    have tailFresh : "--" ∉ tail := fun mem => fresh (List.mem_cons_of_mem _ mem)
    have keep : Argv.separated exe = false := by
      apply Bool.eq_false_of_not_eq_true
      intro yes
      have eq := (Argv.separated_iff exe).mp yes
      exact fresh (eq ▸ List.mem_cons_self)
    simp [Argv.rewrite, keep, Argv.rewriteTail_stops _ _ tailFresh]

theorem spell_rewrite (s : Settings) (x : Request) : Argv.rewrite (spell s x) = spell s x := by
  have clean := Argv.spellPrefix_safe s x
  have fresh : "--" ∉ spellPrefix s x := by
    intro mem
    change "--" ∈ "regexrel" :: _ at mem
    have tail : "--" ∈ (spellPrefix s x).tail := by
      simpa only [spellPrefix, List.tail_cons, List.mem_cons, String.reduceEq, false_or] using mem
    exact Bool.noConfusion (List.all_eq_true.mp clean "--" tail)
  have front : Argv.rewrite (spellPrefix s x) = spellPrefix s x := by
    have tail := Argv.rewriteTail_safe clean
    simpa [spellPrefix, Argv.rewrite, show Argv.separated "regexrel" = false from rfl] using tail
  simp [spell, rewrite_stops _ _ fresh, front]

theorem spell_separator (s : Settings) (x : Request) : "--" ∈ (spell s x).tail := by
  simp [spell, spellPrefix]

/-- Native scope supplies both the platform byte bound and the NUL
restriction on each operand. -/
theorem spell_native {s : Settings} {x : Request} (native : Argv.Native (spell s x)) :
    ∀ text ∈ x.texts, text.utf8ByteSize < 2^63 ∧ text.toList.contains '\x00' = false := by
  intro text mem
  exact native.strings text (by simp [spell, mem])

namespace Expansion

structure Services where
  parsePrefix : List String → Argv.PrefixResult
  isFile : String → Bool

/-- A returned file enters benchmark expansion. On None, no benchmark
content is loaded and the input argv is passed to the draw rewrite. -/
def probe (svc : Services) (argv : List String) : Option String :=
  (Argv.pathToProbe svc.parsePrefix argv).filter svc.isFile

end Expansion

theorem no_probe (svc : Expansion.Services) {argv : List String} (separated : "--" ∈ argv.tail) :
    Expansion.probe svc argv = none := by
  simp [Expansion.probe, Argv.path_no_separator_probe _ separated, Option.filter]

theorem spell_no_probe (svc : Expansion.Services) (s : Settings) (x : Request) :
    Expansion.probe svc (spell s x) = none :=
  no_probe svc (spell_separator s x)

namespace E3

/-- The external Clap parse on canonical spellings supplies the same typed
fields as the executable recognizer. -/
def ClapCanonical (parseFrom : List String → Option Fields) : Prop :=
  ∀ {argv result}, Argv.Native argv → recognize argv = some result → parseFrom argv = some result

/-- On a command vector spelled without the separator, the prefix before
the final operand either fails to parse or already has a command. This
is the Clap contract for bypassing the benchmark probe in that syntax. -/
def ClapOperandPrefix (svc : Expansion.Services) : Prop :=
  ∀ (s : Settings) (x : Request), Argv.Native (spellUnseparated s x) →
    let result := svc.parsePrefix (spellUnseparated s x).dropLast
    result = .rejected ∨ ∃ draw, result = .parsed true draw

end E3

theorem no_probe_unseparated (svc : Expansion.Services) (clap : E3.ClapOperandPrefix svc)
    (s : Settings) (x : Request) (native : Argv.Native (spellUnseparated s x)) :
    Expansion.probe svc (spellUnseparated s x) = none := by
  have blocked : (svc.parsePrefix (spellUnseparated s x).dropLast).commandPosition = false := by
    rcases clap s x native with bad | ⟨draw, command⟩
    · rw [bad]
      rfl
    · rw [command]
      rfl
  simp [Expansion.probe, Argv.path_no_prefix_probe _ _ blocked, Option.filter]

theorem spell_clap (parseFrom : List String → Option Fields) (clap : E3.ClapCanonical parseFrom)
    (s : Settings) (x : Request) (native : Argv.Native (spell s x)) :
    parseFrom (Argv.rewrite (spell s x)) = some (fields s x) := by
  rw [spell_rewrite]
  exact clap native (spell_recognized s x)

end RegexRel.SourceRelation.Checked.Command42
