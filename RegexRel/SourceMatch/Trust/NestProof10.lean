module

public import RegexRel.SourceMatch.Trust.NestRun10
public import RegexRel.SourceMatch.Nesting

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestRun10

open NestMir10 (Arms bit)
open NestCode10
open Nesting (ClassPosition)

def projectPosition : ClassPosition → Position
  | .outside => .outside
  | .opened => .openClass
  | .negated => .first
  | .inside => .rest

def project (s : Nesting.State) (offset : Nat) (rest : List Char) : Cursor :=
  ⟨rest, offset, projectPosition s.position, s.escaped, s.depth⟩

private theorem poll_nil (s : Nesting.State) (limit offset : Nat) :
    trace proved limit limit pollFuel 3 {cursor := project s offset []} =
      some (.done (.ok ())) := by
  rfl

/-- Registers after the poll, scalar copy and escape-flag write. -/
private def ready (p : Position) (depth offset : Nat) (ch : Char) (rest : List Char) : Regs :=
  {cursor := ⟨rest, offset + ch.utf8Size, p, ch == '\\', depth⟩,
    item := some (offset, ch), offset, ch}

private theorem jump {limit fuel label next : Nat} {r : Regs} {op : Op}
    (found : proved[label]? = some op)
    (executed : execute limit limit r op = some (.jump next r))
    (forward : (next == 3) = false) :
    trace proved limit limit (fuel + 1) label r = trace proved limit limit fuel next r := by
  rw [trace, found]
  have ne : next ≠ 3 := by simpa using forward
  simp [executed, ne]

private theorem testChar {limit fuel label next : Nat} {r : Regs} {ch : Char}
    {arms : Arms} {answer : Bool}
    (found : proved[label]? = some (.compareChar ch arms))
    (tested : (r.ch == ch) = answer)
    (target : arms.dest (bit answer) = next)
    (forward : (next == 3) = false) :
    trace proved limit limit (fuel + 1) label r = trace proved limit limit fuel next r :=
  jump found (by simp only [execute, tested, target]) forward

private theorem testDepth {limit fuel label next : Nat} {r : Regs}
    {arms : Arms} {answer : Bool}
    (found : proved[label]? = some (.compareDepth arms))
    (tested : (r.cursor.depth == limit) = answer)
    (target : arms.dest (bit answer) = next)
    (forward : (next == 3) = false) :
    trace proved limit limit (fuel + 1) label r = trace proved limit limit fuel next r :=
  jump found (by simp only [execute, tested, target]) forward

private theorem reaches_open (d top limit offset : Nat) (rest : List Char) :
    trace proved limit limit pollFuel 3
      {cursor := project ⟨.outside, false, d, top⟩ offset ('(' :: rest)} =
    trace proved limit limit 11 16 (ready .outside d offset '(' rest) := rfl

private theorem reaches_class (p : ClassPosition) (d top limit offset : Nat)
    (ch : Char) (rest : List Char) :
    trace proved limit limit pollFuel 3
      {cursor := project ⟨p, false, d, top⟩ offset (ch :: rest)} =
    trace proved limit limit 13 (match p with
      | .outside => 13
      | .opened => 12
      | .negated => 10
      | .inside => 11) (ready (projectPosition p) d offset ch rest) := by
  cases p <;> rfl

private def PollExact (s : Nesting.State) (limit offset : Nat)
    (ch : Char) (rest : List Char) : Prop :=
  trace proved limit limit pollFuel 3 {cursor := project s offset (ch :: rest)} =
    if Nesting.opening s.position s.escaped ch && s.depth == limit then
      some (.done (.error (Nesting.refusalAt limit offset)))
    else some (.again (project (Nesting.step s ch) (offset + ch.utf8Size) rest))

private theorem poll_open (d top limit offset : Nat) (rest : List Char) :
    PollExact ⟨.outside, false, d, top⟩ limit offset '(' rest := by
  unfold PollExact
  rw [reaches_open]
  by_cases depth : d = limit
  · have tested : (d == limit) = true := by simp [depth]
    rw [testDepth (answer := true) (next := 17) rfl tested rfl rfl]
    simp only [Nesting.opening, tested]
    rfl
  · have tested : (d == limit) = false := by simp [depth]
    rw [testDepth (answer := false) (next := 26) rfl tested rfl rfl]
    simp only [Nesting.opening, tested, Bool.and_false, Bool.false_eq_true, ite_false]
    rfl

private theorem poll_ordinary (d top limit offset : Nat) (ch : Char) (rest : List Char)
    (left : ch ≠ '[') (openGroup : ch ≠ '(') (closeGroup : ch ≠ ')') :
    PollExact ⟨.outside, false, d, top⟩ limit offset ch rest := by
  have leftTest : (ch == '[') = false := by simp [left]
  have openTest : (ch == '(') = false := by simp [openGroup]
  have closeTest : (ch == ')') = false := by simp [closeGroup]
  unfold PollExact
  rw [reaches_class]
  dsimp only [projectPosition]
  rw [testChar (answer := false) (next := 15) rfl leftTest rfl rfl,
    testChar (answer := false) (next := 28) rfl openTest rfl rfl,
    testChar (answer := false) (next := 31) rfl closeTest rfl rfl]
  simp [Nesting.opening, openGroup, Nesting.step]
  rfl

private theorem poll_outside (d top limit offset : Nat) (ch : Char) (rest : List Char) :
    PollExact ⟨.outside, false, d, top⟩ limit offset ch rest := by
  by_cases left : ch = '['
  · subst ch
    rfl
  by_cases openGroup : ch = '('
  · subst ch
    exact poll_open d top limit offset rest
  by_cases closeGroup : ch = ')'
  · subst ch
    rfl
  exact poll_ordinary d top limit offset ch rest left openGroup closeGroup

private theorem poll_opened (d top limit offset : Nat) (ch : Char) (rest : List Char) :
    PollExact ⟨.opened, false, d, top⟩ limit offset ch rest := by
  by_cases caret : ch = '^'
  · subst ch
    rfl
  have test : (ch == '^') = false := by simp [caret]
  unfold PollExact
  rw [reaches_class]
  dsimp only [projectPosition]
  rw [testChar (answer := false) (next := 10) rfl test rfl rfl]
  simp [Nesting.opening, Nesting.step, caret]
  rfl

private theorem poll_inside (d top limit offset : Nat) (ch : Char) (rest : List Char) :
    PollExact ⟨.inside, false, d, top⟩ limit offset ch rest := by
  by_cases right : ch = ']'
  · subst ch
    rfl
  have test : (ch == ']') = false := by simp [right]
  unfold PollExact
  rw [reaches_class]
  dsimp only [projectPosition]
  rw [testChar (answer := false) (next := 10) rfl test rfl rfl]
  simp [Nesting.opening, Nesting.step, right]
  rfl

private theorem poll_cons (s : Nesting.State) (limit offset : Nat)
    (ch : Char) (rest : List Char) :
    trace proved limit limit pollFuel 3 {cursor := project s offset (ch :: rest)} =
      if Nesting.opening s.position s.escaped ch && s.depth == limit then
        some (.done (.error (Nesting.refusalAt limit offset)))
      else some (.again (project (Nesting.step s ch) (offset + ch.utf8Size) rest)) := by
  change PollExact s limit offset ch rest
  rcases s with ⟨p, e, d, top⟩
  cases e with
  | true => cases p <;> rfl
  | false =>
    cases p with
    | outside => exact poll_outside d top limit offset ch rest
    | opened => exact poll_opened d top limit offset ch rest
    | negated => rfl
    | inside => exact poll_inside d top limit offset ch rest

theorem loop_eq (limit offset : Nat) (s : Nesting.State) (chars : List Char) :
    loop proved limit limit (chars.length + 1) (project s offset chars) =
      some (Nesting.scanAt limit s offset chars) := by
  induction chars generalizing s offset with
  | nil =>
    rw [loop, poll_nil]
    rfl
  | cons ch rest ih =>
    rw [loop, poll_cons, Nesting.scanAt]
    split
    · rfl
    · exact ih _ _

theorem run_eq (limit : Nat) (text : String) :
    run proved limit limit text = some (Nesting.scanAt limit Nesting.initial 0 text.toList) :=
  loop_eq limit 0 Nesting.initial text.toList

end RegexRel.SourceMatch.Trust.NestRun10
