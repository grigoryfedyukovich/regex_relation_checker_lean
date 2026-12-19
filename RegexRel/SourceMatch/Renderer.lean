module

public import RegexRel.MatchRelA1MirRefine
public import RegexRel.SourceMatch.Execution
public import Init.Data.Nat.ToString

@[expose] public section
namespace RegexRel.SourceMatch.Renderer

open MatchRelA1Image MatchRelA1MirDecode MatchRelA1MirCaptured

/-!
A certificate for the two selected rustc 1.100.1 bodies. The grammar admits
one layout. Its variable operands are the nine fields of `Lookup`. A witness is
checked by re-encoding every line, including debug scopes, the second occurrence
of the subtraction literal in the assertion, and each unwind annotation.
Only the pinned member of this grammar is enabled by `decode`.
-/

def comparison : Comparison → String
  | .lt => "Lt"
  | .le => "Le"
  | .gt => "Gt"
  | .ge => "Ge"

def projection : Field → String
  | .start => "0"
  | .finish => "1"

def literal : Bool → String
  | true => "true"
  | false => "false"

/-- `switchInt` prints the false target first. -/
def destinations : Bool → String
  | true => "4, otherwise: bb3"
  | false => "3, otherwise: bb4"

inductive Terminator where
  | deref | partition | branch (onTrueSubtracts : Bool)
  | assertion (offset : Nat) | join | index | ret
  deriving DecidableEq

-- Right association permits cancellation one token at a time.
local infixr:65 " +++ " => HAppend.hAppend

def Terminator.text : Terminator → String
  | .deref =>
      "        _5 = <Vec<Interval> as Deref>::deref(move _6) -> [return: bb1, unwind unreachable];"
  | .partition =>
      "        _4 = core::slice::<impl [Interval]>::partition_point::<{closure@src/charset.rs:104:30: 104:40}>(copy _5, move _7) -> [return: bb2, unwind unreachable];"
  | .branch b =>
      "        switchInt(move _9) -> [0: bb" +++ destinations b +++ "];"
  | .assertion n =>
      r#"        assert(!move (_14.1: bool), "attempt to compute `{} - {}`, which would overflow", copy _4, const "# +++
      n.repr +++ "_" +++ "usize) -> [success: bb5, unwind unreachable];"
  | .join => "        goto -> bb7;"
  | .index =>
      "        _11 = <Vec<Interval> as std::ops::Index<usize>>::index(move _12, move _13) -> [return: bb6, unwind unreachable];"
  | .ret => "        return;"

/-- Method blocks 0 through 7 and the distinct closure block, in print order. -/
structure Exits where
  b0 : Terminator
  b1 : Terminator
  b2 : Terminator
  b3 : Terminator
  b4 : Terminator
  b5 : Terminator
  b6 : Terminator
  b7 : Terminator
  closure : Terminator

def exits (p : Lookup) : Exits :=
  ⟨.deref, .partition, .branch p.onTrueSubtracts, .assertion p.offset,
    .join, .index, .join, .ret, .ret⟩

def method (p : Lookup) (e : Exits) : String :=
  r#"fn charset::<impl at src/charset.rs:26:1: 26:13>::contains(_1: &CharSet, _2: char) -> bool {
    debug self => _1;
    debug ch => _2;
    let mut _0: bool;
    let _3: u32;
    let _5: &[charset::Interval];
    let mut _6: &std::vec::Vec<charset::Interval>;
    let mut _7: {closure@src/charset.rs:104:30: 104:40};
    let mut _8: &u32;
    let mut _9: bool;
    let mut _10: u32;
    let mut _11: &charset::Interval;
    let mut _12: &std::vec::Vec<charset::Interval>;
    let mut _13: usize;
    let mut _14: (usize, bool);
    scope 1 {
        debug value => _3;
        let _4: usize;
        scope 2 {
            debug insertion => _4;
        }
    }

    bb0: {
        _3 = copy _2 as u32 (IntToInt);
        _6 = &((*_1).0: std::vec::Vec<charset::Interval>);
"# +++ e.b0.text +++ r#"
    }

    bb1: {
        _8 = &_3;
        _7 = {closure@src/charset.rs:104:30: 104:40} { value: move _8 };
"# +++ e.b1.text +++ r#"
    }

    bb2: {
        _9 = "# +++ comparison p.guardCompare +++ "(copy _4, const " +++
    p.threshold.repr +++ "_" +++ r#"usize);
"# +++ e.b2.text +++ r#"
    }

    bb3: {
        _12 = &((*_1).0: std::vec::Vec<charset::Interval>);
        _14 = SubWithOverflow(copy _4, const "# +++ p.offset.repr +++ "_" +++ r#"usize);
"# +++ e.b3.text +++ r#"
    }

    bb4: {
        _0 = const "# +++ literal p.shortResult +++ ";\n" +++ e.b4.text +++ r#"
    }

    bb5: {
        _13 = move (_14.0: usize);
"# +++ e.b5.text +++ r#"
    }

    bb6: {
        _10 = copy ((*_11)."# +++ projection p.endpointField +++ r#": u32);
        _0 = "# +++ comparison p.endpointCompare +++ "(move _10, copy _3);\n" +++ e.b6.text +++ r#"
    }

    bb7: {
"# +++ e.b7.text +++ "\n    }\n}\n"

def predicate (p : Lookup) (e : Exits) : String :=
  r#"fn charset::<impl at src/charset.rs:26:1: 26:13>::contains::{closure#0}(_1: &mut {closure@src/charset.rs:104:30: 104:40}, _2: &Interval) -> bool {
    debug interval => _2;
    debug value => (*((*_1).0: &u32));
    let mut _0: bool;
    let mut _3: u32;
    let mut _4: u32;
    let mut _5: &u32;

    bb0: {
        _3 = copy ((*_2)."# +++ projection p.predicateField +++ r#": u32);
        _5 = no_retag copy ((*_1).0: &u32);
        _4 = copy (*_5);
        _0 = "# +++ comparison p.predicateCompare +++ "(move _3, move _4);\n" +++
    e.closure.text +++ "\n    }\n}\n"

def render (p : Lookup) : String × String :=
  (method p (exits p), predicate p (exits p))

def check (bodies : String × String) (p : Lookup) : Bool :=
  decide (bodies = render p ∧ p = captured)

theorem check_iff (bodies : String × String) (p : Lookup) :
    check bodies p = true ↔ bodies = render captured ∧ p = captured := by
  simp only [check, decide_eq_true_eq]
  constructor <;> rintro ⟨h, rfl⟩ <;> exact ⟨h, rfl⟩

def decode (bodies : String × String) : Option Lookup :=
  if check bodies captured then some captured else none

theorem decode_iff (bodies : String × String) (p : Lookup) :
    decode bodies = some p ↔ bodies = render captured ∧ p = captured := by
  simp only [decode, check_iff, and_true]
  split
  · rename_i h
    simp [h, eq_comm]
  · rename_i h
    simp [h]

private theorem fixed_width {α : Type} (f : α → String)
    (same : ∀ a b, (f a).toList.length = (f b).toList.length)
    (inj : ∀ a b, f a = f b → a = b) {a b : α} {x y : String} :
    f a ++ x = f b ++ y ↔ a = b ∧ x = y := by
  rw [← String.toList_inj, String.toList_append, String.toList_append,
    List.append_eq_append_iff_of_size_eq_left (same a b),
    String.toList_inj, String.toList_inj]
  exact and_congr ⟨inj a b, congrArg f⟩ Iff.rfl

private theorem comparison_inj {a b : Comparison} {x y : String} :
    comparison a ++ x = comparison b ++ y ↔ a = b ∧ x = y :=
  fixed_width comparison (by intro s t; cases s <;> cases t <;> rfl)
    (by intro s t; cases s <;> cases t <;> decide)

private theorem projection_inj {a b : Field} {x y : String} :
    projection a ++ x = projection b ++ y ↔ a = b ∧ x = y :=
  fixed_width projection (by intro s t; cases s <;> cases t <;> rfl)
    (by intro s t; cases s <;> cases t <;> decide)

private theorem destinations_inj {a b : Bool} {x y : String} :
    destinations a ++ x = destinations b ++ y ↔ a = b ∧ x = y :=
  fixed_width destinations (by intro s t; cases s <;> cases t <;> rfl)
    (by intro s t; cases s <;> cases t <;> decide)

private theorem literal_inj {a b : Bool} {x y : String} :
    literal a ++ x = literal b ++ y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    have hhead := congrArg (fun s => s.toList.head?) h
    rw [show (literal a ++ x).toList.head? = some (if a then 't' else 'f') by
          cases a <;> rw [String.toList_append] <;> rfl,
        show (literal b ++ y).toList.head? = some (if b then 't' else 'f') by
          cases b <;> rw [String.toList_append] <;> rfl] at hhead
    have eq : a = b := by cases a <;> cases b <;> simp_all
    exact ⟨eq, (String.append_right_inj _).mp (eq ▸ h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem read_usize (n : Nat) (tail : String) :
    Nat.ofDigitChars 10 ((n.repr ++ ("_" ++ tail)).toList.takeWhile Char.isDigit) 0 = n := by
  rw [String.toList_append, Nat.toList_repr, String.toList_append,
    List.takeWhile_append_of_pos (fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h)]
  change Nat.ofDigitChars 10 (Nat.toDigits 10 n ++ []) 0 = n
  simp

private theorem usize_inj {a b : Nat} {x y : String} :
    a.repr ++ ("_" ++ x) = b.repr ++ ("_" ++ y) ↔ a = b ∧ x = y := by
  constructor
  · intro h
    have eq : a = b := by rw [← read_usize a x, h, read_usize]
    subst b
    exact ⟨rfl, (String.append_right_inj _).mp ((String.append_right_inj _).mp h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Even arbitrary decimal literals are delimited by the underscore in `_usize`.
The projection, comparison and branch encodings have fixed width. -/
theorem render_injective {p q : Lookup} (h : render p = render q) : p = q := by
  simp only [render, method, predicate, exits, Terminator.text, Prod.mk.injEq,
    String.append_assoc, String.append_right_inj, comparison_inj, projection_inj,
    destinations_inj, literal_inj, usize_inj] at h
  rcases h with ⟨⟨guardEq, thresholdEq, branchEq, offsetEq, _, shortEq, endFieldEq, endCmpEq, _⟩,
    predFieldEq, predCmpEq, _⟩
  cases p
  cases q
  simp_all only

/-- The byte-for-byte test fixes the original operands even if the candidate
parameters came from an untrusted extractor. -/
theorem checked_parameters {bodies : String × String} {p q : Lookup}
    (ok : decode bodies = some p) (candidate : bodies = render q) : q = p := by
  obtain ⟨h, rfl⟩ := (decode_iff _ _).mp ok
  exact render_injective (candidate.symm.trans h)

theorem decode_of_render (p : Lookup) :
    decode (render p) = some captured ↔ p = captured := by
  simp only [decode_iff, eq_self, and_true]
  exact ⟨render_injective, congrArg render⟩

theorem reject_changed {bodies : String × String} (changed : bodies ≠ render captured) :
    decode bodies = none := by
  simp only [decode, check_iff, changed, false_and, ↓reduceIte]

theorem reject_mutated {p : Lookup} (changed : p ≠ captured) :
    decode (render p) = none :=
  reject_changed (fun eq => changed (render_injective eq))

theorem rejected_edits :
    decode (render predicateChanged) = none ∧
    decode (render endpointChanged) = none ∧
    decode (render offsetChanged) = none ∧
    decode (render guardChanged) = none ∧
    decode (render branchChanged) = none := by
  exact ⟨reject_mutated (by decide), reject_mutated (by decide), reject_mutated (by decide),
    reject_mutated (by decide), reject_mutated (by decide)⟩

/-- An unreachable unwind is a syntactic annotation. A panic at the assertion
or bounds check is an abort in this compiler profile. -/
inductive Edge where
  | next (block : Nat)
  | abort
  | unwindUnreachable
  | returned
  deriving DecidableEq, Repr

def Terminator.edges : Terminator → List Edge
  | .deref => [.next 1, .unwindUnreachable]
  | .partition => [.next 2, .unwindUnreachable]
  | .branch true => [.next 4, .next 3]
  | .branch false => [.next 3, .next 4]
  | .assertion _ => [.next 5, .abort, .unwindUnreachable]
  | .join => [.next 7]
  | .index => [.next 6, .abort, .unwindUnreachable]
  | .ret => [.returned]

def Exits.table (e : Exits) : List (List Edge) :=
  [e.b0, e.b1, e.b2, e.b3, e.b4, e.b5, e.b6, e.b7, e.closure].map Terminator.edges

/-- Every table row comes from a terminator used for rendering. The final row
is the closure's block 0. Rows retain the order of printed destinations. -/
theorem decoded_table {bodies : String × String} {p : Lookup} (ok : decode bodies = some p) :
    (exits p).table = [
      [.next 1, .unwindUnreachable],
      [.next 2, .unwindUnreachable],
      [.next 4, .next 3],
      [.next 5, .abort, .unwindUnreachable],
      [.next 7],
      [.next 6, .abort, .unwindUnreachable],
      [.next 7],
      [.returned],
      [.returned]] := by
  rw [((decode_iff _ _).mp ok).2]
  rfl

def checkTable (bodies : String × String) (rows : List (List Edge)) : Bool :=
  match decode bodies with
  | some p => decide (rows = (exits p).table)
  | none => false

theorem complete_table {bodies : String × String} {p : Lookup} (ok : decode bodies = some p)
    (rows : List (List Edge)) :
    checkTable bodies rows = true ↔ rows = (exits p).table := by
  simp only [checkTable, ok, decide_eq_true_eq]

theorem missing_edge_rejected {bodies : String × String} {p : Lookup}
    (ok : decode bodies = some p) {rows : List (List Edge)} {i : Nat} {edge : Edge}
    (required : edge ∈ (exits p).table.getD i []) (omitted : edge ∉ rows.getD i []) :
    checkTable bodies rows = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [(complete_table ok _).mp h] at omitted
  exact omitted required

/-- The lowered image splits the first block, fuses the join into both
returns, and sends subtraction and indexing failures to distinct trap exits. -/
theorem decoded_lower {bodies : String × String} {p : Lookup} (ok : decode bodies = some p) :
    MatchRelA1Image.decode p.lower = some p.typed ∧
    p.typed.blocks.map nextBlocks =
      [[1], [2], [3], [4,7], [5,8], [6,9], [], [], [], []] ∧
    p.typed.blocks[8]? = some .trap ∧ p.typed.blocks[9]? = some .trap ∧
    p.lower.closures = [⟨6, 3, .start, .le⟩] := by
  rw [((decode_iff _ _).mp ok).2]
  exact ⟨lower_decodes _, rfl, rfl, rfl, rfl⟩

open Execution

def blockIndex : State → Nat
  | .bb0 .. => 0
  | .bb1 .. => 1
  | .bb2 .. => 2
  | .bb3 .. => 3
  | .bb4 => 4
  | .bb5 .. => 5
  | .bb6 .. => 6
  | .bb7 .. => 7

/-- Other errors, including fuel exhaustion, have no permitted edge. -/
def transferEdge : Transfer → Option Edge
  | .next next => some (.next (blockIndex next))
  | .finish (.ok _) => some .returned
  | .finish (.error .trap) => some .abort
  | .finish (.error _) => none

/-- Every transition of the operational semantics follows a successor of
the corresponding printed terminator, including both abnormal stops. -/
theorem step_covered (p : Lookup) (s : State) :
    ∃ edge ∈ (exits p).table.getD (blockIndex s) [],
      transferEdge (step p s).2 = some edge ∧ edge ≠ .unwindUnreachable := by
  cases s with
  | bb0 => exact ⟨.next 1, by simp [exits, Exits.table, Terminator.edges, blockIndex, List.getD], rfl, by decide⟩
  | bb1 => exact ⟨.next 2, by simp [exits, Exits.table, Terminator.edges, blockIndex, List.getD], rfl, by decide⟩
  | bb2 r v cut =>
    cases pol : p.onTrueSubtracts <;> cases test : p.guardCompare.test cut p.threshold <;>
      simp [exits, Exits.table, Terminator.edges, blockIndex, List.getD, step, pol, test, transferEdge]
  | bb3 r v cut =>
    cases flag : (subWithOverflow cut p.offset).2 <;>
      simp [exits, Exits.table, Terminator.edges, blockIndex, List.getD, step, flag, transferEdge]
  | bb4 => exact ⟨.next 7, by simp [exits, Exits.table, Terminator.edges, blockIndex, List.getD], rfl, by decide⟩
  | bb5 v vec i =>
    cases found : indexVector vec i <;>
      simp [exits, Exits.table, Terminator.edges, blockIndex, List.getD, step, found, transferEdge]
  | bb6 => exact ⟨.next 7, by simp [exits, Exits.table, Terminator.edges, blockIndex, List.getD], rfl, by decide⟩
  | bb7 => exact ⟨.returned, by simp [exits, Exits.table, Terminator.edges, blockIndex, List.getD], rfl, by decide⟩

theorem checked_step {bodies : String × String} {p : Lookup} {rows : List (List Edge)}
    (ok : decode bodies = some p) (checked : checkTable bodies rows = true) (s : State) :
    ∃ edge ∈ rows.getD (blockIndex s) [],
      transferEdge (step p s).2 = some edge ∧ edge ≠ .unwindUnreachable := by
  rw [(complete_table ok rows).mp checked]
  exact step_covered p s

/-- Follow the exact `switchInt` arm. Slot 0 is the zero target and slot 1
is the otherwise target, even if the two destinations are exchanged. -/
theorem switch_edge (p : Lookup) (r : Receiver) (v cut : Nat) :
    (exits p).b2.edges[if p.guardCompare.test cut p.threshold then 1 else 0]? =
      transferEdge (step p (.bb2 r v cut)).2 := by
  cases pol : p.onTrueSubtracts <;> cases test : p.guardCompare.test cut p.threshold <;>
    simp [exits, Terminator.edges, transferEdge, step, pol, test, blockIndex]

theorem closure_covered (p : Lookup) (v : Nat) (item : Interval) :
    (exits p).closure.edges = [.returned] ∧
    invoke p ⟨bindPredicate v⟩ ⟨item⟩ =
      MatchRelA1Execute.Closure.test p.typedClosure v item :=
  ⟨rfl, rfl⟩

/-- In particular, omitting just the unreachable unwind from the assertion
fails even with a correct normal target and abort entry. -/
theorem assertion_omission {bodies : String × String} {p : Lookup}
    (ok : decode bodies = some p) {rows : List (List Edge)}
    (edited : rows.getD 3 [] = [.next 5, .abort]) : checkTable bodies rows = false := by
  apply missing_edge_rejected (i := 3) (edge := .unwindUnreachable) ok
  · rw [decoded_table ok]
    decide
  · rw [edited]
    decide

end RegexRel.SourceMatch.Renderer
