module

public import RegexRel.SourceMatch.Trust.RecursiveCleanup
public import RegexRel.SourceMatch.Trust.CharsetMatch

/-! Normal-return ownership of the class accumulator and range operands.
The scanner keeps the number of committed members. This number describes
logical contributions to the accumulator, independent of interval merging.
Actual normalized sets are produced by the checked charset service. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassCleanup

open RecursiveCleanup (Exit Local Owner Action Event Run release failed returning)
open RustParserRecursive (Parsed)
open RustParserClass (ClassWalk)
open RustParserStream (sourceSpan)
open RegexSourceLanguage (Policy ClassItem Escape)
open ParserSites (Result Fault Hit abortAt)
open MatchRelB2MirEndpoint (Address)
open PublicPin (pin57282)

structure Program where
  exits : List Exit
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨[⟨66,9,67⟩,⟨67,91,68⟩,⟨68,53,72⟩,⟨70,9,71⟩,⟨72,34,11⟩,
    ⟨73,53,74⟩,⟨74,34,75⟩,⟨75,9,76⟩]⟩

def candidate (image : List String) : Option Program := do
  let blocks ← RecursiveCleanup.readBody image pin57282
  return ⟨← [66,67,68,70,72,73,74,75].mapM (RecursiveCleanup.exit blocks)⟩

def decode (mir : String) : Option Program := do
  let image := Artifact.rows mir
  let p ← candidate image
  if pin57282.check image && decide (p = canonical) then some p else none

theorem decode_exact {mir : String} {p : Program} (ok : decode mir = some p) :
    candidate (Artifact.rows mir) = some p ∧ p = canonical ∧
      PublicPin.Bound pin57282 (Artifact.rows mir) := by
  obtain ⟨q, read, checked⟩ := Option.bind_eq_some_iff.mp ok
  split at checked
  · rename_i accepted
    cases checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact ⟨read, accepted.2, PublicPin.Body.check_iff.mp accepted.1⟩
  · contradiction

def releaseChain (p : Program) (endAt : Nat) : Nat → List Owner → Option (List RecursiveCleanup.Event)
  | pc, [] => if pc == endAt then some [] else none
  | pc, owned :: rest => do
    let step ← p.exits.find? (·.block == pc)
    let (after, events) ← release step step.target (some owned)
    guard after.isNone
    let tail ← releaseChain p endAt step.target rest
    return events ++ tail

abbrev accumulator (count : Nat) : Owner := ⟨.classAccumulator,count⟩
abbrev left : Owner := ⟨.classLeft,1⟩
abbrev right : Owner := ⟨.classRight,1⟩
abbrev range : Owner := ⟨.classRange,1⟩

def rejectClass (p : Program) (input : String) (i count : Nat) (extra : List Owner) (fault : Fault) : Run α :=
  let pc := match extra with
    | [] => 75
    | [_] => 74
    | _ => 73
  returning input i (.error fault) (releaseChain p 76 pc (extra ++ [accumulator count]))

theorem reject_base (input : String) (i count : Nat) (fault : Fault) :
    rejectClass (α := α) canonical input i count [] fault =
      ⟨.error fault,[⟨.drop,75,accumulator count⟩]⟩ := rfl

theorem reject_left (input : String) (i count : Nat) (fault : Fault) :
    rejectClass (α := α) canonical input i count [left] fault =
      ⟨.error fault,[⟨.drop,74,left⟩,⟨.drop,75,accumulator count⟩]⟩ := rfl

theorem reject_range (input : String) (i count : Nat) (fault : Fault) :
    rejectClass (α := α) canonical input i count [right,left] fault =
      ⟨.error fault,[⟨.drop,73,right⟩,⟨.drop,74,left⟩,⟨.drop,75,accumulator count⟩]⟩ := rfl

def commit (p : Program) (tok : ClassItem) (count : Nat) : Option (List RecursiveCleanup.Event) := do
  let (dropAt, replaceAt, cleanupAt, temps) := match tok with
    | .unit _ => (70,71,72,[left])
    | .range _ _ => (66,67,67,[range,right,left])
  let old ← releaseChain p replaceAt dropAt [accumulator count]
  let temps ← releaseChain p 11 cleanupAt temps
  return old ++ (⟨.transfer,replaceAt,accumulator (count + 1)⟩ :: temps)

theorem commit_unit (tok : RegexSourceLanguage.ClassToken) (count : Nat) :
    commit canonical (.unit tok) count = some
      [⟨.drop,70,accumulator count⟩,⟨.transfer,71,accumulator (count + 1)⟩,⟨.drop,72,left⟩] := rfl

theorem commit_range (a b : RegexSourceLanguage.ClassToken) (count : Nat) :
    commit canonical (.range a b) count = some
      [⟨.drop,66,accumulator count⟩,⟨.transfer,67,accumulator (count + 1)⟩,
       ⟨.drop,67,range⟩,⟨.drop,68,right⟩,⟨.drop,72,left⟩] := rfl

structure Member where
  output : Except Hit CharClass
  temporary : List Owner

def member (im : EscapeRoute.Image mir) (policy : Policy) (input : String) (first : Bool)
    (i k : Nat) : ClassItem → Member
  | .unit tok =>
    match ClassLoop.resume (ClassRoute.controls im.cls).left 31 32
        (EscapeRoute.inspect im policy first tok (sourceSpan input i k)) with
    | .error e => ⟨.error e,[]⟩
    | .ok (.literal c) => ⟨.ok (RegexRel.literal c.toNat),[left]⟩
    | .ok (.charSet set) => ⟨.ok set,[left]⟩
  | .range a b =>
    let cfg := ClassRoute.controls im.cls
    let j := i + a.spelling.length
    match ClassLoop.resume cfg.left 31 32 (EscapeRoute.inspect im policy first a (sourceSpan input i j)) with
    | .error e => ⟨.error e,[]⟩
    | .ok x =>
      match ClassLoop.resume cfg.right 49 50 (EscapeRoute.inspect im policy false b (sourceSpan input (j + 1) k)) with
      | .error e => ⟨.error e,[left]⟩
      | .ok y => ⟨ClassLoop.combine cfg input i j k x y,[right,left]⟩

theorem member_output (im : EscapeRoute.Image mir) (policy : Policy) (input : String) (first : Bool)
    (i k : Nat) (tok : ClassItem) :
    (member im policy input first i k tok).output = EscapeRoute.interpret im policy input first i k tok := by
  cases tok with
  | unit t =>
    unfold member EscapeRoute.interpret
    dsimp only
    cases ClassLoop.resume (ClassRoute.controls im.cls).left 31 32
        (EscapeRoute.inspect im policy first t (sourceSpan input i k)) with
    | error _ => rfl
    | ok value => cases value <;> rfl
  | range a b =>
    unfold member EscapeRoute.interpret
    dsimp only
    cases ClassLoop.resume (ClassRoute.controls im.cls).left 31 32
        (EscapeRoute.inspect im policy first a (sourceSpan input i (i + a.spelling.length))) with
    | error _ => rfl
    | ok x =>
      simp only [Bind.bind, Except.bind]
      cases ClassLoop.resume (ClassRoute.controls im.cls).right 49 50
        (EscapeRoute.inspect im policy false b (sourceSpan input (i + a.spelling.length + 1) k)) <;> rfl

theorem member_temporaries (im : EscapeRoute.Image mir) (policy : Policy) (input : String) (first : Bool)
    (i k : Nat) (tok : ClassItem) :
    let live := (member im policy input first i k tok).temporary
    live = [] ∨ live = [left] ∨ live = [right,left] := by
  cases tok with
  | unit t =>
    unfold member
    dsimp only
    cases ClassLoop.resume (ClassRoute.controls im.cls).left 31 32
        (EscapeRoute.inspect im policy first t (sourceSpan input i k)) with
    | error e => exact Or.inl rfl
    | ok value => cases value <;> exact Or.inr (Or.inl rfl)
  | range a b =>
    unfold member
    dsimp only
    cases ClassLoop.resume (ClassRoute.controls im.cls).left 31 32
        (EscapeRoute.inspect im policy first a (sourceSpan input i (i + a.spelling.length))) with
    | error _ => exact Or.inl rfl
    | ok x =>
      cases ClassLoop.resume (ClassRoute.controls im.cls).right 49 50
        (EscapeRoute.inspect im policy false b (sourceSpan input (i + a.spelling.length + 1) k)) with
      | error _ => exact Or.inr (Or.inl rfl)
      | ok _ => exact Or.inr (Or.inr rfl)

def incomplete (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (first : Bool) (i : Nat) : Fault × List Owner :=
  let old := RustParserLeaves.Failure.mk .trailingBackslash
    (sourceSpan s.state.input i s.state.input.toList.length)
  let fault := fun j => (ClassRoute.trailing im.cls.program im.cls.cursor.program s.state j).getD
    (abortAt s.state.input j).report
  match ClassRoute.token im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls).atom
      s.state (!first) i with
  | none => (⟨old, fault i⟩,[])
  | some (a, j) =>
    match EscapeRoute.inspect im policy first a (sourceSpan s.state.input i j) with
    | .error earlier => (⟨old, earlier.output⟩,[])
    | .ok _ => (⟨old, fault (j + 1)⟩,[left])

theorem incomplete_output (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (first : Bool) (i : Nat) :
    (incomplete im policy s first i).1 = EscapeRoute.incomplete im policy s first i := by
  unfold incomplete EscapeRoute.incomplete
  dsimp only
  cases ClassRoute.token im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls).atom
      s.state (!first) i with
  | none => rfl
  | some found =>
    rcases found with ⟨tok,j⟩
    dsimp only
    cases EscapeRoute.inspect im policy first tok (sourceSpan s.state.input i j) <;> rfl

theorem incomplete_temporaries (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (first : Bool) (i : Nat) :
    (incomplete im policy s first i).2 = [] ∨ (incomplete im policy s first i).2 = [left] := by
  unfold incomplete
  dsimp only
  cases ClassRoute.token im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls).atom
      s.state (!first) i with
  | none => exact Or.inl rfl
  | some found =>
    rcases found with ⟨tok,j⟩
    dsimp only
    cases EscapeRoute.inspect im policy first tok (sourceSpan s.state.input i j) with
    | error _ => exact Or.inl rfl
    | ok _ => exact Or.inr rfl

def walk (p : Program) (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (start : Nat) : Nat → Bool → Nat → Nat → Run ClassWalk
  | 0, _, i, _ => ⟨.error (ParserSites.bad .unterminatedClass
      (sourceSpan s.state.input start i) "unterminated character class"),[]⟩
  | n + 1, seen, i, count =>
    let prog := im.cls.program
    let cursor := im.cls.cursor.program
    let cfg := ClassRoute.controls im.cls
    if prog.headPeek = 15 then
      match ClassLoop.head cfg seen (ClassRoute.peek cursor s.state i) with
      | 17 => rejectClass p s.state.input i count [] (ParserSites.bad .unterminatedClass
          (sourceSpan s.state.input start i) "unterminated character class")
      | 19 =>
        match ClassRoute.take cursor s.state i with
        | some (_, next) =>
          if prog.closeBump = 20 then ⟨.ok ⟨[],next⟩,[]⟩ else ⟨.error (abortAt s.state.input i),[]⟩
        | none => ⟨.error (abortAt s.state.input i),[]⟩
      | 27 =>
        match ClassRoute.item prog cursor cfg s.state seen i with
        | none =>
          let (fault,temps) := incomplete im policy s (!seen) i
          rejectClass p s.state.input i count temps fault
        | some (tok,k) =>
          let called := member im policy s.state.input (!seen) i k tok
          match called.output with
          | .error hit => rejectClass p s.state.input i count called.temporary
              ⟨⟨hit.why,sourceSpan s.state.input i k⟩,hit.output⟩
          | .ok value =>
            match commit p tok count with
            | none => ⟨.error (abortAt s.state.input i),[]⟩
            | some events => Run.prepend events ((walk p im policy s start n true k (count + 1)).map fun tail =>
                (⟨(tok,value) :: tail.entries,tail.stop⟩ : ClassWalk))
      | _ => ⟨.error (abortAt s.state.input i),[]⟩
    else ⟨.error (abortAt s.state.input i),[]⟩

theorem walk_output (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (start fuel : Nat) (seen : Bool) (i count : Nat) :
    (walk canonical im policy s start fuel seen i count).output = EscapeRoute.walk im policy s start fuel seen i := by
  induction fuel generalizing seen i count with
  | zero => rfl
  | succ n ih =>
    rw [walk, EscapeRoute.walk]
    dsimp only
    by_cases head : im.cls.program.headPeek = 15
    · simp only [head, ite_true]
      generalize ClassLoop.head (ClassRoute.controls im.cls) seen (ClassRoute.peek im.cls.cursor.program s.state i) = edge
      by_cases eof : edge = 17
      · subst edge
        rfl
      by_cases close : edge = 19
      · subst edge
        cases ClassRoute.take im.cls.cursor.program s.state i with
        | none => rfl
        | some step =>
          rcases step with ⟨_, next⟩
          by_cases good : im.cls.program.closeBump = 20 <;> simp only [good, ite_true, ite_false]
      by_cases item : edge = 27
      · subst edge
        cases ClassRoute.item im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state seen i with
        | none =>
          dsimp only
          rcases incomplete_temporaries im policy s (!seen) i with temps | temps <;>
            rw [temps, incomplete_output] <;> rfl
        | some token =>
          rcases token with ⟨tok,k⟩
          simp only [← member_output im policy s.state.input (!seen) i k tok]
          cases (member im policy s.state.input (!seen) i k tok).output with
          | error hit =>
            rcases member_temporaries im policy s.state.input (!seen) i k tok with temps | temps | temps <;>
              rw [temps] <;> rfl
          | ok value =>
            cases tok with
            | unit a => simp only [commit_unit, Run.prepend_output, Run.map, ih]
            | range a b => simp only [commit_range, Run.prepend_output, Run.map, ih]
      · split <;> split <;> first | contradiction | rfl
    · simp only [head, ite_false]

def entries (p : Program) (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) : Run (Bool × ClassWalk) :=
  match ClassRoute.negate im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state i with
  | none => ⟨.error (abortAt s.state.input i),[]⟩
  | some (invert,index) => (walk p im policy s i (s.state.input.toList.length + 1) false index 0).map
      fun scanned => (invert,scanned)

theorem entries_output (im : EscapeRoute.Image mir) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    (entries canonical im policy s i).output = EscapeRoute.entries im policy s i := by
  unfold entries EscapeRoute.entries
  cases ClassRoute.negate im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state i with
  | none => rfl
  | some pair =>
    rcases pair with ⟨invert,index⟩
    simp only [Run.map,walk_output, Bind.bind,Except.bind]
    cases EscapeRoute.walk im policy s i (s.state.input.toList.length + 1) false index <;> rfl

structure Image (mir : String) where
  base : CharsetMatch.Image mir
  program : Program
  checked : decode mir = some program

def ranges (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Run (List Interval × Nat) :=
  let r := entries im.program im.base.norm.classes.sh.esc policy s i
  Run.prepend r.events (match r.output with
  | .error fault => ⟨.error fault,[]⟩
  | .ok (invert,scanned) =>
    match CharsetMatch.finish im.base a policy invert scanned with
    | some (.ok result) =>
      let dropped := releaseChain im.program 76 75 [accumulator scanned.entries.length]
      (returning s.state.input i (.ok (result,scanned.stop)) dropped).prepend
        [⟨.transfer,23,⟨.classPublished,1⟩⟩]
    | _ => ⟨.error (abortAt s.state.input i),[]⟩)

theorem ranges_output (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    (ranges im a policy s i).output = CharsetMatch.ranges im.base a policy s i := by
  unfold ranges CharsetMatch.ranges
  dsimp only
  rw [(decode_exact im.checked).2.1]
  simp only [Run.prepend_output,entries_output]
  cases EscapeRoute.entries im.base.norm.classes.sh.esc policy s i with
  | error => rfl
  | ok pair =>
    rcases pair with ⟨invert,scanned⟩
    dsimp only
    cases CharsetMatch.finish im.base a policy invert scanned with
    | none => rfl
    | some out => cases out <;> rfl

def classNode (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) : Run Parsed :=
  let r := ranges im a policy s i
  ⟨MatchRelB2MirClassRefine.decodeClass policy s.state.input i r.output
    ((ranges_output im a policy s i).trans
      ((CharsetMatch.ranges_exact im.base a policy s i).trans
        ((ClassMatch.ranges_exact im.base.norm a policy s i).trans
          ((ClassCompilation.ranges_exact im.base.norm.classes a policy s i).trans
            ((ShorthandRoute.ranges_exact im.base.norm.classes.sh a policy s i).trans
              ((EscapeRoute.ranges_exact im.base.norm.classes.sh.esc a policy s i).trans
                ((ClassRoute.ranges_exact im.base.norm.classes.sh.esc.cls a policy s i).trans
                  ((ClassEscape.ranges_exact im.base.norm.classes.sh.esc.cls.cursor.lexical.parser a policy
                    s.state.input i).trans (MatchRelB2MirEndpoint.class_result_exact a policy s.state.input i))))))))),
    r.events⟩

theorem class_node_output (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) : (classNode im a policy s i).output = CharsetMatch.classNode im.base a policy s i := by
  simp only [classNode,CharsetMatch.classNode,MatchRelB2MirClassRefine.decode_class_exact]

theorem charset_leaf_output (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (alt : Nat → Run Parsed) (i : Nat) :
    (RecursiveCleanup.leafWith RecursiveCleanup.canonical im.norm.classes.sh.esc.cls.cursor s.state
      (CharsetMatch.atom im a policy s) alt i).output =
      CharsetMatch.atom im a policy s (fun j => (alt j).output) i := by
  have same : CharsetMatch.atom im a policy s = ShorthandRoute.atom im.norm.classes.sh a policy s := by
    funext fn
    rw [CharsetMatch.atom_exact, ClassMatch.atom_exact, ClassCompilation.atom_exact]
  rw [same]
  exact RecursiveCleanup.leaf_output im.norm.classes.sh a policy s alt i

def atom (rec : RecursiveCleanup.Program) (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (alt : Nat → Run Parsed) (i : Nat) : Run Parsed :=
  let cur := im.base.norm.classes.sh.esc.cls.cursor
  let atom := cur.lexical.parser.base.atom
  let fallback := RecursiveCleanup.leafWith rec cur s.state (CharsetMatch.atom im.base a policy s) alt i
  match CursorRoute.bump cur.program {s.state with pos := i} with
  | some ⟨some e, _, _⟩ =>
    if Parser.branchTarget atom.initial "0" = some 5 ∧ atom.select.target e.character = 16 then
      classNode im a policy s i
    else fallback
  | _ => fallback

theorem atom_output (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (alt : Nat → Run Parsed) (i : Nat) :
    (atom RecursiveCleanup.canonical im a policy s alt i).output =
      CharsetMatch.atom im.base a policy s (fun j => (alt j).output) i := by
  unfold atom
  dsimp only
  split
  · rename_i e next blocks read
    split
    · rename_i chosen
      rw [class_node_output,CharsetMatch.atom,read]
      simp only [chosen.1, ite_true, CharsetMatch.dispatch, chosen.2]
    · exact charset_leaf_output im.base a policy s alt i
  · exact charset_leaf_output im.base a policy s alt i

def grammar (p : RecursiveCleanup.Program) (im : Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) : Run Parsed :=
  (RecursiveCleanup.layerWith p im.base.norm.classes.sh.esc.cls.cursor policy s.state
    (CharsetMatch.layer im.base a policy s 0) (atom p im a policy s)
    (6 * (s.state.input.toList.length + 1))).alt s.state.pos

theorem grammar_output (p : RecursiveCleanup.Program) (bound : p = RecursiveCleanup.canonical)
    (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    RecursiveCleanup.recursiveOutput (grammar p im a policy s).output = CharsetMatch.recurse im.base a policy s := by
  subst p
  unfold grammar CharsetMatch.recurse
  rw [(RecursiveCleanup.layer_with_output RecursiveCleanup.canonical rfl _ _ _
    (CharsetMatch.layer im.base a policy s) (CharsetMatch.atom im.base a policy s)
    (atom RecursiveCleanup.canonical im a policy s) (atom_output im a policy s) (fun _ => rfl) _).2.2.2]
  cases (CharsetMatch.layer im.base a policy s _).alt s.state.pos <;> rfl

end RegexRel.SourceMatch.Trust.ClassCleanup
