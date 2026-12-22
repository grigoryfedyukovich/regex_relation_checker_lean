module

public import RegexRel.SourceMatch.Trust.VectorFrames

/-! Recover the earlier cleanup events from the ordered sequence of
interpreted returns. The counter records bb13 pushes. In particular, a
failed repeat is never counted in the vector released by concat bb15.
Use the projection on event streams produced by the flat interpreter. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.FrameHistory

open VectorFrames (Admitted suffix pieces children concatEvent altEvent history
  head_drop drop_step admitted_lookahead literal_decision eof_decision seqAnswer)
open RustParserRecursive (nextChar Parsed Sequence)
open RecursiveCleanup (Run canonical)
open RepeatFrames (malformed plainEvents badEvents)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy ordinary acceptsChar)

variable {mir : String}

/-- A repeat return at bb8 or bb9 is followed by the successful push.
A base dropped at bb60 never reaches the vector. -/
def pushed (count : Nat) (e : ParserFrames.Event) : Nat :=
  match e.routine, e.pc with
  | .repeat, 8 | .repeat, 9 => count + 1
  | _, _ => count

def localEvents (count : Nat) (e : ParserFrames.Event) : List RecursiveCleanup.Event :=
  match e.routine, e.pc, e.drops with
  | .repeat, 8, [] | .repeat, 9, [] => [⟨.transfer,e.pc,⟨.repeatAtom,1⟩⟩]
  | .repeat, 23, [(60,2)] => [⟨.drop,60,⟨.repeatAtom,1⟩⟩]
  | .concat, 14, [(15,4)] => [⟨.drop,15,⟨.catItems,count⟩⟩]
  | .concat, 26, [(35,4)] => [⟨.drop,35,⟨.catItems,0⟩⟩]
  | .concat, 28, [(35,4)] => [⟨.pop,23,⟨.catItems,1⟩⟩,⟨.drop,35,⟨.catItems,0⟩⟩]
  | .concat, 30, [] => [⟨.transfer,22,⟨.catItems,count⟩⟩]
  | .alternate, 7, [(8,6)] => [⟨.drop,8,⟨.altSeed,0⟩⟩]
  | .alternate, 31, [(39,4)] =>
    [⟨.transfer,41,⟨.altSeed,1⟩⟩,⟨.pop,29,⟨.altItems,1⟩⟩,⟨.drop,39,⟨.altItems,0⟩⟩]
  | _, _, _ => []

def projectFrom : Nat → List ParserFrames.Event → List RecursiveCleanup.Event
  | _, [] => []
  | count, e :: es => localEvents count e ++ projectFrom (pushed count e) es

def project (nested : List ParserFrames.Event) : List RecursiveCleanup.Event := projectFrom 0 nested

private theorem project_plain (count i : Nat) (look : Option Char) (es : List ParserFrames.Event) :
    projectFrom count (plainEvents i look ++ es) =
      ⟨.transfer,if look.isNone then 8 else 9,⟨.repeatAtom,1⟩⟩ :: projectFrom (count + 1) es := by
  cases look <;> rfl

private theorem project_alt (count i : Nat) (es : List ParserFrames.Event) (bad : Bool) :
    projectFrom count (es ++ [altEvent i bad]) =
      projectFrom count es ++ localEvents 0 (altEvent i bad) := by
  induction es generalizing count with
  | nil => cases bad <;> rfl
  | cons e es ih =>
    rw [List.cons_append, projectFrom, projectFrom, ih, List.append_assoc]

private theorem malformed_suffix (input : String) (cs : List Char) (live : cs ≠ [])
    (count i call : Nat) :
    (projectFrom count (children input i cs true ++
      [concatEvent call 0 true, altEvent call true])).drop (cs.length - 1) =
      [⟨.drop,60,⟨.repeatAtom,1⟩⟩, ⟨.drop,15,⟨.catItems,count + (cs.length - 1)⟩⟩,
        ⟨.drop,8,⟨.altSeed,0⟩⟩] := by
  induction cs generalizing count i with
  | nil => contradiction
  | cons c rest ih =>
    cases rest with
    | nil => rfl
    | cons d ds =>
      rw [children, ite_eq_right (fun h => List.cons_ne_nil d ds h.2), List.append_assoc, project_plain]
      simp only [List.length_cons, Nat.add_sub_cancel, List.drop_succ_cons]
      simpa only [List.length_cons, Nat.add_sub_cancel, Nat.add_assoc, Nat.add_comm 1 ds.length]
        using ih (by simp) (count + 1) (i + 1)

/-- The successful repeats precede all malformed-path drops. The last base
belongs to repeat, and the concat vector owns precisely the earlier bases. -/
theorem malformed_releases (input : String) (i : Nat) (cs : List Char) (live : cs ≠ []) :
    (project (history input i cs true)).drop (cs.length - 1) =
      [⟨.drop,60,⟨.repeatAtom,1⟩⟩, ⟨.drop,15,⟨.catItems,cs.length - 1⟩⟩,
        ⟨.drop,8,⟨.altSeed,0⟩⟩] := by
  simpa only [project, history, concatEvent, ite_true, Nat.zero_add]
    using malformed_suffix input cs live 0 i i

def cur (cl : ClassCleanup.Image mir) := cl.base.norm.classes.sh.esc.cls.cursor

def layer (cl : ClassCleanup.Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) :=
  RecursiveCleanup.layerWith canonical (cur cl) p s.state
    (CharsetMatch.layer cl.base a p s 0) (ClassCleanup.atom canonical cl a p s)

private theorem cat_end (cl : ClassCleanup.Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (n i call count : Nat) (eof : nextChar s.state.input i = none) :
    (layer cl a p s (n + 1)).cat i count =
      ⟨.ok ⟨[],i⟩, projectFrom count [concatEvent call count false]⟩ := by
  let prev := layer cl a p s n
  change RecursiveCleanup.sequence canonical (cur cl) p s.state prev.leaf prev.cat i count = _
  unfold RecursiveCleanup.sequence
  dsimp only
  rw [(eof_decision (cur cl) s i eof).1]
  cases count with
  | zero => rfl
  | succ n => cases n <;> rfl

private theorem cat_more (im : ParserFrames.Image mir) (cl : ClassCleanup.Image mir)
    (same : im.base.charset = cl.base) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (n i count : Nat) (c : Char) (read : nextChar s.state.input i = some c)
    (plain : ordinary c = true) (accept : acceptsChar p c = true)
    (look : ∀ x, nextChar s.state.input (i + 1) = some x → ordinary x = true) :
    (layer cl a p s (n + 1 + 1)).cat i count =
      Run.prepend [⟨.transfer,if (nextChar s.state.input (i + 1)).isNone then 8 else 9,
        ⟨.repeatAtom,1⟩⟩]
        (((layer cl a p s (n + 1)).cat (i + 1) (count + 1)).map fun tail =>
          (⟨(RepeatFrames.literal s.state.input i c).expr :: tail.expressions,tail.next⟩ : Sequence)) := by
  let prev := layer cl a p s (n + 1)
  have child := RepeatFrames.cleanup_plain im p s i c read plain accept look cl same a
    (layer cl a p s n).alt
  change RecursiveCleanup.repeatValue canonical (cur cl).lexical.parser.base.quant p
      s.state.input i (prev.leaf i) = _ at child
  change RecursiveCleanup.sequence canonical (cur cl) p s.state prev.leaf prev.cat i count = _
  unfold RecursiveCleanup.sequence
  dsimp only
  rw [literal_decision (cur cl) s i c read plain, child,
    Concatenation.admitted (cur cl).lexical.parser.base.concatenated]
  rfl

private theorem cat_bad (im : ParserFrames.Image mir) (cl : ClassCleanup.Image mir)
    (same : im.base.charset = cl.base) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (n i count : Nat) (c : Char) (read : nextChar s.state.input i = some c)
    (plain : ordinary c = true) (accept : acceptsChar p c = true)
    (tail : s.state.input.toList.drop (i + 1) = ['{','2']) (fits : 2 ≤ p.wordMax) :
    (layer cl a p s (n + 1 + 1)).cat i count =
      ⟨.error (malformed s.state.input i),[⟨.drop,60,⟨.repeatAtom,1⟩⟩,
        ⟨.drop,15,⟨.catItems,count⟩⟩]⟩ := by
  let prev := layer cl a p s (n + 1)
  have child := RepeatFrames.cleanup_bad im p s i c read plain accept tail fits cl same a
    (layer cl a p s n).alt
  change RecursiveCleanup.repeatValue canonical (cur cl).lexical.parser.base.quant p
      s.state.input i (prev.leaf i) = _ at child
  change RecursiveCleanup.sequence canonical (cur cl) p s.state prev.leaf prev.cat i count = _
  unfold RecursiveCleanup.sequence
  dsimp only
  rw [literal_decision (cur cl) s i c read plain, child,
    Concatenation.admitted (cur cl).lexical.parser.base.concatenated]
  rfl

theorem concat (im : ParserFrames.Image mir) (cl : ClassCleanup.Image mir)
    (same : im.base.charset = cl.base) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (fuel i call count : Nat) (cs : List Char) (bad : Bool)
    (text : s.state.input.toList.drop i = cs ++ suffix bad) (live : bad = true → cs ≠ [])
    (ok : Admitted p cs) (fits : 2 ≤ p.wordMax) (room : cs.length + 1 ≤ fuel) :
    (layer cl a p s fuel).cat i count =
      ⟨seqAnswer s.state.input i cs bad, projectFrom count (children s.state.input i cs bad ++
        [concatEvent call (count + cs.length) bad])⟩ := by
  induction cs generalizing fuel i count with
  | nil =>
    have good : bad = false := by cases bad <;> simp_all
    subst bad
    cases fuel with
    | zero => simp at room
    | succ n =>
      have eof : nextChar s.state.input i = none := by rw [head_drop, text]; rfl
      exact cat_end cl a p s n i call count eof
  | cons c cs ih =>
    obtain ⟨plain,accept⟩ := ok c (by simp)
    have rest : Admitted p cs := fun x hx => ok x (List.mem_cons_of_mem c hx)
    have read : nextChar s.state.input i = some c := by rw [head_drop, text]; rfl
    have tail := drop_step s.state.input i c (cs ++ suffix bad) text
    simp only [List.length_cons] at room
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 + 1 := ⟨fuel - 2, by omega⟩
    by_cases last : bad = true ∧ cs = []
    · obtain ⟨rfl, rfl⟩ := last
      rw [cat_bad im cl same a p s n i count c read plain accept tail fits]
      rfl
    · have keep : bad = true → cs ≠ [] := fun b e => last ⟨b,e⟩
      have look := admitted_lookahead s.state.input (i + 1) p cs bad tail keep rest
      rw [cat_more im cl same a p s n i count c read plain accept look,
        ih (n + 1) (i + 1) (count + 1) tail keep rest (by omega)]
      have add (j : Nat) : j + 1 + cs.length = j + (cs.length + 1) := by omega
      rw [children, ite_eq_right last, List.append_assoc, project_plain, List.length_cons, add count]
      cases bad <;> simp only [Run.prepend, Run.map, seqAnswer, pieces, List.length_cons, add,
        Bool.false_eq_true, ite_false, ite_true, Except.map, List.cons_append, List.nil_append]

private theorem branch_end (cl : ClassCleanup.Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (n i : Nat) (eof : nextChar s.state.input i = none) :
    ((layer cl a p s (n + 1)).branches i 1).events =
      [⟨.pop,29,⟨.altItems,1⟩⟩,⟨.drop,39,⟨.altItems,0⟩⟩] := by
  let prev := layer cl a p s n
  change (RecursiveCleanup.branches canonical (cur cl) s.state
    (fun j => prev.cat j 0) prev.branches i 1).events = _
  unfold RecursiveCleanup.branches
  dsimp only
  rw [(eof_decision (cur cl) s i eof).2]
  rfl

theorem events (im : ParserFrames.Image mir) (cl : ClassCleanup.Image mir)
    (same : im.base.charset = cl.base) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (cs : List Char) (bad : Bool) (text : s.state.input.toList.drop s.state.pos = cs ++ suffix bad)
    (live : cs ≠ []) (ok : Admitted p cs) (fits : 2 ≤ p.wordMax) :
    project (history s.state.input s.state.pos cs bad) =
      (ClassCleanup.grammar canonical cl a p s).events := by
  have hlen := congrArg List.length text
  simp only [List.length_drop,List.length_append] at hlen
  let n := 6 * (s.state.input.toList.length + 1) - 2
  have room : cs.length + 1 ≤ n + 1 := by unfold n; omega
  have eq : 6 * (s.state.input.toList.length + 1) = n + 1 + 1 := by unfold n; omega
  let i := s.state.pos
  let prev := layer cl a p s (n + 1)
  have cat := concat im cl same a p s (n + 1) i i 0 cs bad text (fun _ => live) ok fits room
  change projectFrom 0 (children s.state.input i cs bad ++ ([concatEvent i cs.length bad] ++
      [altEvent i bad])) = _
  rw [← List.append_assoc, project_alt]
  unfold ClassCleanup.grammar
  rw [eq]
  change _ = (RecursiveCleanup.alternate canonical (cur cl) s.state (fun j => prev.cat j 0)
      prev.branches i).events
  unfold RecursiveCleanup.alternate
  dsimp only
  rw [CursorRoute.offset_exact (cur cl) s.state s.entries,
    Parser.decode_exact (cur cl).lexical.parser.base.parsed, cat, Nat.zero_add]
  cases bad with
  | true => rfl
  | false =>
    have eof : nextChar s.state.input (i + cs.length) = none := by
      rw [head_drop, ← List.drop_drop, text]
      simp [suffix]
    have stop := branch_end cl a p s n (i + cs.length) eof
    change (prev.branches (i + cs.length) 1).events = _ at stop
    simp only [seqAnswer, Bool.false_eq_true, ite_false, Run.prepend, Run.map,
      show Parser.branchTarget Parser.canonical.alternation.first "0" = some 6 from rfl,
      ite_true, stop]
    rfl

end RegexRel.SourceMatch.Trust.FrameHistory
