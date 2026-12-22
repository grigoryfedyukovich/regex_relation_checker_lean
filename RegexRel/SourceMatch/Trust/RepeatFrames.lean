module

public import RegexRel.SourceMatch.Trust.AtomFrames

/-! Repeat control for unquantified literals and a final unterminated
`{2`. The atom result supplies the base, the cursor supplies the successor
edge, and only an actual brace error creates the residual in register 30. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RepeatFrames

open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirEndpoint (Address)
open MatchRelG3Lift (publicError)
open MatchRelB2MirWire (nativeError)
open ParserFrames (Image)
open ParserReleases (Program Value Returned close identityResidual)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)
open RustParserStream (sourceSpan byteWidth current_offset_exact byte_width_exact)

variable {mir : String}

abbrev literal := AtomFrames.literal

/-- The index is that of the last scalar of the literal prefix. -/
def malformed (input : String) (i : Nat) : ParserSites.Fault :=
  ParserSites.delim input (i+1) (i+3) false

def plainEvents (i : Nat) (look : Option Char) : List ParserFrames.Event :=
  [⟨.atom,i,69,[]⟩,⟨.repeat,i,if look.isSome then 9 else 8,[]⟩]

def badEvents (i : Nat) : List ParserFrames.Event :=
  [⟨.atom,i,69,[]⟩,⟨.repeat,i,23,[(60,2)]⟩]

/-- bb0 starts with no _2. The Continue arm moves the payload via _7,
sets _88 and installs _2 at bb4. The Break arm bypasses bb4. -/
def transfer (atom : Except FrontendError Parsed) :
    List (Nat × Value) × List (Nat × Bool) :=
  match atom with
  | .error e => ([(3,.broken e)],[(88,false)])
  | .ok base => ([(2,.tree base)],[(88,true)])

def finish (program : Program) (i : Nat) (child : Returned) (pc : Nat)
    (extra : List (Nat × Value)) : Option (Except FrontendError Parsed × List ParserFrames.Event) := do
  let (live,flags) := transfer child.output
  let out ← close program identityResidual .repeat pc (live ++ extra) flags
  return (out.output,[⟨.atom,i,69,child.drops⟩,⟨.repeat,i,pc,out.drops⟩])

/-- Stop at an unavailable edge rather than falling back to a second
parser. The brace handler obtains its failure before entering bb23. -/
def after (program : Program) (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (child : Returned) : Option (Except FrontendError Parsed × List ParserFrames.Event) := do
  let number := im.base.number
  let grammar := number.grammar
  match child.output with
  | .error _ => finish program i child grammar.atom.one []
  | .ok base =>
    guard (grammar.atom.zero == 4)
    let cursor := im.base.charset.norm.classes.sh.esc.cls.cursor
    let pc := Repetition.dispatch grammar (CursorRoute.nextChar cursor.program s.state base.next)
    match pc with
    | 8 | 9 => finish program i child pc []
    | 10 =>
      let .error fault ← NumberClosure.braces number p s.state.input base.next | none
      let error ← FaultReturn.beforeDefault im.faults fault
      finish program i child grammar.braced.one [(30,.broken error)]
    | _ => none

def run (program : Program) (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) : Option (Except FrontendError Parsed × List ParserFrames.Event) := do
  let child ← AtomFrames.run program im.base.charset.norm.classes.sh.esc.cls.cursor p s i
  after program im p s i child

theorem tail_length (input : String) (i : Nat) (tail : input.toList.drop (i+1) = ['{','2']) :
    input.toList.length = i+3 := by
  have h := congrArg List.length tail
  simp only [List.length_drop,List.length_cons,List.length_nil] at h
  omega

theorem open_brace (input : String) (i : Nat) (tail : input.toList.drop (i+1) = ['{','2']) :
    nextChar input (i+1) = some '{' := by
  rw [nextChar,RustParserStream.peek_exact,← List.head?_drop,tail]
  rfl

/-- The digit callback advances exactly once. A bound on maxRepeat is
unnecessary because the delimiter failure precedes the policy check. -/
theorem read_two (number : NumberClosure.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (tail : s.state.input.toList.drop (i+1) = ['{','2']) (bound : 2 ≤ p.wordMax) :
    NumberClosure.number number p s.state.input (i+2) = some (.ok (some 2,i+3)) := by
  have digit : RustParserNumber.digit '2' = some 2 := rfl
  have rest : s.state.input.toList.drop (i+1+1) = ['2'] := by
    rw [← List.drop_drop,tail]
    rfl
  have arithmetic : Repetition.arithmetic Repetition.decimal p.wordMax 0 2 = some 2 := by
    simp [Repetition.arithmetic,bound]
  have scan : Repetition.scan Repetition.decimal p.wordMax (i+2) 0
      (s.state.input.toList.drop (i+2)) = .ok (i+3,2) := by
    rw [rest]
    simp only [Repetition.scan,digit,arithmetic]
    rfl
  rw [NumberClosure.number_exact number p _ _ s.width,Repetition.number]
  rw [show Repetition.decimal.initial = 0 from rfl,scan]
  simp

theorem braces_bad (number : NumberClosure.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (tail : s.state.input.toList.drop (i+1) = ['{','2']) (bound : 2 ≤ p.wordMax) :
    NumberClosure.braces number p s.state.input (i+1) = some (.error (malformed s.state.input i)) := by
  have eof : nextChar s.state.input (i+3) = none := by
    rw [nextChar,(RustParserStream.end_of_input _ _).mpr (tail_length _ _ tail).le]
    rfl
  have checked := (Repetition.decode_iff.mp number.grammarChecked).2.1
  simp only [NumberClosure.braces,read_two number p s i tail bound,checked,
    show Repetition.canonical.brace.minimum = ⟨6,7⟩ from rfl,
    show Repetition.canonical.brace.present = ⟨10,11⟩ from rfl,
    Repetition.resumed_pair,Bind.bind,Option.bind_some,NumberClosure.continueWith,eof]
  rfl

/-- Two ASCII bytes are appended even when the admitted prefix uses
wide scalars. The report points to the opening brace through EOF. -/
theorem byte_span (input : String) (i : Nat) (tail : input.toList.drop (i+1) = ['{','2']) :
    sourceSpan input (i+1) (i+3) = ⟨input.utf8ByteSize - 2, input.utf8ByteSize⟩ := by
  have endPos := (RustParserStream.bump_refuses_end input (i+3) (tail_length _ _ tail).le).2
  have start := congrArg byteWidth (List.take_append_drop (i+1) input.toList)
  rw [MatchCLI.width_append,tail,show byteWidth ['{','2'] = 2 from rfl,← current_offset_exact,
    byte_width_exact,String.ofList_toList] at start
  rw [sourceSpan,endPos,← start,Nat.add_sub_cancel]

theorem diagnostic (im : Image mir) (input : String) (i : Nat)
    (tail : input.toList.drop (i+1) = ['{','2']) :
    let loc := MatchCLI.place ⟨input.utf8ByteSize - 2,input.utf8ByteSize⟩
    let fault := malformed input i
    FaultReturn.hintSite fault.report = none ∧
    publicError (nativeError fault) = ⟨.syntax,"unterminated repetition",loc,none⟩ ∧
    Parser.defaulted im.faults.parser (publicError (nativeError fault)) =
      some ⟨.syntax,"unterminated repetition",loc,some MatchCLI.fallback⟩ := by
  have h := AtomFrames.diagnostic im.faults input (i+1) (i+3) (tail_length input i tail)
  dsimp only [malformed] at h ⊢
  rw [byte_span input i tail,FaultReturn.run,FaultReturn.before_default_exact] at h
  exact ⟨h.2.1,Option.some.inj h.2.2.1,h.2.2.2⟩

theorem look_edge (x : Char) (ordinary : RegexSourceLanguage.ordinary x = true) :
    Repetition.dispatch Repetition.canonical (some x) = 9 := by
  have h := MatchRelB2MirFullParser.ordinary_nonmember x ordinary
  apply Repetition.dispatch_other x <;> intro same <;> subst x <;> exact h (by simp)

private theorem quant_plain (p : Policy) (input : String) (i : Nat)
    (look : ∀ x, nextChar input (i+1) = some x → RegexSourceLanguage.ordinary x = true) :
    Repetition.quant Repetition.canonical p input (i+1) = .ok none := by
  rw [Repetition.quant]
  cases step : nextChar input (i+1) with
  | none => rfl
  | some x =>
    rw [look_edge x (look x step)]
    rfl

private theorem quant_bad (number : NumberClosure.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (tail : s.state.input.toList.drop (i+1) = ['{','2']) (bound : 2 ≤ p.wordMax) :
    Repetition.quant Repetition.canonical p s.state.input (i+1) = .error (malformed s.state.input i) := by
  have checked := (Repetition.decode_iff.mp number.grammarChecked).2.1
  have q := NumberClosure.quant_exact number p s.state.input (i+1) s.width
  rw [NumberClosure.quant,checked,open_brace _ _ tail,braces_bad number p s i tail bound] at q
  exact Option.some.inj q.symm

theorem run_plain (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (c : Char)
    (read : nextChar s.state.input i = some c)
    (ordinary : RegexSourceLanguage.ordinary c = true)
    (accepts : RegexSourceLanguage.acceptsChar p c = true)
    (look : ∀ x, nextChar s.state.input (i+1) = some x → RegexSourceLanguage.ordinary x = true) :
    run ParserReleases.canonical im p s i =
      some (.ok (literal s.state.input i c), plainEvents i (nextChar s.state.input (i+1))) := by
  let cursor := im.base.charset.norm.classes.sh.esc.cls.cursor
  have checked := (Repetition.decode_iff.mp im.base.number.grammarChecked).2.1
  rw [run,AtomFrames.run_literal cursor p s i c read ordinary accepts]
  simp only [Bind.bind,Option.bind_some,after,checked,literal,AtomFrames.literal,
    CursorRoute.character_exact im.base.charset.norm.classes.sh.esc.cls.cursor s.state s.entries]
  cases step : nextChar s.state.input (i+1) with
  | none => rfl
  | some x =>
    rw [look_edge x (look x step)]
    rfl

theorem run_bad (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (c : Char)
    (read : nextChar s.state.input i = some c)
    (ordinary : RegexSourceLanguage.ordinary c = true)
    (accepts : RegexSourceLanguage.acceptsChar p c = true)
    (tail : s.state.input.toList.drop (i+1) = ['{','2']) (bound : 2 ≤ p.wordMax) :
    run ParserReleases.canonical im p s i =
      some (.error (publicError (nativeError (malformed s.state.input i))), badEvents i) := by
  let cursor := im.base.charset.norm.classes.sh.esc.cls.cursor
  have checked := (Repetition.decode_iff.mp im.base.number.grammarChecked).2.1
  rw [run,AtomFrames.run_literal cursor p s i c read ordinary accepts]
  simp only [Bind.bind,Option.bind_some,after,checked,AtomFrames.literal,
    CursorRoute.character_exact im.base.charset.norm.classes.sh.esc.cls.cursor s.state s.entries,
    open_brace _ _ tail,
    braces_bad im.base.number p s i tail bound,FaultReturn.before_default_exact]
  rfl

theorem project_plain (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (c : Char)
    (read : nextChar s.state.input i = some c)
    (ordinary : RegexSourceLanguage.ordinary c = true)
    (accepts : RegexSourceLanguage.acceptsChar p c = true)
    (look : ∀ x, nextChar s.state.input (i+1) = some x → RegexSourceLanguage.ordinary x = true)
    (a : Address) (fuel : Nat) :
    NumberClosure.afterAtom im.base.number p s.state.input i
      ((RepeatParser.layer im.base a p s (fuel+1)).leaf i) = some (.ok (literal s.state.input i c)) := by
  rw [AtomFrames.project_literal im.base p s i c read ordinary accepts a fuel,
    NumberClosure.after_atom_exact _ _ _ _ _ s.width]
  have checked := (Repetition.decode_iff.mp im.base.number.grammarChecked).2.1
  rw [checked,Repetition.afterAtom]
  change some (Repetition.run Repetition.canonical p s.state.input (literal s.state.input i c)) = _
  rw [Repetition.run,show (literal s.state.input i c).next = i+1 from rfl,
    quant_plain p s.state.input i look]
  rfl

theorem project_bad (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (c : Char)
    (read : nextChar s.state.input i = some c)
    (ordinary : RegexSourceLanguage.ordinary c = true)
    (accepts : RegexSourceLanguage.acceptsChar p c = true)
    (tail : s.state.input.toList.drop (i+1) = ['{','2']) (bound : 2 ≤ p.wordMax)
    (a : Address) (fuel : Nat) :
    NumberClosure.afterAtom im.base.number p s.state.input i
      ((RepeatParser.layer im.base a p s (fuel+1)).leaf i) =
        some (.error (malformed s.state.input i)) := by
  have checked := (Repetition.decode_iff.mp im.base.number.grammarChecked).2.1
  rw [AtomFrames.project_literal im.base p s i c read ordinary accepts a fuel,
    NumberClosure.after_atom_exact _ _ _ _ _ s.width,checked,Repetition.afterAtom]
  change some (Repetition.run Repetition.canonical p s.state.input (literal s.state.input i c)) = _
  rw [Repetition.run,show (literal s.state.input i c).next = i+1 from rfl,
    quant_bad im.base.number p s i tail bound]
  rfl

private theorem cleanup_atom (cl : ClassCleanup.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i : Nat) (c : Char) (read : nextChar s.state.input i = some c)
    (ordinary : RegexSourceLanguage.ordinary c = true)
    (accepts : RegexSourceLanguage.acceptsChar p c = true)
    (a : Address) (alt : Nat → RecursiveCleanup.Run Parsed) :
    ClassCleanup.atom RecursiveCleanup.canonical cl a p s alt i =
      ⟨.ok (literal s.state.input i c),[]⟩ := by
  obtain ⟨e,seen,rfl⟩ := Option.map_eq_some_iff.mp (show
    (RustParserStream.peek s.state.input i).map RustParserStream.Entry.character = some c from read)
  have target := AtomFrames.ordinary_target cl.base.norm.classes.sh.esc.cls.cursor e.character ordinary
  have bump := CursorRoute.bump_exact cl.base.norm.classes.sh.esc.cls.cursor s.state s.entries s.width i
  rw [seen] at bump
  have result := AtomFrames.unconditional_leaf cl.base p s i e.character read ordinary accepts a
    (fun j => (alt j).output)
  simp only [ClassCleanup.atom,RecursiveCleanup.leafWith,bump,target,result,
    show (9 : Nat) ≠ 16 by decide,show (9 : Nat) ≠ 17 by decide,and_false,ite_false]

theorem cleanup_plain (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (c : Char)
    (read : nextChar s.state.input i = some c)
    (ordinary : RegexSourceLanguage.ordinary c = true)
    (accepts : RegexSourceLanguage.acceptsChar p c = true)
    (look : ∀ x, nextChar s.state.input (i+1) = some x → RegexSourceLanguage.ordinary x = true)
    (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (a : Address) (alt : Nat → RecursiveCleanup.Run Parsed) :
    RecursiveCleanup.repeatValue RecursiveCleanup.canonical
        cl.base.norm.classes.sh.esc.cls.cursor.lexical.parser.base.quant p s.state.input i
        (ClassCleanup.atom RecursiveCleanup.canonical cl a p s alt i) =
      ⟨.ok (literal s.state.input i c),
        [⟨.transfer, if (nextChar s.state.input (i+1)).isNone then 8 else 9,⟨.repeatAtom,1⟩⟩]⟩ := by
  have checked := (Repetition.decode_iff.mp
    im.base.charset.norm.classes.sh.esc.cls.cursor.lexical.parser.base.repeated).2.1
  rw [same] at checked
  rw [cleanup_atom cl p s i c read ordinary accepts a alt,checked]
  simp only [RecursiveCleanup.repeatValue,show Repetition.canonical.atom = ⟨4,5⟩ from rfl,
    Repetition.resumed_pair,show (literal s.state.input i c).next = i+1 from rfl,
    quant_plain p s.state.input i look]
  rfl

theorem cleanup_bad (im : Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (c : Char)
    (read : nextChar s.state.input i = some c)
    (ordinary : RegexSourceLanguage.ordinary c = true)
    (accepts : RegexSourceLanguage.acceptsChar p c = true)
    (tail : s.state.input.toList.drop (i+1) = ['{','2']) (bound : 2 ≤ p.wordMax)
    (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (a : Address) (alt : Nat → RecursiveCleanup.Run Parsed) :
    RecursiveCleanup.repeatValue RecursiveCleanup.canonical
        cl.base.norm.classes.sh.esc.cls.cursor.lexical.parser.base.quant p s.state.input i
        (ClassCleanup.atom RecursiveCleanup.canonical cl a p s alt i) =
      ⟨.error (malformed s.state.input i),[⟨.drop,60,⟨.repeatAtom,1⟩⟩]⟩ := by
  have checked := (Repetition.decode_iff.mp
    im.base.charset.norm.classes.sh.esc.cls.cursor.lexical.parser.base.repeated).2.1
  rw [same] at checked
  rw [cleanup_atom cl p s i c read ordinary accepts a alt,checked]
  simp only [RecursiveCleanup.repeatValue,show Repetition.canonical.atom = ⟨4,5⟩ from rfl,
    Repetition.resumed_pair,show (literal s.state.input i c).next = i+1 from rfl,
    quant_bad im.base.number p s i tail bound]
  rfl

end RegexRel.SourceMatch.Trust.RepeatFrames
