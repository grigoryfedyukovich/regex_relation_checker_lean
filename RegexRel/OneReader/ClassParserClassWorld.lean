import RegexRel.OneReader.ClassParserAtomWorld
import RegexRel.OneReader.Union
import RegexRel.OneReader.CharsetViews
import RegexRel.OneReader.FrontendErrors
import RegexRel.OneReader.EscapeLiteralConstructors
import RegexRel.MatchCLI

/-! The complete class loop calls the exact linked cursor, atom, charset
and constructor bodies. Formatting is the pinned E3 debug template;
ordinary owner destruction is explicit and logged. Unsupported service
names and malformed arguments have no result. -/
namespace RegexRel.OneReader.ClassParser
open RustCharsetPrimitives (u32Max)
open RustCharsetNormalize (Bounded)
open RustParserStream
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def decodeInterval : Val → Option Interval
  | .node "Interval" [.nat lo,.nat hi] => some ⟨lo,hi⟩
  | _ => none

def decodeCharset : Val → Option (List Interval)
  | .node "CharSet" [.node "slice" vs] => vs.mapM decodeInterval
  | _ => none

def decodeMode : Val → Option Alphabet
  | .node "Ascii" [] => some .ascii
  | .node "Unicode" [] => some .unicode
  | _ => none

theorem decodeCharset_exact (xs : List Interval) : decodeCharset (CharSets.charset xs) = some xs := by
  simp only [decodeCharset,CharSets.charset,CharSets.vector]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [CharSets.interval,decodeInterval,List.mapM_cons,ih]

theorem decodeMode_exact (mode : Alphabet) : decodeMode (ScalarIntervals.tag mode) = some mode := by
  cases mode <;> rfl

def invokeUnion (img : Array String) (a b : Val) : Option Val := do
  Union.runChecked img blank (←decodeCharset a) (←decodeCharset b)

def invokeComplement (img : Array String) (a mode : Val) : Option Val := do
  let (result,.released,_,none) ← CharsetViews.runChecked .complement img blank
    (←decodeCharset a) (←decodeMode mode) | none
  return result

def invokeClipped (img : Array String) (fuel : Nat) (a mode : Val) : Option Val := do
  let (result,.released,_,none) ← CharsetViews.runChecked .clipped img blank
    (←decodeCharset a) (←decodeMode mode) fuel | none
  return result

theorem union_exact {img : Array String} (checked : Union.check img = true)
    (a b : List Interval) (fits : a.length+b.length < 2^64) :
    invokeUnion img (CharSets.charset a) (CharSets.charset b) =
      some (CharSets.charset (RustCharsetUnion.union u32Max a b)) := by
  simp [invokeUnion,decodeCharset_exact,Union.exact img blank a b checked fits]

theorem complement_exact {img : Array String} (checked : CharsetViews.check .complement img = true)
    (a : List Interval) (mode : Alphabet) (valid : Bounded u32Max a) :
    invokeComplement img (CharSets.charset a) (ScalarIntervals.tag mode) =
      some (CharSets.charset (RustCharsetAlphabet.complement mode a)) := by
  simp [invokeComplement,decodeCharset_exact,decodeMode_exact,
    CharsetViews.complement_exact img blank a mode checked valid]

theorem clipped_exact {img : Array String} (checked : CharsetViews.check .clipped img = true)
    (a : List Interval) (mode : Alphabet) (valid : a.length < 2^64) :
    ∃ n, ∀ extra, invokeClipped img (n+extra) (CharSets.charset a) (ScalarIntervals.tag mode) =
      some (CharSets.charset (RustCharsetAlphabet.clipped mode a)) := by
  obtain ⟨n,all⟩ := CharsetViews.clipped_exact img blank a mode checked valid
  refine ⟨n,fun extra => ?_⟩
  simp [invokeClipped,decodeCharset_exact,decodeMode_exact,all extra]

def nestedDrops (s : Store) (r : Val) (start : Nat) (seen : Bool) (nested : Val) : Option Store := do
  let .node "DropLog" prior := s dropSlot | none
  let .node "DropLog" entries := nested | none
  return s.set dropSlot (.node "DropLog" (prior ++ [.node "ClassAtomFrame" [r,.nat start,.bool seen,.node "DropLog" entries]]))

def invokeAtom (img : Array String) (d : AtomDeps) (s : Store) (r : Val) (start : Nat) (seen : Bool) :
    Option (Val × Store) := do
  let owner ← readRef s r
  let (v,next,log) ← runAtomAudit img d owner (s configSlot) start seen
  let t ← putRef s r next
  return (v,←nestedDrops t r start seen log)

def reversedTemplate : String := "b\"\\x19reversed character range \\xc0\\x01-\\xc0\\x00"

def classWorld (img : Array String) (d : AtomDeps) (clipFuel : Nat) : World := ⟨tags,fun _ => none,fun name args s =>
  match name,args with
  | "Parser::<'_>::peek",[r] => do return (←invokePeek img (←readRef s r),s)
  | "Parser::<'_>::bump",[r] => transfer s r (invokeBump img)
  | "Parser::<'_>::peek_n",[r,.nat n] => do
    return (←runLookahead img (←readRef s r) n,s)
  | "Parser::<'_>::parse_class_atom",[r,.nat start,.bool seen] => invokeAtom img d s r start seen
  | "<Result<ClassAtom, FrontendError> as Try>::branch",[v] => (tryBranch v).map (·,s)
  | "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual",[v] =>
    (residual v).map (·,s)
  | "std::option::Option::<(usize, char)>::expect",[.node "Some" [v],.str "hyphen"] =>
    some (v,s)
  | "core::str::<impl str>::len",[.str input] => some (.nat input.utf8ByteSize,s)
  | "Span::new",[.nat lo,.nat hi] => (invokeSpan img lo hi).map (·,s)
  | "Span::join",[l,r] => (runSpanJoin img l r).map (·,s)
  | "Expr::new",[kind,sp] => (invokeExpr img kind sp).map (·,s)
  | "CharSet::empty",[] => (CharSets.runEmpty img blank).map (·,s)
  | "CharSet::from_interval",[.char a,.char b] =>
    (EscapeLiteral.ConstructorWorld.runFromInterval img a b).map (·,s)
  | "CharSet::union",[l,r] => do
    return (←invokeUnion img (←readRef s l) (←readRef s r),s)
  | "CharSet::complement",[r,mode] => do return (←invokeComplement img (←readRef s r) mode,s)
  | "CharSet::clipped",[r,mode] => do return (←invokeClipped img clipFuel (←readRef s r) mode,s)
  | "FrontendError::syntax::<&str>",[.str msg,sp]
  | "FrontendError::syntax::<std::string::String>",[.str msg,sp] =>
    (FrontendErrors.syntaxError img msg sp).map (·,s)
  | "FrontendError::unsupported::<&str>",[.str msg,sp] =>
    (FrontendErrors.unsupported img msg sp).map (·,s)
  | "core::fmt::rt::Argument::<'_>::new_debug::<char>",[r] => do
    let .char c ← readRef s r | none
    return (.node "debug" [.char c],s)
  | "Arguments::<'_>::new::<31, 2>",[.str bytes,r] => do
    guard (bytes == reversedTemplate)
    let .node "[]" [.node "debug" [.char a],.node "debug" [.char b]] ← readRef s r | none
    return (.node "FmtArgs" [.str (MatchCLI.reversed a b)],s)
  | "format",[.node "FmtArgs" [.str msg]]
  | "must_use::<std::string::String>",[.str msg] => some (.str msg,s)
  | "@drop",[r,v] => retire s r v
  | _,_ => none⟩

@[simp] theorem classTags (img : Array String) (d : AtomDeps) (fuel : Nat) (tag : String) :
    (classWorld img d fuel).tagNumber tag = tags tag := rfl

@[simp] theorem classPeekCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (r : Val) :
    (classWorld img d fuel).call "Parser::<'_>::peek" [r] s =
      (do return (←invokePeek img (←readRef s r),s)) := rfl

@[simp] theorem classBumpCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (r : Val) :
    (classWorld img d fuel).call "Parser::<'_>::bump" [r] s = transfer s r (invokeBump img) := rfl

@[simp] theorem classLookaheadCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (r : Val) (n : Nat) :
    (classWorld img d fuel).call "Parser::<'_>::peek_n" [r,.nat n] s =
      (do return (←runLookahead img (←readRef s r) n,s)) := rfl

@[simp] theorem classAtomCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (r : Val) (start : Nat) (seen : Bool) :
    (classWorld img d fuel).call "Parser::<'_>::parse_class_atom" [r,.nat start,.bool seen] s = invokeAtom img d s r start seen := rfl

@[simp] theorem classBranch (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (v : Val) :
    (classWorld img d fuel).call "<Result<ClassAtom, FrontendError> as Try>::branch" [v] s = (tryBranch v).map (·,s) := rfl

@[simp] theorem classResidual (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (v : Val) :
    (classWorld img d fuel).call "<Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual" [v] s =
      (residual v).map (·,s) := rfl

@[simp] theorem classExpect (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (v : Val) :
    (classWorld img d fuel).call "std::option::Option::<(usize, char)>::expect" [.node "Some" [v],.str "hyphen"] s = some (v,s) := rfl

@[simp] theorem classLength (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (input : String) :
    (classWorld img d fuel).call "core::str::<impl str>::len" [.str input] s = some (.nat input.utf8ByteSize,s) := rfl

@[simp] theorem classSpanCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (lo hi : Nat) :
    (classWorld img d fuel).call "Span::new" [.nat lo,.nat hi] s = (invokeSpan img lo hi).map (·,s) := rfl

@[simp] theorem classSpanJoinCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (l r : Val) :
    (classWorld img d fuel).call "Span::join" [l,r] s = (runSpanJoin img l r).map (·,s) := rfl

@[simp] theorem classExprCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (kind sp : Val) :
    (classWorld img d fuel).call "Expr::new" [kind,sp] s = (invokeExpr img kind sp).map (·,s) := rfl

@[simp] theorem classEmptyCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) :
    (classWorld img d fuel).call "CharSet::empty" [] s = (CharSets.runEmpty img blank).map (·,s) := rfl

@[simp] theorem classIntervalCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (a b : Char) :
    (classWorld img d fuel).call "CharSet::from_interval" [.char a,.char b] s =
      (EscapeLiteral.ConstructorWorld.runFromInterval img a b).map (·,s) := rfl

@[simp] theorem classUnionCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (l r : Val) :
    (classWorld img d fuel).call "CharSet::union" [l,r] s =
      (do return (←invokeUnion img (←readRef s l) (←readRef s r),s)) := rfl

@[simp] theorem classComplementCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (r mode : Val) :
    (classWorld img d fuel).call "CharSet::complement" [r,mode] s =
      (do return (←invokeComplement img (←readRef s r) mode,s)) := rfl

@[simp] theorem classClippedCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (r mode : Val) :
    (classWorld img d fuel).call "CharSet::clipped" [r,mode] s =
      (do return (←invokeClipped img fuel (←readRef s r) mode,s)) := rfl

@[simp] theorem classSyntaxCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (msg : String) (sp : Val) :
    (classWorld img d fuel).call "FrontendError::syntax::<&str>" [.str msg,sp] s = (FrontendErrors.syntaxError img msg sp).map (·,s) := rfl

@[simp] theorem classSyntaxStringCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (msg : String) (sp : Val) :
    (classWorld img d fuel).call "FrontendError::syntax::<std::string::String>" [.str msg,sp] s = (FrontendErrors.syntaxError img msg sp).map (·,s) := rfl

@[simp] theorem classUnsupportedCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (msg : String) (sp : Val) :
    (classWorld img d fuel).call "FrontendError::unsupported::<&str>" [.str msg,sp] s = (FrontendErrors.unsupported img msg sp).map (·,s) := rfl

@[simp] theorem classDebugCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (r : Val) :
    (classWorld img d fuel).call "core::fmt::rt::Argument::<'_>::new_debug::<char>" [r] s =
      (do
        let .char c ← readRef s r | none
        return (.node "debug" [.char c],s)) := rfl

@[simp] theorem classFormatCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (msg : String) :
    (classWorld img d fuel).call "format" [.node "FmtArgs" [.str msg]] s = some (.str msg,s) := rfl

@[simp] theorem classMustUseCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (msg : String) :
    (classWorld img d fuel).call "must_use::<std::string::String>" [.str msg] s = some (.str msg,s) := rfl

@[simp] theorem classDropCall (img : Array String) (d : AtomDeps) (fuel : Nat) (s : Store) (r v : Val) :
    (classWorld img d fuel).call "@drop" [r,v] s = retire s r v := rfl

def classFrame (owner cfg : Val) (start : Nat) : Store :=
  (((blank.set ownerSlot owner).set configSlot cfg).set dropSlot dropLogStart).set 1 parserRef |>.set 2 (.nat start)

def runClassAudit (img : Array String) (d : AtomDeps) (clipFuel fuel : Nat)
    (owner cfg : Val) (start : Nat) : Option (Val × Val × Val) :=
  if !classCheck img then none else
    (run (classWorld img d clipFuel) classCode fuel 0 (classFrame owner cfg start)).map
      fun t => (t 0,t ownerSlot,t dropSlot)

def runClass (img : Array String) (d : AtomDeps) (clipFuel fuel : Nat) (owner cfg : Val) (start : Nat) :
    Option (Val × Val) :=
  (runClassAudit img d clipFuel fuel owner cfg start).map fun (v,o,_) => (v,o)

end RegexRel.OneReader.ClassParser
