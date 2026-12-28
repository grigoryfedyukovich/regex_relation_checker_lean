module

public import RegexRel.SourceMatch.Trust.NativeMemberUse14

/-! One checked capture for the class parser and the publication
continuations. The call rows and both final branches are indexed into
the very image used to construct the paid parser, including the
configuration loads and the checked span calculation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassPinned14

open NativeClassReplay14 (Caller Ready)
open NativeClassEnd14 (ReturnedClass view)
open NativeClassReserve14 (quick)
open NativeClassOutcome14 (Reached)
open NativeClassSurvivors14 (Restored)
open NativeClassScan14 (InputCell)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open MirBorrow14 (Ref read)
open MirPaid14 (Meter Exec)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)

def dispatch : List (Nat × String) :=
  [(57524,"        _14 = copy (((_16 as Some).0: (usize, char)).0: usize);"),
   (57525,"        _15 = copy (((_16 as Some).0: (usize, char)).1: char);"),
   (57526,"        _19 = Eq(copy _15, const ']');"),
   (57527,"        switchInt(move _19) -> [0: bb27, otherwise: bb18];"),
   (57536,"        _20 = copy _10;"),
   (57537,"        switchInt(move _20) -> [0: bb27, otherwise: bb19];"),
   (57541,"        _21 = Parser::<'_>::bump(copy _1) -> [return: bb20, unwind unreachable];"),
   (57545,"        _23 = copy _3;"),
   (57546,"        switchInt(move _23) -> [0: bb22, otherwise: bb21];"),
   (57551,"        _96 = no_retag copy ((*_1).3: &config::Config);"),
   (57552,"        _25 = copy ((*_96).0: config::Alphabet);"),
   (57558,"        _97 = no_retag copy ((*_1).3: &config::Config);"),
   (57559,"        _27 = copy ((*_97).0: config::Alphabet);")]

def rows : List (Nat × String) :=
  dispatch ++ NativeClassAbort14.rows ++ NativeClassReturn14.rows ++
    NativeAlphabetReturn14.rows false ++ NativeAlphabetReturn14.rows true ++
    NativeSetCall14.sites.map (fun call => (call.line,call.render))

def checked (image : List String) : Bool :=
  rows.all fun row => image[row.1-1]? == some row.2

def lines (im : NativeClassReplay14.Image raw manifest) :=
  im.native.member.cleanup.update.calls.raw.capture.image.splitOn "\n"

structure Image (raw : ByteArray) (manifest : String) where
  parser : NativeClassReplay14.Image raw manifest
  loaded : NativeClassReplay14.load raw manifest = some parser
  confirmed : checked (lines parser) = true

def load (raw : ByteArray) (manifest : String) : Option (Image raw manifest) :=
  match h : NativeClassReplay14.load raw manifest with
  | none => none
  | some parser =>
    if ok : checked (lines parser) = true then some ⟨parser,h,ok⟩ else none

theorem bound (im : Image raw manifest) :
    ∀ row, ∀ (_mem : row ∈ rows), (lines im.parser)[row.1-1]? = some row.2 := by
  intro row mem
  exact eq_of_beq (List.all_eq_true.mp im.confirmed row mem)

theorem mismatch (image : List String) {row : Nat × String} (mem : row ∈ rows)
    (changed : image[row.1-1]? ≠ some row.2) : checked image = false := by
  cases ok : checked image with
  | false => rfl
  | true => exact False.elim (changed (eq_of_beq (List.all_eq_true.mp ok row mem)))

theorem rejects (raw : ByteArray) (manifest : String)
    {parser : NativeClassReplay14.Image raw manifest} {row : Nat × String}
    (first : NativeClassReplay14.load raw manifest = some parser)
    (mem : row ∈ rows) (changed : (lines parser)[row.1-1]? ≠ some row.2) :
    load raw manifest = none := by
  cases loaded : load raw manifest with
  | none => rfl
  | some im =>
    have eq := Option.some.inj (first.symm.trans im.loaded)
    subst parser
    exact False.elim (changed (bound im row mem))

variable (im : Image raw manifest) (m : Meter) (a : Address) (r : Ref) (start owner : Nat)
  (cell : InputCell) (c : Caller) (s : Cursor Policy)

def run : Exec ReturnedClass := NativeClassParser14.run im.parser m a r start owner cell c

theorem checked_execution (ready : Ready c) (slots : NativeClassTail14.vacant c)
    (live : read cell r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) (position : s.pos = start+1)
    (space : quick c.limit (s.input.toList.length+1) < 2^63) :
    (∀ row, ∀ (_mem : row ∈ rows), (lines im.parser)[row.1-1]? = some row.2) ∧
    MirPaid14.bind (run im m a r start owner cell c) view =
      NativeClassParser14.reference im.parser m a r start owner cell s.config.alphabet ∧
    ∀ result, (run im m a r start owner cell c).output = .ok (some result) →
      Reached im.parser m a r start owner c s.input s.config.alphabet result ∧ Restored c result := by
  refine ⟨bound im,NativeClassParser14.trace im.parser m a r start owner cell c s ready slots
    live exclusive related width position space,?_⟩
  intro result ran
  have h := NativeClassOutcome14.reached im.parser m a r start owner cell c s ready slots
    live exclusive related width position space ran
  exact ⟨h,NativeClassSurvivors14.restores im.parser a r start owner m c ready h⟩

end RegexRel.SourceMatch.Trust.NativeClassPinned14
