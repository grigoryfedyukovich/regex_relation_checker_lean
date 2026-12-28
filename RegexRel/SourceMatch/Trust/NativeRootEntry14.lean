module

public import RegexRel.SourceMatch.Trust.NativeConcatFramePinned14
public import RegexRel.SourceMatch.Trust.MirPaidEntry14

/-! The inner parser constructs and exclusively borrows its receiver.
The first alternation activation stores the offset and the paid Box seed
before calling the first concat. Concat's own prefix reads that same
receiver at the first actual loop branch. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRootEntry14

open NativeFrame14 (Stack Region Cell enter init splice argumentCells setCell fetch)
open NativeParserFrame14 (VacantAbove RegionEnd altSlots)
open NativeParserStore14 (Physical)
open NativeRepeatReturn14 (Value copyable)
open NativeConcatFrame14 (EntryState)
open MirPaid14 (Meter Exec newCut)
open MirPaidEntry14 (Entered ready seedCut)
open MirClassCursor14 (inspected)
open RegexSourceLanguage (Policy)
open ParserSites (Fault)
open MirBorrow14 (Ref read)
open MirCursor14 (initial)
open RustParserStream (peek currentOffset)

def rows : List (Nat × String) :=
  [(53732,"fn parse_inner(_1: &str, _2: &Config) -> Result<Expr, FrontendError> {"),
   (53733,"    debug pattern => _1;"),
   (53734,"    debug config => _2;"),
   (53735,"    let mut _0: std::result::Result<ast::Expr, parser::FrontendError>;"),
   (53736,"    let mut _3: parser::Parser<'_>;"),
   (53737,"    let mut _5: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, ast::Expr>;"),
   (53738,"    let mut _6: std::result::Result<ast::Expr, parser::FrontendError>;"),
   (53739,"    let mut _7: &mut parser::Parser<'_>;"),
   (53807,"    bb0: {"),
   (53808,"        _3 = Parser::<'_>::new(copy _1, copy _2) -> [return: bb1, unwind unreachable];"),
   (53809,"    }"),
   (53811,"    bb1: {"),
   (53812,"        _7 = &mut _3;"),
   (53813,"        _6 = Parser::<'_>::parse_alt(move _7) -> [return: bb2, unwind unreachable];"),
   (53814,"    }"),
   (53936,"fn parser::<impl at src/parser.rs:84:1: 84:20>::new(_1: &str, _2: &Config) -> Parser<'_> {"),
   (53943,"    bb0: {"),
   (53944,"        _4 = core::str::<impl str>::char_indices(copy _1) -> [return: bb1, unwind unreachable];"),
   (53945,"    }"),
   (53947,"    bb1: {"),
   (53948,"        _3 = <CharIndices<'_> as Iterator>::collect::<Vec<(usize, char)>>(move _4) -> [return: bb2, unwind unreachable];"),
   (53949,"    }"),
   (53951,"    bb2: {"),
   (53952,"        _0 = Parser::<'_> { input: copy _1, chars: move _3, pos: const 0_usize, config: copy _2 };"),
   (53953,"        return;"),
   (53954,"    }"),
   (53955,"}"),
   (53957,"fn parser::<impl at src/parser.rs:84:1: 84:20>::peek(_1: &Parser<'_>) -> std::option::Option<(usize, char)> {"),
   (53965,"    bb0: {"),
   (53966,"        _4 = &((*_1).1: std::vec::Vec<(usize, char)>);"),
   (53967,"        _3 = <Vec<(usize, char)> as Deref>::deref(move _4) -> [return: bb1, unwind unreachable];"),
   (53968,"    }"),
   (53970,"    bb1: {"),
   (53971,"        _5 = copy ((*_1).2: usize);"),
   (53972,"        _2 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _3, move _5) -> [return: bb2, unwind unreachable];"),
   (53973,"    }"),
   (53975,"    bb2: {"),
   (53976,"        _0 = std::option::Option::<&(usize, char)>::copied(move _2) -> [return: bb3, unwind unreachable];"),
   (53977,"    }"),
   (53979,"    bb3: {"),
   (53980,"        return;"),
   (53981,"    }"),
   (53982,"}"),
   (54060,"fn parser::<impl at src/parser.rs:84:1: 84:20>::current_offset(_1: &Parser<'_>) -> usize {"),
   (54068,"    bb0: {"),
   (54069,"        _3 = Parser::<'_>::peek(copy _1) -> [return: bb1, unwind unreachable];"),
   (54070,"    }"),
   (54072,"    bb1: {"),
   (54073,"        _2 = std::option::Option::<(usize, char)>::map::<usize, {closure@src/parser.rs:112:18: 112:31}>(move _3, const ZeroSized: {closure@src/parser.rs:112:18: 112:31}) -> [return: bb2, unwind unreachable];"),
   (54074,"    }"),
   (54076,"    bb2: {"),
   (54077,"        _5 = no_retag copy ((*_1).0: &str);"),
   (54078,"        _4 = core::str::<impl str>::len(copy _5) -> [return: bb3, unwind unreachable];"),
   (54079,"    }"),
   (54081,"    bb3: {"),
   (54082,"        _0 = std::option::Option::<usize>::unwrap_or(move _2, move _4) -> [return: bb4, unwind unreachable];"),
   (54083,"    }"),
   (54085,"    bb4: {"),
   (54086,"        return;"),
   (54087,"    }"),
   (54088,"}"),
   (54090,"fn parser::<impl at src/parser.rs:84:1: 84:20>::current_offset::{closure#0}(_1: {closure@src/parser.rs:112:18: 112:31}, _2: (usize, char)) -> usize {"),
   (54091,"    let mut _0: usize;"),
   (54092,"    scope 1 {"),
   (54093,"        debug offset => _0;"),
   (54094,"    }"),
   (54096,"    bb0: {"),
   (54097,"        _0 = copy (_2.0: usize);"),
   (54098,"        return;"),
   (54099,"    }"),
   (54102,"fn parser::<impl at src/parser.rs:84:1: 84:20>::parse_alt(_1: &mut Parser<'_>) -> Result<Expr, FrontendError> {"),
   (54103,"    debug self => _1;"),
   (54104,"    let mut _0: std::result::Result<ast::Expr, parser::FrontendError>;"),
   (54105,"    let _2: usize;"),
   (54106,"    let mut _3: &parser::Parser<'_>;"),
   (54107,"    let mut _5: std::boxed::Box<std::mem::MaybeUninit<[ast::Expr; 1]>>;"),
   (54108,"    let mut _6: std::boxed::Box<std::mem::MaybeUninit<[ast::Expr; 1]>>;"),
   (54109,"    let mut _7: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, ast::Expr>;"),
   (54110,"    let mut _8: std::result::Result<ast::Expr, parser::FrontendError>;"),
   (54111,"    let mut _9: isize;"),
   (54112,"    let mut _12: bool;"),
   (54113,"    let mut _13: std::option::Option<(usize, char)>;"),
   (54114,"    let mut _14: &parser::Parser<'_>;"),
   (54115,"    let mut _15: isize;"),
   (54116,"    let _16: std::option::Option<(usize, char)>;"),
   (54117,"    let _17: ();"),
   (54118,"    let mut _18: &mut std::vec::Vec<ast::Expr>;"),
   (54119,"    let mut _19: std::ops::ControlFlow<std::result::Result<!, parser::FrontendError>, ast::Expr>;"),
   (54120,"    let mut _20: std::result::Result<ast::Expr, parser::FrontendError>;"),
   (54121,"    let mut _21: isize;"),
   (54122,"    let mut _25: std::option::Option<usize>;"),
   (54123,"    let mut _26: std::option::Option<&ast::Expr>;"),
   (54124,"    let _27: &[ast::Expr];"),
   (54125,"    let mut _28: &std::vec::Vec<ast::Expr>;"),
   (54126,"    let mut _29: bool;"),
   (54127,"    let mut _30: usize;"),
   (54128,"    let mut _31: &std::vec::Vec<ast::Expr>;"),
   (54129,"    let mut _32: ast::Expr;"),
   (54130,"    let mut _33: std::option::Option<ast::Expr>;"),
   (54131,"    let mut _34: &mut std::vec::Vec<ast::Expr>;"),
   (54132,"    let mut _35: &str;"),
   (54133,"    let mut _36: ast::Expr;"),
   (54134,"    let mut _37: ast::ExprKind;"),
   (54135,"    let mut _38: std::vec::Vec<ast::Expr>;"),
   (54136,"    let mut _39: ast::Span;"),
   (54137,"    let mut _40: bool;"),
   (54138,"    let mut _41: *const std::mem::MaybeUninit<[ast::Expr; 1]>;"),
   (54139,"    scope 1 {"),
   (54140,"        debug start => _2;"),
   (54141,"        let mut _4: std::vec::Vec<ast::Expr>;"),
   (54142,"        let _10: std::result::Result<!, parser::FrontendError>;"),
   (54143,"        let _11: ast::Expr;"),
   (54144,"        let mut _42: *const ();"),
   (54145,"        let mut _43: usize;"),
   (54146,"        let mut _44: usize;"),
   (54147,"        let mut _45: usize;"),
   (54148,"        let mut _46: bool;"),
   (54149,"        let mut _47: *const ();"),
   (54150,"        let mut _48: usize;"),
   (54151,"        let mut _49: bool;"),
   (54152,"        let mut _50: bool;"),
   (54153,"        let mut _51: bool;"),
   (54154,"        let mut _52: bool;"),
   (54188,"    bb0: {"),
   (54189,"        _40 = const false;"),
   (54190,"        _3 = &(*_1);"),
   (54191,"        _2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"),
   (54192,"    }"),
   (54194,"    bb1: {"),
   (54195,"        _6 = Box::<[Expr; 1]>::new_uninit() -> [return: bb2, unwind unreachable];"),
   (54196,"    }"),
   (54198,"    bb2: {"),
   (54199,"        _8 = Parser::<'_>::parse_concat(copy _1) -> [return: bb3, unwind unreachable];"),
   (54200,"    }"),
   (54202,"    bb3: {"),
   (54203,"        _7 = <Result<Expr, FrontendError> as Try>::branch(move _8) -> [return: bb4, unwind unreachable];"),
   (54204,"    }")]

def checked (lines : List String) : Bool :=
  rows.all fun e => lines[e.1-1]? == some e.2

structure Image (raw : ByteArray) (manifest : String) where
  concat : NativeConcatFramePinned14.Image raw manifest
  bound : checked (NativeParserSite14.lines concat.parser.atom) = true

def bindConcat (concat : NativeConcatFramePinned14.Image raw manifest) : Option (Image raw manifest) :=
  if h : checked (NativeParserSite14.lines concat.parser.atom) then some ⟨concat,h⟩ else none

def load (raw : ByteArray) (manifest : String) : Option (Image raw manifest) :=
  (NativeConcatFramePinned14.load raw manifest).bind bindConcat

theorem captures (im : Image raw manifest) {e : Nat × String} (seen : e ∈ rows) :
    (NativeParserSite14.lines im.concat.parser.atom)[e.1-1]? = some e.2 :=
  eq_of_beq (List.all_eq_true.mp im.bound e seen)

theorem rejects {lines : List String} {e : Nat × String} (seen : e ∈ rows)
    (changed : lines[e.1-1]? ≠ some e.2) : checked lines = false :=
  Bool.eq_false_iff.mpr fun h => changed (eq_of_beq (List.all_eq_true.mp h e seen))

def frame (base : Nat) : Region := NativeParserFrame14.altFrame base 0
def concatBase (base : Nat) : Nat := RegionEnd (frame base)
def Room (base cap : Nat) : Prop := NativeConcatFrame14.Room (concatBase base) cap

def blank : Physical := fun _ => .vacant

def saved (base : Nat) (entered : Entered) : Physical :=
  let s := splice (frame base) blank (argumentCells [.self entered.receiver])
  let s := setCell s (base+40) (.initialized (.flag false))
  let s := setCell s (base+3) .moved
  let s := setCell s (base+2) (.initialized (.word entered.startByte))
  setCell s (base+6) (.initialized (.word entered.reservation.owner))

/-- The seed word is paired with the live uninitialized Box reservation
in Entered. The pre-concat stack still belongs to the caller at bb2. -/
structure Prepared where
  entered : Entered
  preConcat : Physical
  concat : EntryState

def activate (cap base : Nat) (root : Entered) : Option Physical := do
  let f := frame base
  guard (f.within cap)
  let s ← enter f blank [.self root.receiver]
  let s ← init cap f s 40 (.flag false)
  let s ← init cap f s 3 (.shared root.receiver)
  let (_,s) ← fetch cap f copyable s (.move 3)
  let s ← init cap f s 2 (.word root.startByte)
  guard (root.reservation.live && root.reservation.payload.isNone)
  init cap f s 6 (.word root.reservation.owner)

def prepare (cap base : Nat) (root : Entered) : Option Prepared := do
  let pre ← activate cap base root
  let (.self r,pre) ← fetch cap (frame base) copyable pre (.copy 1) | none
  let next ← NativeConcatFrame14.prepare cap (concatBase base) pre r root.cell (root.reservation.owner+1)
  return ⟨root,pre,next⟩

def Image.run (_im : Image raw manifest) (m : Meter) (cap base : Nat) (p : Policy) (input : String) :
    Exec Prepared :=
  MirPaidEntry14.begin m 0 p input fun root => MirPaid14.lift (prepare cap base root)

theorem room_iff {base cap : Nat} : Room base cap ↔ base+372 ≤ cap := by
  change base+53+36+89+94+100 ≤ cap ↔ _
  omega

theorem frame_fits {base cap : Nat} (room : Room base cap) : (frame base).within cap := by
  change base+53 ≤ cap
  have bound := room_iff.mp room
  omega

theorem saved_fresh (base cap : Nat) (root : Entered) : VacantAbove (concatBase base) cap (saved base root) := by
  intro q above _
  have bound : base+53 ≤ q := above
  have off : ¬ (frame base).contains q := by
    change ¬ (base ≤ q ∧ q < base+53)
    omega
  have unchanged (j : Nat) (inside : j < 53) : q ≠ base+j := by omega
  simp [saved,setCell,unchanged 40 (by decide),unchanged 3 (by decide),unchanged 2 (by decide),
    unchanged 6 (by decide),NativeFrame14.splice_outside off,blank]

theorem saved_receiver (base : Nat) (root : Entered) :
    saved base root (base+1) = .initialized (.self root.receiver) := by
  have initial : splice (frame base) blank (argumentCells [.self root.receiver]) (base+1) =
      .initialized (.self root.receiver) := NativeFrame14.splice_inside (by change 1 < 53; decide)
  simp [saved,setCell,initial]

theorem saved_cells (base : Nat) (root : Entered) :
    saved base root (base+2) = .initialized (.word root.startByte) ∧
    saved base root (base+3) = .moved ∧
    saved base root (base+6) = .initialized (.word root.reservation.owner) ∧
    saved base root (base+40) = .initialized (.flag false) ∧ saved base root (base+8) = .vacant := by
  have open8 : splice (frame base) blank (argumentCells [.self root.receiver]) (base+8) = .vacant :=
    NativeFrame14.splice_inside (by change 8 < 53; decide)
  simp [saved,setCell,open8]

theorem activate_exact {cap base : Nat} {root : Entered} (room : Room base cap)
    (seedLive : root.reservation.live = true) (seedEmpty : root.reservation.payload = none) :
    activate cap base root = some (saved base root) := by
  have fits := frame_fits room
  have entered := NativeParserFrame14.enter_vacant (r := frame base) (s := blank)
    (vs := [(.self root.receiver : Value Ref Fault)]) fits (fun _ _ _ => rfl) (by change 1 < 53; decide)
  let s : Physical := splice (frame base) blank (argumentCells [.self root.receiver])
  have inside (j : Nat) (lt : j < 53) : (frame base).locate cap j = some (base+j) :=
    NativeFrame14.locate_of_within fits lt
  have openSlot (j : Nat) (lt : j < 53) (other : j ≠ 1) : s (base+j) = .vacant := by
    change splice (frame base) blank (argumentCells [(.self root.receiver : Value Ref Fault)]) ((frame base).base+j) = _
    rw [NativeFrame14.splice_inside (r := frame base) lt]
    cases j with
    | zero => rfl
    | succ j =>
      have ne : j ≠ 0 := by omega
      simp [argumentCells,ne]
  have overwrite (t : Physical) (v : Value Ref Fault) :
      setCell (setCell t (base+3) (.initialized v)) (base+3) .moved = setCell t (base+3) .moved := by
    funext q
    by_cases eq : q = base+3 <;> simp [setCell,eq]
  change enter (frame base) blank [.self root.receiver] = some s at entered
  have exactRun : activate cap base root = some
      (setCell (setCell (setCell (setCell s (base+40) (.initialized (.flag false))) (base+3) .moved)
        (base+2) (.initialized (.word root.startByte))) (base+6) (.initialized (.word root.reservation.owner))) := by
    simp [activate,fits,entered,init,fetch,inside 40 (by decide),inside 3 (by decide),inside 2 (by decide),
      inside 6 (by decide),setCell,openSlot 40 (by decide) (by decide),openSlot 3 (by decide) (by decide),
      openSlot 2 (by decide) (by decide),openSlot 6 (by decide) (by decide),Cell.value,seedLive,seedEmpty,
      overwrite]
  exact exactRun

theorem concat_push {base cap : Nat} (room : Room base cap) (root : Entered) :
    NativeParserFrame14.push cap (frame base) (NativeConcatFrame14.frame (concatBase base)) copyable
      (saved base root) [1] =
    some (splice (NativeConcatFrame14.frame (concatBase base)) (saved base root)
      (argumentCells [.self root.receiver])) := by
  have fit := frame_fits room
  refine NativeParserFrame14.push_exact fit (NativeConcatFrame14.frame_fits room) rfl
    (saved_fresh base cap root) (by change 1 < 36; decide) ?_
  simp [NativeFrame14.collect,NativeParserFrame14.fetch_copy_exact (copyable := copyable) fit
    (show 1 < 53 by decide) (saved_receiver base root) rfl]

def expected (base : Nat) (p : Policy) (input : String) : Prepared :=
  let root := ready 0 p input
  let pre := saved base root
  let next := peek input 0
  ⟨root,pre,⟨NativeConcatFrame14.saved (concatBase base) pre root.receiver 2 (currentOffset input 0) next,
    inspected (inspected root.cell),root.receiver,⟨2,[]⟩,NativeConcatFrame14.target next⟩⟩

theorem prepare_exact {base cap : Nat} (room : Room base cap) (p : Policy) (input : String) :
    prepare cap base (ready 0 p input) = some (expected base p input) := by
  let root := ready 0 p input
  have started := activate_exact (root := root) room rfl rfl
  have copied := NativeParserFrame14.fetch_copy_exact (copyable := copyable) (frame_fits room)
    (show 1 < 53 by decide) (saved_receiver base root) rfl
  have invoked := NativeConcatFrame14.prepare_exact (owner := 2) room (saved_fresh base cap root)
    (MirPaidEntry14.ready_live 0 p input) rfl rfl
  rw [prepare,started]
  simp only [Bind.bind, Option.bind_some]
  rw [copied]
  simp only [Option.bind_some]
  change (NativeConcatFrame14.prepare cap (concatBase base) (saved base root) root.receiver root.cell 2).bind
    (fun next => some (⟨root,saved base root,next⟩ : Prepared)) = _
  rw [invoked]
  rfl

theorem cursor_denial (im : Image raw manifest) (m : Meter) (cap base : Nat) (p : Policy) (input : String)
    (short : m.limits .cursorCollect < input.toList.length) :
    im.run m cap base p input = ⟨[],.error ⟨newCut input,.cursor :: m.parents⟩⟩ :=
  MirPaidEntry14.cursor_denial m 0 p input _ short

theorem seed_denial (im : Image raw manifest) (m : Meter) (cap base : Nat) (p : Policy) (input : String)
    (fits : input.toList.length ≤ m.limits .cursorCollect) (short : m.limits .alternateSeed = 0) :
    im.run m cap base p input = ⟨[newCut input],.error ⟨seedCut,.alternate :: m.parents⟩⟩ :=
  MirPaidEntry14.seed_denial m 0 p input _ fits short

theorem run_exact (im : Image raw manifest) (m : Meter) {cap base : Nat} (room : Room base cap)
    (p : Policy) (input : String) (fits : input.toList.length ≤ m.limits .cursorCollect)
    (funded : 1 ≤ m.limits .alternateSeed) :
    im.run m cap base p input =
      (MirPaid14.pure (expected base p input)).prepend [newCut input,seedCut] := by
  rw [Image.run,MirPaidEntry14.entered _ _ _ _ _ fits funded,prepare_exact room]
  rfl


theorem offset_zero (p : Policy) (input : String) : currentOffset input 0 = 0 := by
  let initialCell := MirBorrow14.fresh 0 (initial input p)
  let r := MirBorrow14.handle initialCell .exclusive
  have exactRead := MirSequence14.offset_exact (MirBorrow14.push initialCell .exclusive) r
    (initial input p) (MirBorrow14.read_new initialCell .exclusive) rfl rfl
  have start := MirPaidEntry14.offset_at_start 0 p input
  change MirSequence14.offset (MirBorrow14.push initialCell .exclusive) r = _ at start
  rw [exactRead] at start
  exact congrArg MirSequence14.Offset.byte (Option.some.inj start)

theorem concat_offset (base : Nat) (p : Policy) (input : String) :
    (expected base p input).concat.stack (concatBase base+2) = .initialized (.word 0) := by
  simp only [expected,offset_zero p input]
  cases h : peek input 0 with
  | none => simp [NativeConcatFrame14.saved,NativeConcatFrame14.put,setCell]
  | some e =>
    by_cases ends : e.character = ')' ∨ e.character = '|' <;>
      simp [NativeConcatFrame14.saved,ends,NativeConcatFrame14.put,setCell]

theorem receiver_live (base : Nat) (p : Policy) (input : String) :
    let o := expected base p input
    o.concat.receiver = o.entered.receiver ∧
    read o.concat.cell o.concat.receiver = some (initial input p) ∧
    o.concat.receiver.loan.kind = .exclusive ∧ MirCursorModel14.Related (initial input p) := by
  exact ⟨rfl,MirPaidEntry14.ready_live 0 p input,rfl,MirCursorModel14.initial_related input p⟩

theorem repeat_fresh {base cap : Nat} (p : Policy) (input : String) :
    VacantAbove (NativeConcatFrame14.childBase (concatBase base)) cap (expected base p input).concat.stack :=
  NativeConcatFrame14.saved_fresh (saved_fresh base cap (ready 0 p input))

theorem repeat_entry {base cap : Nat} (room : Room base cap) (p : Policy) (input : String)
    (called : (expected base p input).concat.block = 9) :
    let prep := (expected base p input).concat
    let f := NativeConcatFrame14.frame (concatBase base)
    let b := NativeConcatFrame14.childBase (concatBase base)
    NativeConcatFrame14.Ready (concatBase base) prep.stack prep.parts ∧
      NativeParserFrame14.push cap f (NativeParserFrame14.repeatFrame b) copyable prep.stack [1] =
        some (NativeParserStack14.repeatIn b prep.stack prep.receiver) := by
  exact ⟨NativeConcatFrame14.saved_ready called,
    NativeConcatFrame14.saved_repeat_entry room (saved_fresh base cap (ready 0 p input))⟩

theorem branch (base : Nat) (p : Policy) (input : String) :
    let out := expected base p input
    out.concat.block =
      (match peek input 0 with
      | none => 16
      | some e => if e.character = ')' ∨ e.character = '|' then 16 else 9) := by rfl


theorem seed_link (base : Nat) (p : Policy) (input : String) :
    let o := expected base p input
    o.entered.reservation = MirPaid14.vacantSeed 1 ∧
      o.preConcat (base+6) = .initialized (.word o.entered.reservation.owner) ∧
      o.concat.stack (base+6) = o.preConcat (base+6) := by
  let root := ready 0 p input
  have outside : ¬ (NativeConcatFrame14.frame (concatBase base)).contains (base+6) := by
    change ¬ (base+53 ≤ base+6 ∧ base+6 < base+53+36)
    omega
  exact ⟨rfl,(saved_cells base root).2.2.1,
    NativeConcatFrame14.saved_outside (concatBase base) (saved base root) root.receiver 2
      (currentOffset input 0) (peek input 0) _ outside⟩

theorem stopped (base : Nat) (p : Policy) (input : String)
    (done : (expected base p input).concat.block = 16) :
    (expected base p input).concat.stack (concatBase base+11) = .vacant := by
  let b := concatBase base
  let root := ready 0 p input
  have openSlot : splice (NativeConcatFrame14.frame b) (saved base root)
      (argumentCells [.self root.receiver]) (b+11) = .vacant :=
    NativeFrame14.splice_inside (by change 11 < 36; decide)
  change NativeConcatFrame14.target (peek input 0) = 16 at done
  change NativeConcatFrame14.saved b (saved base root) root.receiver 2 (currentOffset input 0)
    (peek input 0) (b+11) = .vacant
  cases seen : peek input 0 with
  | none => simp [NativeConcatFrame14.saved,NativeConcatFrame14.put,setCell,openSlot]
  | some e =>
    have ends : e.character = ')' ∨ e.character = '|' := by
      by_contra h
      simp [seen,NativeConcatFrame14.target,h] at done
    simp [NativeConcatFrame14.saved,NativeConcatFrame14.put,setCell,openSlot,ends]

end RegexRel.SourceMatch.Trust.NativeRootEntry14
