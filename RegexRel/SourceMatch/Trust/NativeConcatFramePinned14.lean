module

public import RegexRel.SourceMatch.Trust.NativeConcatFrame14
public import RegexRel.SourceMatch.Trust.NativeRepeatClass14

/-! The caller's entry and resumed blocks are admitted from the very
library capture used by the native repetition and atom implementations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeConcatFramePinned14

open NativeConcatFrame14 (Child Returned)
open NativeParserStore14 (Physical)
open NativeClassScan14 (InputCell)
open MirBorrow14 (Ref)

def rows : List (Nat × String) :=
  [(54473,"    bb0: {"),
   (54474,"        _35 = const false;"),
   (54475,"        _3 = &(*_1);"),
   (54476,"        _2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"),
   (54477,"    }"),
   (54479,"    bb1: {"),
   (54480,"        _4 = Vec::<Expr>::new() -> [return: bb2, unwind unreachable];"),
   (54481,"    }"),
   (54483,"    bb2: {"),
   (54484,"        _35 = const true;"),
   (54485,"        goto -> bb3;"),
   (54486,"    }"),
   (54488,"    bb3: {"),
   (54489,"        _6 = &(*_1);"),
   (54490,"        _5 = Parser::<'_>::peek(move _6) -> [return: bb4, unwind unreachable];"),
   (54491,"    }"),
   (54493,"    bb4: {"),
   (54494,"        _7 = discriminant(_5);"),
   (54495,"        switchInt(move _7) -> [1: bb5, 0: bb16, otherwise: bb12];"),
   (54496,"    }"),
   (54498,"    bb5: {"),
   (54499,"        _8 = copy (((_5 as Some).0: (usize, char)).1: char);"),
   (54500,"        switchInt(copy _8) -> [41: bb7, 124: bb7, otherwise: bb6];"),
   (54501,"    }"),
   (54503,"    bb6: {"),
   (54504,"        _9 = const false;"),
   (54505,"        goto -> bb8;"),
   (54506,"    }"),
   (54508,"    bb7: {"),
   (54509,"        _9 = const true;"),
   (54510,"        goto -> bb8;"),
   (54511,"    }"),
   (54513,"    bb8: {"),
   (54514,"        switchInt(move _9) -> [0: bb9, otherwise: bb16];"),
   (54515,"    }"),
   (54517,"    bb9: {"),
   (54518,"        _11 = &mut _4;"),
   (54519,"        _13 = Parser::<'_>::parse_repeat(copy _1) -> [return: bb10, unwind unreachable];"),
   (54520,"    }"),
   (54522,"    bb10: {"),
   (54523,"        _12 = <Result<Expr, FrontendError> as Try>::branch(move _13) -> [return: bb11, unwind unreachable];"),
   (54524,"    }"),
   (54526,"    bb11: {"),
   (54527,"        _14 = discriminant(_12);"),
   (54528,"        switchInt(move _14) -> [0: bb13, 1: bb14, otherwise: bb12];"),
   (54529,"    }"),
   (54531,"    bb12: {"),
   (54532,"        unreachable;"),
   (54533,"    }"),
   (54535,"    bb13: {"),
   (54536,"        _16 = move ((_12 as Continue).0: ast::Expr);"),
   (54537,"        _10 = Vec::<Expr>::push(move _11, copy _16) -> [return: bb3, unwind unreachable];"),
   (54538,"    }"),
   (54540,"    bb14: {"),
   (54541,"        _15 = move ((_12 as Break).0: std::result::Result<!, parser::FrontendError>);"),
   (54542,"        _0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _15) -> [return: bb15, unwind unreachable];"),
   (54543,"    }"),
   (54545,"    bb15: {"),
   (54546,"        drop(_4) -> [return: bb33, unwind unreachable];"),
   (54547,"    }"),
   (54629,"    bb33: {"),
   (54630,"        _35 = const false;"),
   (54631,"        goto -> bb34;"),
   (54632,"    }"),
   (54634,"    bb34: {"),
   (54635,"        return;"),
   (54636,"    }")]

def checked (lines : List String) : Bool :=
  rows.all fun e => lines[e.1-1]? == some e.2

structure Image (raw : ByteArray) (manifest : String) where
  parser : NativeParserSite14.Image raw manifest
  bound : checked (NativeParserSite14.lines parser.atom) = true

def bindParser (parser : NativeParserSite14.Image raw manifest) : Option (Image raw manifest) :=
  if h : checked (NativeParserSite14.lines parser.atom) = true then some ⟨parser,h⟩ else none

def load (raw : ByteArray) (manifest : String) : Option (Image raw manifest) :=
  (NativeParserSite14.load raw manifest).bind bindParser

theorem captures (im : Image raw manifest) {e : Nat × String} (seen : e ∈ rows) :
    (NativeParserSite14.lines im.parser.atom)[e.1-1]? = some e.2 :=
  eq_of_beq (List.all_eq_true.mp im.bound e seen)

theorem rejects {lines : List String} {e : Nat × String} (seen : e ∈ rows)
    (changed : lines[e.1-1]? ≠ some e.2) : checked lines = false :=
  Bool.eq_false_iff.mpr fun h => changed (eq_of_beq (List.all_eq_true.mp h e seen))

def Image.run (_im : Image raw manifest) (child : Child σ) (cap base : Nat) (stack : Physical)
    (r : Ref) (cell : InputCell) (owner : Nat) (payload : σ) : Option (Returned σ) :=
  NativeConcatFrame14.run child cap base stack r cell owner payload

abbrev PaidChild (σ : Type) :=
  Nat → Nat → Physical → Ref → InputCell → σ → MirPaid14.Exec (NativeConcatFrame14.Next σ)

def Image.paid (_im : Image raw manifest) (child : PaidChild σ) (cap base : Nat)
    (stack : Physical) (r : Ref) (cell : InputCell) (owner : Nat) (payload : σ) :
    MirPaid14.Exec (Returned σ) :=
  MirPaid14.bind (MirPaid14.lift (NativeConcatFrame14.prepare cap base stack r cell owner)) fun entry =>
    if entry.block = 9 then
      NativeRepeatClass14.continueWith (NativeConcatFrame14.resume cap base entry.stack entry.parts)
        (child (NativeConcatFrame14.childBase base) cap entry.stack entry.receiver entry.cell payload)
    else MirPaid14.lift none

theorem Image.paid_invocation (im : Image raw manifest) (child : PaidChild σ)
    (cap base : Nat) (stack : Physical) (r : Ref) (cell : InputCell) (owner : Nat) (payload : σ)
    {entry : NativeConcatFrame14.EntryState}
    (prepared : NativeConcatFrame14.prepare cap base stack r cell owner = some entry)
    (invoked : entry.block = 9) :
    im.paid child cap base stack r cell owner payload =
      NativeRepeatClass14.continueWith (NativeConcatFrame14.resume cap base entry.stack entry.parts)
        (child (NativeConcatFrame14.childBase base) cap entry.stack entry.receiver entry.cell payload) := by
  rw [Image.paid,prepared,MirPaid14.lift_some,ite_eq_left invoked]

end RegexRel.SourceMatch.Trust.NativeConcatFramePinned14
