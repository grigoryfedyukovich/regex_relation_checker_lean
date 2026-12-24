module

public import RegexRel.SourceMatch.Trust.NestMir10

/-! The MIR fragment for the byte-indexed loop, including the promoted
limit, the refusal-building instructions, and each normal successor.
Straight-line groups use the local numbers printed by rustc. Library calls
are decoded only with the operands and normal-return conventions used here. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestCode10

open NestMir10
open RegexRel.SourceMatch.PublicPin (Block)

inductive Position where
  | outside | openClass | first | rest
  deriving DecidableEq, Repr, Inhabited

def Position.discriminant : Position → Nat
  | .outside => 0
  | .openClass => 1
  | .first => 2
  | .rest => 3

inductive Op where
  | initialize (next : Nat)
  | intoIter (next : Nat)
  | installIter (next : Nat)
  | poll (next : Nat)
  | item (arms : Arms)
  | unreachable
  | readScalar (arms : Arms)
  | ok (next : Nat)
  | setEscaped (value : Bool) (next : Nat)
  | classify (slash : Char) (arms : Arms)
  | choose (position : Position) (next : Nat)
  | compareChar (ch : Char) (arms : Arms)
  | compareDepth (arms : Arms)
  | display (next : Nat)
  | arguments (formatPrefix : String) (next : Nat)
  | format (next : Nat)
  | copyMessage (next : Nat)
  | addOffset (n next : Nat)
  | span (next : Nat)
  | unsupported (next : Nat)
  | hint (message : String) (next : Nat)
  | err (next : Nat)
  | addDepth (n next : Nat)
  | setAddedDepth (next : Nat)
  | setSubtractedDepth (next : Nat)
  | subtract (n next : Nat)
  | applyPosition (next : Nat)
  | ret
  deriving DecidableEq, Repr

def decodeSubtract (t : String) : Option Op := do
  let ["", args] := t.splitOn "_36 = core::num::<impl usize>::saturating_sub(move _37, const "
    | none
  let [amount, edge] := args.splitOn "_usize) -> [return: " | none
  let [bb, ""] := edge.splitOn ", unwind unreachable];" | none
  return .subtract (← amount.toNat?) (← jumpLabel bb)

def decodeCompare (statement t : String) : Option Op := do
  let [reg, tail] := statement.splitOn " = Eq(copy _12, const '" | none
  let [scalar, ""] := tail.splitOn "');" | none
  let [ch] := scalar.toList | none
  let arms ← switch t reg
  if ["_39", "_38", "_16", "_17", "_35"].contains reg then
    some (.compareChar ch arms)
  else none

def decode (b : Block) : Option Op :=
  let t := b.terminator
  match b.statements with
  | [r###"_2 = ClassScan::Outside;"###, r###"_3 = const false;"###, r###"_4 = const 0_usize;"###] =>
    (.initialize <$> invoke t r###"_6 = core::str::<impl str>::char_indices(copy _1)"###)
  | [] =>
    (.intoIter <$> invoke t r###"_5 = <CharIndices<'_> as IntoIterator>::into_iter(move _6)"###) <|>
    (if t == "unreachable;" then some .unreachable else none) <|>
    (.format <$> invoke t r###"_23 = format(move _24)"###) <|>
    (.copyMessage <$> invoke t r###"_22 = must_use::<std::string::String>(move _23)"###) <|>
    (.unsupported <$> invoke t r###"_21 = FrontendError::unsupported::<std::string::String>(move _22, move _31)"###) <|>
    (do
        let ["", tail] := t.splitOn r###"_20 = FrontendError::with_hint::<&str>(move _21, const ""###
          | none
        let [hint, target] := tail.splitOn r###"") -> [return: "### | none
        let [bb, ""] := target.splitOn ", unwind unreachable];" | none
        return .hint hint (← jumpLabel bb)) <|>
    (if t == "return;" then some .ret else none)
  | [r###"_7 = move _5;"###] =>
    (.installIter <$> go t)
  | [r###"_9 = &mut _7;"###] =>
    (.poll <$> invoke t r###"_8 = <CharIndices<'_> as Iterator>::next(copy _9)"###)
  | [r###"_10 = discriminant(_8);"###] =>
    (.item <$> switch t "_10")
  | [r###"_11 = copy (((_8 as Some).0: (usize, char)).0: usize);"###, r###"_12 = copy (((_8 as Some).0: (usize, char)).1: char);"###, r###"_13 = copy _3;"###] =>
    (.readScalar <$> switch t "_13")
  | [r###"_0 = Result::<(), FrontendError>::Ok(const ());"###] =>
    (.ok <$> go t)
  | [r###"_3 = const false;"###] =>
    (.setEscaped false <$> go t)
  | [r###"_3 = Eq(copy _12, const '\\');"###, r###"_15 = discriminant(_2);"###] =>
    (.classify '\\' <$> switch t "_15")
  | [r###"_14 = ClassScan::Rest;"###] =>
    (.choose .rest <$> go t)
  | [r###"_14 = ClassScan::Open;"###] =>
    (.choose .openClass <$> go t)
  | [r###"_19 = copy _4;"###, r###"_18 = Eq(move _19, const parser::MAX_GROUP_DEPTH);"###] =>
    (.compareDepth <$> switch t "_18")
  | [r###"_26 = const parser::check_group_depth::promoted[0];"###, r###"_25 = (move _26,);"###, r###"_40 = no_retag copy (_25.0: &usize);"###] =>
    (.display <$> invoke t r###"_28 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _40)"###)
  | [r###"_27 = [move _28];"###, r###"_29 = const b"-group nesting exceeds the supported limit of \xc0\x00";"###, r###"_30 = &_27;"###] =>
    (.arguments "group nesting exceeds the supported limit of " <$> invoke t r###"_24 = Arguments::<'_>::new::<48, 1>(move _29, copy _30)"###)
  | [r###"_33 = AddWithOverflow(copy _11, const 1_usize);"###] =>
    (.addOffset 1 <$> assertSuccess t r###"assert(!move (_33.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _11, const 1_usize)"###)
  | [r###"_32 = move (_33.0: usize);"###] =>
    (.span <$> invoke t r###"_31 = Span::new(copy _11, move _32)"###)
  | [r###"_0 = Result::<(), FrontendError>::Err(move _20);"###] =>
    (.err <$> go t)
  | [r###"_34 = AddWithOverflow(copy _4, const 1_usize);"###] =>
    (.addDepth 1 <$> assertSuccess t r###"assert(!move (_34.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _4, const 1_usize)"###)
  | [r###"_4 = move (_34.0: usize);"###] =>
    (.setAddedDepth <$> go t)
  | [r###"_37 = copy _4;"###] =>
    decodeSubtract t
  | [r###"_4 = move _36;"###] =>
    (.setSubtractedDepth <$> go t)
  | [r###"_14 = ClassScan::Outside;"###] =>
    (.choose .outside <$> go t)
  | [r###"_14 = ClassScan::First;"###] =>
    (.choose .first <$> go t)
  | [r###"_2 = move _14;"###] =>
    (.applyPosition <$> go t)
  | [statement] => decodeCompare statement t
  | _ => none

/-- The decoded instructions used in the loop proof. Successor labels are
indices in the decoded body, as they are in `Body.program`. -/
def proved : List Op := [
  .initialize 1,
  .intoIter 2,
  .installIter 3,
  .poll 4,
  .item ⟨[(0, 7), (1, 6)], 5⟩,
  .unreachable,
  .readScalar ⟨[(0, 9)], 8⟩,
  .ok 35,
  .setEscaped false 3,
  .classify '\\' ⟨[(0, 13), (1, 12), (3, 11), (2, 10)], 5⟩,
  .choose .rest 34,
  .compareChar ']' ⟨[(0, 10)], 33⟩,
  .compareChar '^' ⟨[(0, 10)], 32⟩,
  .compareChar '[' ⟨[(0, 15)], 14⟩,
  .choose .openClass 34,
  .compareChar '(' ⟨[(0, 28)], 16⟩,
  .compareDepth ⟨[(0, 26)], 17⟩,
  .display 18,
  .arguments "group nesting exceeds the supported limit of " 19,
  .format 20,
  .copyMessage 21,
  .addOffset 1 22,
  .span 23,
  .unsupported 24,
  .hint "reduce nested grouping" 25,
  .err 35,
  .addDepth 1 27,
  .setAddedDepth 31,
  .compareChar ')' ⟨[(0, 31)], 29⟩,
  .subtract 1 30,
  .setSubtractedDepth 31,
  .choose .outside 34,
  .choose .first 34,
  .choose .outside 34,
  .applyPosition 3,
  .ret]

inductive Promotion where
  | limitRef
  deriving DecidableEq, Repr

def decodePromotion (b : Block) : Option Promotion :=
  match b.statements, b.terminator with
  | ["_1 = const parser::MAX_GROUP_DEPTH;", "_0 = &_1;"], "return;" => some .limitRef
  | _, _ => none

def Promotion.read : Promotion → Nat → Nat
  | .limitRef, limit => limit

end RegexRel.SourceMatch.Trust.NestCode10
