module

public import RegexRel.SourceMatch.Trust.NativeClassEndpoints14

/-! The class-range guard copies the two literal fields before switching
on the option discriminants. Only the ordered pair reaches the early
accumulator borrow and CharSet::from_interval call. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRangeBranch14

open NativeClassCleanup14 (Aggregate Aggregates Bound)
open NativeFrame14 (Region)
open RustDebugChar (ofChar toChar toChar_ofChar)

inductive Outcome where
  | nonliteral (endPosition : Nat)
  | reversed (lo hi : Scalar)
  | constructor (lo hi : Scalar)
  deriving DecidableEq

/-- Entry to bb49 after the second aggregate is moved into local 53.
The returned trace ends at the first branch destination or constructor site. -/
def run (f : Region) (locals : Aggregates) : Option (Outcome × List Nat) := do
  let first ← (locals (f.base+34)).value
  let second ← (locals (f.base+53)).value
  let pair := (first.literal,second.literal)
  match pair.1 with
  | none => return (.nonliteral second.span.2,[49,51])
  | some lower =>
    match pair.2 with
    | none => return (.nonliteral second.span.2,[49,52,51])
    | some upper =>
      let lo := ofChar lower
      let hi := ofChar upper
      if hi.val < lo.val then
        return (.reversed lo hi,[49,52,53,56])
      else
        return (.constructor lo hi,[49,52,53,57])

def ordered (f : Region) (locals : Aggregates) : Option (Scalar × Scalar) := do
  let (.constructor lo hi,_) ← run f locals | none
  return (lo,hi)

theorem lower_missing {f locals second first} (bound : Bound f locals second first)
    (literal : first.literal = none) :
    run f locals = some (.nonliteral second.span.2,[49,51]) ∧ ordered f locals = none := by
  have edge : run f locals = some (.nonliteral second.span.2,[49,51]) := by
    simp [run,bound.firstLocal,bound.secondLocal,NativeFrame14.Cell.value,literal]
  exact ⟨edge,by simp [ordered,edge]⟩

theorem upper_missing {f locals second first ch} (bound : Bound f locals second first)
    (lower : first.literal = some ch) (upper : second.literal = none) :
    run f locals = some (.nonliteral second.span.2,[49,52,51]) ∧ ordered f locals = none := by
  have edge : run f locals = some (.nonliteral second.span.2,[49,52,51]) := by
    simp [run,bound.firstLocal,bound.secondLocal,NativeFrame14.Cell.value,lower,upper]
  exact ⟨edge,by simp [ordered,edge]⟩

theorem literal_run {f locals second first lo hi} (bound : Bound f locals second first)
    (lower : first.literal = some (toChar lo)) (upper : second.literal = some (toChar hi)) :
    run f locals = if hi.val < lo.val then some (.reversed lo hi,[49,52,53,56])
      else some (.constructor lo hi,[49,52,53,57]) := by
  simp [run,bound.firstLocal,bound.secondLocal,NativeFrame14.Cell.value,lower,upper]

theorem reversed {f locals second first lo hi} (bound : Bound f locals second first)
    (lower : first.literal = some (toChar lo)) (upper : second.literal = some (toChar hi))
    (order : hi.val < lo.val) :
    run f locals = some (.reversed lo hi,[49,52,53,56]) ∧ ordered f locals = none := by
  have edge := (literal_run bound lower upper).trans (ite_eq_left order)
  exact ⟨edge,by simp [ordered,edge]⟩

theorem ordered_iff {f locals lo hi} :
    ordered f locals = some (lo,hi) ↔
      ∃ first second, Bound f locals second first ∧ first.literal = some (toChar lo) ∧
        second.literal = some (toChar hi) ∧ lo.val ≤ hi.val := by
  constructor
  · intro got
    cases left : locals (f.base+34) with
    | vacant => simp [ordered,run,left,NativeFrame14.Cell.value] at got
    | moved => simp [ordered,run,left,NativeFrame14.Cell.value] at got
    | initialized first =>
      cases right : locals (f.base+53) with
      | vacant => simp [ordered,run,left,right,NativeFrame14.Cell.value] at got
      | moved => simp [ordered,run,left,right,NativeFrame14.Cell.value] at got
      | initialized second =>
        have bound : Bound f locals second first := ⟨right,left⟩
        cases lf : first.literal with
        | none => simp [(lower_missing bound lf).2] at got
        | some a =>
          cases rt : second.literal with
          | none => simp [(upper_missing bound lf rt).2] at got
          | some b =>
            have trace := literal_run (lo := ofChar a) (hi := ofChar b) bound
              (by simpa only [toChar_ofChar] using lf)
              (by simpa only [toChar_ofChar] using rt)
            by_cases reverse : (ofChar b).val < (ofChar a).val
            · simp [ordered,trace,reverse] at got
            · simp [ordered,trace,reverse] at got
              obtain ⟨rfl,rfl⟩ := got
              exact ⟨first,second,bound,by simpa using lf,by simpa using rt,
                Nat.le_of_not_gt reverse⟩
  · rintro ⟨first,second,bound,lower,upper,order⟩
    simp [ordered,literal_run bound lower upper,Nat.not_lt_of_ge order]

theorem reaches {cap f s mark locals lo hi loSpan hiSpan bytes m p kept out}
    (prepared : NativeClassEndpoints14.Prepared cap f s mark locals lo hi loSpan hiSpan bytes m p kept out)
    (order : lo.val ≤ hi.val) :
    ordered f out.locals = some (lo,hi) :=
  ordered_iff.mpr ⟨out.first,out.second,prepared.bound,prepared.firstLiteral,
    prepared.secondLiteral,order⟩

theorem reaches_trace {cap f s mark locals lo hi loSpan hiSpan bytes m p kept out}
    (prepared : NativeClassEndpoints14.Prepared cap f s mark locals lo hi loSpan hiSpan bytes m p kept out)
    (order : lo.val ≤ hi.val) :
    run f out.locals = some (.constructor lo hi,[49,52,53,57]) :=
  (literal_run prepared.bound prepared.firstLiteral prepared.secondLiteral).trans
    (ite_eq_right (Nat.not_lt_of_ge order))

/-- The complete selected blocks, including the early borrow in bb57. -/
def rows : List (Nat × String) :=
  [(57689,r###"    bb49: {"###),
   (57690,r###"        _58 = move ((_54 as Continue).0: parser::ClassAtom);"###),
   (57691,r###"        _53 = move _58;"###),
   (57692,r###"        _63 = copy (_34.1: std::option::Option<char>);"###),
   (57693,r###"        _64 = copy (_53.1: std::option::Option<char>);"###),
   (57694,r###"        _62 = (move _63, move _64);"###),
   (57695,r###"        _66 = discriminant((_62.0: std::option::Option<char>));"###),
   (57696,r###"        switchInt(move _66) -> [1: bb52, 0: bb51, otherwise: bb30];"###),
   (57697,r###"    }"###),
   (57704,r###"    bb51: {"###),
   (57705,r###"        _71 = copy ((_53.2: ast::Span).1: usize);"###),
   (57706,r###"        _70 = Span::new(copy _49, move _71) -> [return: bb54, unwind unreachable];"###),
   (57707,r###"    }"###),
   (57709,r###"    bb52: {"###),
   (57710,r###"        _65 = discriminant((_62.1: std::option::Option<char>));"###),
   (57711,r###"        switchInt(move _65) -> [1: bb53, 0: bb51, otherwise: bb30];"###),
   (57712,r###"    }"###),
   (57714,r###"    bb53: {"###),
   (57715,r###"        _67 = copy (((_62.0: std::option::Option<char>) as Some).0: char);"###),
   (57716,r###"        _68 = copy (((_62.1: std::option::Option<char>) as Some).0: char);"###),
   (57717,r###"        _61 = (copy _67, copy _68);"###),
   (57718,r###"        _59 = copy (_61.0: char);"###),
   (57719,r###"        _60 = copy (_61.1: char);"###),
   (57720,r###"        _72 = Gt(copy _59, copy _60);"###),
   (57721,r###"        switchInt(move _72) -> [0: bb57, otherwise: bb56];"###),
   (57722,r###"    }"###),
   (57724,r###"    bb54: {"###),
   (57725,r###"        _69 = FrontendError::unsupported::<&str>(const "character-class ranges require literal endpoints", move _70) -> [return: bb55, unwind unreachable];"###),
   (57726,r###"    }"###),
   (57728,r###"    bb55: {"###),
   (57729,r###"        _0 = Result::<Expr, FrontendError>::Err(move _69);"###),
   (57730,r###"        goto -> bb73;"###),
   (57731,r###"    }"###),
   (57733,r###"    bb56: {"###),
   (57734,r###"        _78 = &_59;"###),
   (57735,r###"        _79 = &_60;"###),
   (57736,r###"        _77 = (move _78, move _79);"###),
   (57737,r###"        _98 = no_retag copy (_77.0: &char);"###),
   (57738,r###"        _81 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _98) -> [return: bb58, unwind unreachable];"###),
   (57739,r###"    }"###),
   (57741,r###"    bb57: {"###),
   (57742,r###"        _89 = &_9;"###),
   (57743,r###"        _91 = CharSet::from_interval(copy _59, copy _60) -> [return: bb65, unwind unreachable];"###),
   (57744,r###"    }"###)]

def checked (image : List String) : Bool :=
  rows.all fun (line,row) => image[line-1]? == some row

structure Image (image : List String) : Type where
  accepted : checked image = true

def load (image : List String) : Option (Image image) :=
  if h : checked image = true then some ⟨h⟩ else none

theorem Image.lines {image} (im : Image image) :
    ∀ row, ∀ (_mem : row ∈ rows), image[row.1-1]? = some row.2 := by
  intro row mem
  exact eq_of_beq (List.all_eq_true.mp im.accepted row mem)

theorem Image.reaches {image} (im : Image image)
    {cap f s mark locals lo hi loSpan hiSpan bytes m p kept out}
    (prepared : NativeClassEndpoints14.Prepared cap f s mark locals lo hi loSpan hiSpan bytes m p kept out)
    (order : lo.val ≤ hi.val) :
    ordered f out.locals = some (lo,hi) ∧
    run f out.locals = some (.constructor lo hi,[49,52,53,57]) ∧
    (∀ row, ∀ (_mem : row ∈ rows), image[row.1-1]? = some row.2) :=
  ⟨NativeRangeBranch14.reaches prepared order,reaches_trace prepared order,im.lines⟩

end RegexRel.SourceMatch.Trust.NativeRangeBranch14
