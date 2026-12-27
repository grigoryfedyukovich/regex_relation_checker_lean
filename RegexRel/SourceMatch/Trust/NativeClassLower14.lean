module

public import RegexRel.SourceMatch.Trust.ClassAdmission12
public import RegexRel.SourceMatch.Trust.MirPaidClassMemberAgreement14

/-! Recover the input words of a native class update from the admitted
member interpreter. A range retains both scalar meanings and their
individual source spans before its numeric pair is lowered. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassLower14

open ClassExec12 (interpret)
open MatchRelB2MirEndpoint (Address)
open MirPaidClassUnion14 (lowerRaw)
open MirCharsetConstruct14 (endpoints)
open MirNormalization14 (WordInterval project)
open RegexSourceLanguage (Policy ClassItem ClassToken)
open RustDebugChar (ofChar toChar)
open RustParserStream (sourceSpan)

variable {rows : List String} {p : Policy} {s : String} {first : Bool}
  {i k : Nat} {item : ClassItem} {cls : CharClass}

theorem typed (im : ClassAdmission12.Image rows)
    (ok : interpret im.code.range p s first i k item = .ok cls) :
    ClassScannerStorage.Typed p (item,cls) := by
  rw [im.canonical,show ClassAdmission12.Code.canonical.range = ClassCode12.Range.canonical from rfl,
    ClassExec12.interpret_exact,ClassLoop.interpret_exact] at ok
  exact ⟨first,(ParserSites.item_eq p s first i k item).symm.trans
    (congrArg ParserSites.projectHit ok)⟩

theorem unit {mir : String} {u : ClassToken}
    (im : ClassAdmission12.Image rows) (charset : CharsetMatch.Image mir) (a : Address) (owner : Nat)
    (ok : interpret im.code.range p s first i k (.unit u) = .ok cls) :
    ∃ words, lowerRaw a owner p (.unit u,cls) = some (.unit u,words) ∧
      ClassAllocationPrefix.lower charset a p (.unit u,cls) = .ok (.unit u,words.map project) ∧
      ClassUnionStorage.ready (words.map project) :=
  MirPaidClassMemberAgreement14.lower_raw_reference charset a owner p (.unit u,cls) (typed im ok)

def leftSpan (s : String) (i : Nat) (l : ClassToken) : Nat × Nat :=
  let span := sourceSpan s i (i+l.spelling.length)
  (span.start,span.stop)

def rightSpan (s : String) (i k : Nat) (l : ClassToken) : Nat × Nat :=
  let span := sourceSpan s (i+l.spelling.length+1) k
  (span.start,span.stop)

structure RangeOperands (p : Policy) (s : String) (first : Bool) (i k : Nat)
    (l r : ClassToken) (cls : CharClass) (lo hi : Scalar) : Prop where
  leftMeaning : l.meaning p first = .ok (.literal (toChar lo))
  rightMeaning : r.meaning p false = .ok (.literal (toChar hi))
  leftRead : ParserSites.inspectToken p first l (sourceSpan s i (i+l.spelling.length)) =
    .ok (.literal (toChar lo))
  rightRead : ParserSites.inspectToken p false r (sourceSpan s (i+l.spelling.length+1) k) =
    .ok (.literal (toChar hi))
  order : lo.val ≤ hi.val
  computed : cls = .interval ⟨lo.val,hi.val⟩

private theorem literal_bounds {l r : ClassToken}
    (meaning : (ClassItem.range l r).meaning p first = .ok cls) :
    ∃ lo hi : Scalar, RangeOperands p s first i k l r cls lo hi := by
  cases left : l.meaning p first with
  | error why =>
    simp [ClassItem.meaning,left,Bind.bind,Except.bind] at meaning
  | ok lval =>
    cases right : r.meaning p false with
    | error why =>
      simp [ClassItem.meaning,left,right,Bind.bind,Except.bind] at meaning
    | ok rval =>
      cases lval <;> cases rval <;>
        simp only [ClassItem.meaning,left,right,Bind.bind,Except.bind] at meaning
      all_goals try contradiction
      rename_i a b
      split at meaning
      · rename_i order
        refine ⟨ofChar a,ofChar b,⟨by simpa using left,by simpa using right,?_,?_,?_,?_⟩⟩
        · simp [ParserSites.inspectToken,left]
        · simp [ParserSites.inspectToken,right]
        · exact Char.le_def.mp order
        · exact (Except.ok.inj meaning).symm
      · contradiction

private theorem project_injective : Function.Injective project := by
  intro x y eq
  cases x with
  | mk xl xh =>
    cases y with
    | mk yl yh =>
      have lo : xl = yl := Fin.ext (congrArg Interval.lo eq)
      have hi : xh = yh := Fin.ext (congrArg Interval.hi eq)
      cases lo
      cases hi
      rfl

private theorem endpoint_words (lo hi : Scalar) (xs : List WordInterval)
    (eq : xs.map project = [⟨lo.val,hi.val⟩]) :
    xs = [endpoints lo hi] := by
  cases xs with
  | nil => simp at eq
  | cons x xs =>
    simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at eq
    obtain ⟨head,rfl⟩ := eq
    exact congrArg (fun w => [w]) (project_injective head)

theorem range {l r : ClassToken} (im : ClassAdmission12.Image rows) (a : Address) (owner : Nat)
    (ok : interpret im.code.range p s first i k (.range l r) = .ok cls) :
    ∃ lo hi : Scalar, RangeOperands p s first i k l r cls lo hi ∧
      lowerRaw a owner p (.range l r,cls) = some (.range l r,[endpoints lo hi]) := by
  rw [im.canonical,show ClassAdmission12.Code.canonical.range = ClassCode12.Range.canonical from rfl,
    ClassExec12.interpret_exact,ClassLoop.interpret_exact] at ok
  have meaning := (ParserSites.item_eq p s first i k (.range l r)).symm.trans
    (congrArg ParserSites.projectHit ok)
  obtain ⟨lo,hi,bounds⟩ := literal_bounds (s := s) (i := i) (k := k) meaning
  obtain ⟨words,done,projected⟩ := MirPaidClassUnion14.lower_raw_range a owner p l r
    ⟨lo.val,hi.val⟩ bounds.order (RustCharsetPrimitives.u32_fits hi)
  rw [endpoint_words lo hi words projected] at done
  exact ⟨lo,hi,bounds,bounds.computed.symm ▸ done⟩

end RegexRel.SourceMatch.Trust.NativeClassLower14
