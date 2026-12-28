module

public import RegexRel.SourceMatch.Trust.NativeJointPipeline14
public import RegexRel.SourceMatch.Trust.NativeJointDotRead14
public import RegexRel.SourceMatch.Trust.NativeCoexistClassRead14

/-! From guarded parser entry and a funded plain return, choose the
temporary and transition addresses without assuming a clone placement,
a supplied label or a matcher representation. The builder IDs and the
worker work-list remain parameters. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointRootBridge14

open NativeJointPipeline14 (Pipeline builds)
open NativeJointStart14 (advanced)
open NativeJointRoute14 (Admission)
open NativeVecPayRoot14 (price)
open NativeRootRoute14 (Program)
open NativeRootResult14 (reference)
open MirPaid14 (Meter newCut)
open MirPaidEntry14 (seedCut)
open MirCursor14 (initial)
open RustParserStream (peek Entry currentOffset)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)

variable {raw manifest} (im : Program raw manifest) {m : Meter} {frame cap funds : Nat}
    {p : Policy} {input : String}

theorem dot (h : Admission m frame cap p input) {e : Entry} (first : peek input 0 = some e)
    (dot : e.character = '.') (plain : NativeConcatApply14.bare {initial input p with pos := 1})
    (paid : price p+160 ≤ funds) (b src dst : Nat) (width : dst < 2^64) :
    ∃ r out x, NativeJointPaid14.run im m frame cap funds p input =
        .ok ⟨[newCut input,seedCut],.ok (some r)⟩ ∧
      r.outcome = .ok (.appended out) ∧ r.conserves funds ∧ r.remaining = funds-price p-160 ∧
      out.payload.2.items = some [x] ∧ x.start = 0 ∧ x.stop = currentOffset input 1 ∧
      Pipeline out.payload.2 [x] {initial input p with pos := 1} (advanced p input).loans 5
        x (RustCharsetAlphabet.dotIntervals p.alphabet p.dotMatchesNewline) 0 b src dst := by
  obtain ⟨r,out,x,ran,appended,account,left,_,decoded,active,label,lo,hi,small⟩ :=
    NativeJointDotRead14.execute im h first dot plain paid
  exact ⟨r,out,x,ran,appended,account,left,decoded,lo,hi,builds active rfl label small width⟩

theorem bracket (addr : Address) (h : Admission m frame cap p input)
    {e : Entry} (first : peek input 0 = some e) (bracket : e.character = '[')
    {paid : List ParserClassTimeline.Cut} {v : NativeClassEnd14.View}
    (value : reference im m addr frame p input = ⟨paid,.ok (some (.ok v))⟩)
    (plain : NativeConcatApply14.bare {initial input p with pos := v.stop})
    (funded : 160 ≤ funds) (b src dst : Nat) (width : dst < 2^64) :
    ∃ (j : NativeJointClassSync14.Joint) (r : NativeJointClassPay14.Payment)
        (out : NativeConcatFrame14.Returned (NativeParserStore14.Arena × NativeVecPayStore14.State))
        (x : NativeRepeatReturn14.Expr), NativeJointClassRoot14.run im m addr frame cap funds p input =
        .ok ⟨[newCut input,seedCut] ++ paid,.ok (some (.returned j.loans r))⟩ ∧
      r.outcome = .ok (.appended out) ∧ r.conserves funds ∧ r.remaining = funds-160 ∧
      out.payload.2.items = some [x] ∧ x.start = 0 ∧ x.stop = currentOffset input v.stop ∧
      Pipeline out.payload.2 [x] {initial input p with pos := v.stop} j.loans (5+(v.stop-1))
        x v.rows 0 b src dst := by
  obtain ⟨j,r,out,x,ran,appended,account,left,_,decoded,active,label,lo,hi,small⟩ :=
    NativeCoexistClassRead14.execute im addr h first bracket value plain funded
  exact ⟨j,r,out,x,ran,appended,account,left,decoded,lo,hi,builds active rfl label small width⟩

end RegexRel.SourceMatch.Trust.NativeJointRootBridge14
