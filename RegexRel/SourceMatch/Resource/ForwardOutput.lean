module

public import RegexRel.SourceMatch.PublishSinks
public import RegexRel.MatchRelA4TextCapacity
public import RegexRel.MatchRelG3PublicationWidths

/-! Text output payload reserve for the ordinary admitted Match reply.
Escaping is charged against the original subject bytes, and the bounded
numeric fields already include the optional timing and statistics lines. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource

open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Domain (Receipt)
open MatchRelA4TextCapacity (bodyBudget source_text_budget)

def textBytes (subject : String) : Nat := 6 * subject.utf8ByteSize + 593

def textPublicationBytes (header : ByteArray) (subject : String) : Nat :=
  header.size + textBytes subject

theorem textBody_budget {subject : String} {doc : MatchJSON.Document} {code : MatchReport.Code}
    (decision : MatchReport.asDecision subject code = some doc.pre.d) :
    bodyBudget (.normal doc) ≤ 6 * subject.utf8ByteSize + 67 := by
  cases code <;> simp [MatchReport.asDecision] at decision
  all_goals simp only [bodyBudget, ← decision]; omega

theorem forward_text_publication {I S : Type} {files : ProcessPin.Files}
    {states edges ns : Nat} {t : Public.Time} {svc : Argv.Services} {args : List String}
    {input : Input} {fs : Services I S} {fmt : Format I S} {cfg : NativeConfig}
    {header : ByteArray} {r : Receipt}
    (h : Publish.Published files states edges t ns svc args input fs fmt cfg header r)
    (mode : input.options.json = false) (width : input.subject.utf8ByteSize ≤ 2^30) :
    let a := Publish.answer input fs states edges t ns r
    (Publish.bytes input a).size ≤ textBytes input.subject ∧
      (header ++ Publish.bytes input a).size ≤ textPublicationBytes header input.subject := by
  dsimp only
  let a := Publish.answer input fs states edges t ns r
  have typed : MatchRelA4NumericWidths.MachineReport a := by
    obtain ⟨left, visited, generated, cap, timeout, detail⟩ :=
      MatchRelG3PublicationWidths.normal_machine_widths
        (MatchRelG3CliEndpoint.platform states edges) (input.job_typed fs states edges)
        (MatchRelG3CliEndpoint.target states edges) (width.trans_lt (by decide)) h.detail.model
    exact ⟨left, visited, generated, cap, timeout, detail⟩
  have body : bodyBudget a ≤ 6 * input.subject.utf8ByteSize + 67 := by
    change bodyBudget (.normal _) ≤ _
    exact textBody_budget h.detail.model.2.1.decision
  have total : bodyBudget a + (if MatchText.verbose input.options.stats a then 526 else 338) ≤
      textBytes input.subject := by
    unfold textBytes
    split <;> omega
  have addr : textBytes input.subject < 2^64 := by
    have bound : input.subject.utf8ByteSize ≤ 2^30 := width
    unfold textBytes
    omega
  have out := source_text_budget input.options.stats a typed h.fits _ total addr
  have published : (Publish.bytes input a).size ≤ textBytes input.subject := by
    simpa only [Publish.bytes, mode, Bool.false_eq_true, ite_false] using out
  exact ⟨published, by simpa only [ByteArray.size_append, textPublicationBytes] using
    (Nat.add_le_add_left published header.size)⟩

end RegexRel.SourceMatch.Resource
