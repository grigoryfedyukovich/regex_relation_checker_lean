import RegexRel.OneReader.ReportAssumptionsTail

namespace RegexRel.OneReader.ReportAssumptions
open ReportAssumptionsCapture
open MatchJSON (Settings)
open Decimal (bound)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def WordFit (c : Settings) := c.cap < bound ∧ c.timeout < bound ∧ c.repeatBound < bound

/-- Full 76630 route, including the actual checked Alphabet Debug body,
actual formatting operands and byte templates, initialized Box transfer,
and old-alphabet string drop. -/
theorem exact {img} (cap : gate img = true) (c : Settings) (fit : WordFit c) :
    run img c = some (expectedVec c,.released,.released,expectedDrop c) := by
  have ready := cap
  simp only [gate,Bool.and_eq_true] at ready
  obtain ⟨bodyOk,alphaOk⟩ := ready
  unfold run
  rw [cap,assumptionsLowered bodyOk]
  change (OneReader.run (world img 8) assumptionsCode 29 0 (frame c)).bind
    (fun t => some (t 0,t slot,t 8,t 91)) = _
  rw [startEight alphaOk c 21,group8 img c fit.1 17,group12 img c fit.2.1 13,
    group16 img c fit.2.2 9,group20 img c 5,tail]
  change some (Val.node "slice" (texts c),Val.released,Val.released,
    Val.node "Drop" [.ref 8 [],.str (alphabetText c)]) = _
  rw [model_texts,model_drop]

/-- The public base-report model uses exactly this vector. The proof
retains both release observations and the original pre-lowercase drop. -/
theorem model_exact {img} (cap : gate img = true) (c : Settings) (fit : WordFit c) :
    run img c = some (.node "slice" ((MatchRelA4BaseReport.assumptionStrings c).map Val.str),.released,.released,expectedDrop c) := by
  rw [exact cap c fit]
  unfold expectedVec
  rw [MatchRelA4BaseReport.pinned_assumptions_exact]


end RegexRel.OneReader.ReportAssumptions
