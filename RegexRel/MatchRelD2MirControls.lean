module

public import RegexRel.MatchRelD2MirBackend

@[expose] public section
namespace RegexRel.MatchRelD2MirBackend
open MatchRelD2MirWorker MatchRelD2MirCaptured RustResidualMatch MatchRelD2MemoWalk
open RustResidualAlgebra (Reg)

namespace Controls

def plainMemo : PrivateMemo brzozowski Unit where
  Valid := fun _ => True
  resolve := fun _ key c => (brzozowski.step key c, ())
  exact := fun _ _ _ _ => ⟨rfl, trivial⟩

def repeatA : Reg := .star (.atom [⟨97, 97⟩])

def evaluate (p : Plan) (subject : String) (start : Reg) (deadline : Nat) : Option MatchReport.RawResult :=
  (p.execute plainMemo projectedStorage 3 deadline (fun _ => 0) subject start ()).map (p.raw subject (fun _ => 0))

theorem lowered_mutations :
    (evaluate captured "a" .eps 0).map MatchReport.RawResult.code = some .timeout ∧
    (evaluate strictTimeout "a" .eps 0).map MatchReport.RawResult.code = some .exhausted ∧
    (evaluate timeoutAsLimit "a" .eps 0).map MatchReport.RawResult.code = some .limit ∧
    (evaluate captured "aa" repeatA 1).map MatchReport.RawResult.generated = some 2 ∧
    (evaluate noCharge "aa" repeatA 1).map MatchReport.RawResult.generated = some 0 ∧
    (evaluate breakOnLive "aa" repeatA 1).map MatchReport.RawResult.generated = some 1 ∧
    (evaluate leftRelation "" .eps 1).bind MatchReport.RawResult.relation = some "left_only" := by
  cbv

end Controls


end RegexRel.MatchRelD2MirBackend
