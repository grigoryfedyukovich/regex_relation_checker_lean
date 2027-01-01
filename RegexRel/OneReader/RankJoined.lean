import RegexRel.OneReader.RankValidator
import RegexRel.OneReader.RelationDispatchFullSuffix

/-! The same validator source applies when the historical relation
frontend includes the checked workers and report constructors. -/
namespace RegexRel.OneReader.LiveRelation
open RelationDispatch
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open MatchJSON (Phases)
open MatchRelA4BaseReport (Runtime Value)
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000

theorem joined_validators (base : World) (img : Array String) (cfg : NativeConfig)
    (form : ConfigForm) (plan : RelationFrontend.FrontendPlan) (times : Phases)
    (svc : RelationSearch.Services) (fuel : Nat) (r : Runtime) (enc : Value → Val)
    (elapsed bf ef : Nat) :
    ValidatorSource img (joinedWorld base img cfg form plan times svc fuel r enc elapsed bf ef) := by
  intro v q s
  refine ⟨RelationOutcomeCaller.install base img r enc,elapsed,bf,ef,?_⟩
  cases v <;> rfl

end RegexRel.OneReader.LiveRelation
