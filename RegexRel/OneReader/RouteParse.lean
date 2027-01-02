import RegexRel.OneReader.RouteRefusal
import RegexRel.OneReader.ParseFitSources
import RegexRel.OneReader.ParseFitOuterCode
import RegexRel.OneReader.ParseFitStack

/-! The two possible exits from a selected parse frame. The premises
mention individual children, their translated arguments and the external
operations. Neither a return by the outer parser nor restoration of its
caller is assumed. -/
namespace RegexRel.OneReader.ClosedRegistry.ParseFit
open ClosedImage ClosedStack ValueMemory ParserOuter
open MatchSizeBuilderCalls
open MatchRelG3RawNfa (NativeConfig)
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

def ChildResults (w : World) (k : Nat) (p : Portal) (text : String) (caller : Store)
    (answer : Val) : Prop :=
  let s := enter k (args p text) caller
  let ret := push k answer
  (∃ r err drop, w.call guardName [.str text] s = some (r,s) ∧
    w.call mapGuardName [r,defaultFn] (guardReturned s r) =
      some (.node "Err" [err],afterDefault (guardReturned s r) drop) ∧
    .node "Err" [err] = ret) ∨
  (∃ r drop, w.call guardName [.str text] s = some (GroupDepth.okValue,s) ∧
    w.call mapGuardName [GroupDepth.okValue,defaultFn] (guardReturned s GroupDepth.okValue) =
      some (GroupDepth.okValue,guardReturned s GroupDepth.okValue) ∧
    w.call innerName [.str text,.ref (owner p + k) []] (enteredInner s) = some (r,enteredInner s) ∧
    w.call mapExprName [r,defaultFn] ((enteredInner s).set 8 r) =
      some (ret,afterDefault ((enteredInner s).set 8 r) drop))

theorem selected_result (cfg : Setup) (p : Portal) (d : Nat) {b : Body}
    (gate : parseFrameCheck cfg.pin = true) (found : directBody cfg.pin cfg.img "parse" = some b)
    (fuel : 7 ≤ cfg.fuel) (text : String) (caller : Store) (answer : Val)
    (ops : OuterOps (cfg.machine.eval d (.direct "parse")))
    (children : ChildResults (cfg.machine.eval d (.direct "parse")) (width b) p text caller answer) :
    (cfg.machine.eval (d+1) p.core).call "parse" (args p text) caller = some (answer,caller) := by
  rw [core_call cfg p d gate found]
  let w := cfg.machine.eval d (.direct "parse")
  let s := enter (width b) (args p text) caller
  obtain ⟨a,c,_⟩ := initial_fields b p caller text
  have room : 90 < width b := Nat.lt_trans (by decide) (cast_private b)
  rcases children with ⟨r,err,drop,guard,mapped,ret⟩ | ⟨r,drop,guard,ok,inner,mapped⟩
  · obtain ⟨n,more⟩ := Nat.exists_eq_add_of_le (show 6 ≤ cfg.fuel from by omega)
    rw [more,run_guard_error ops s text r err drop a guard mapped n,Option.bind_some]
    apply finish_push (guardExit_local room)
    exact ret
  · obtain ⟨n,more⟩ := Nat.exists_eq_add_of_le fuel
    rw [more,run_inner ops s text (.ref (owner p + width b) []) r (push (width b) answer)
      drop a c guard ok inner mapped n,Option.bind_some]
    exact finish_push (innerExit_local room) rfl

/-- A proof for the recursive child may use the historical parse budget.
It must apply to the actual captured child world, with the caller and
configuration borrow seen at that occurrence. -/
def ChildrenOn (a : Invocation) (w : World) (cfg : NativeConfig) (form : ConfigForm) : Prop :=
  ∃ b : Body, directBody a.setup.pin a.setup.img "parse" = some b ∧
    ∃ d, a.depth = d+1 ∧
      let child := (a.rooted w).setup.machine.eval d (.direct "parse")
      OuterOps child ∧
      ∀ r ∈ a.reached w, r.name = "parse" → ∀ text budget,
        r.args = args a.command.portal text →
        checkedReportParse a.setup.img budget cfg form (.str text)
          (r.caller (owner a.command.portal)) = some r.result →
        ChildResults child (width b) a.command.portal text r.caller r.result

theorem match_exact (a : Invocation) (cfg : NativeConfig) (form : ConfigForm)
    (time : SourceMatch.Public.Time) (plan : PublicVMPlan)
    (site : a.command.portal = .membership)
    (gate : parseFrameCheck a.setup.pin = true) (fuel : 7 ≤ a.setup.fuel) :
    let w := matchReference a.setup.img cfg form time plan
    ChildrenOn a w cfg form →
    ∀ r ∈ a.reached w, r.name = "parse" → r.Exact (a.rooted w).evaluator := by
  intro w input r mem name
  have packet := match_packet (time := time) (plan := plan) (a.recorded w mem) name
  rw [← site] at packet
  obtain ⟨text,budget,vs,back,ran⟩ := packet
  obtain ⟨b,found,d,depth,ops,step⟩ := input
  have result := selected_result (a.rooted w).setup a.command.portal d gate found fuel
    text r.caller r.result ops (step r mem name text budget vs ran)
  change ((a.rooted w).setup.machine.eval a.depth a.command.portal.core).call
    r.name r.args r.caller = some (r.result,r.returned)
  rw [depth,name,vs,back]
  exact result

end RegexRel.OneReader.ClosedRegistry.ParseFit
