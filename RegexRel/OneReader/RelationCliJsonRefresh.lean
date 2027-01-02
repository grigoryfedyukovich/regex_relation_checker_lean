import RegexRel.OneReader.RelationCliJsonClock
namespace RegexRel.OneReader.RelationCliJson
open RelationCli (runnerBody runnerCode)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def s97 (s : Store) (r : Shell) (a b c d e : Nat) (svc : Services) : Store :=
  ((s.set 99 (r.packet (newTime a b c d e svc))).set 151 (.ref 99 [7,7])).set 150 unitVal

def refreshBlock : Code := ⟨[(⟨99,[.field 7,.field 7,.field 5]⟩,.use (.at ⟨146,[]⟩)),
    (⟨151,[]⟩,.ref ⟨99,[.field 7,.field 7]⟩)],.call ⟨150,[]⟩ "Timings::refresh_total" [.at ⟨151,[]⟩] 97⟩

def midRefresh (k : Store) (r : Shell) (a b c d e new prior : Nat) : Store :=
  (k.set 99 (r.packet (beforeTime a b c d e new prior))).set 151 (.ref 99 [7,7])

theorem refresh_assign (w : World) (k : Store) (r : Shell)
    (a b c d e old prior new : Nat) (live : k 99 = r.packet (beforeTime a b c d e old prior))
    (elapsed : k 146 = .nat new) :
    assignAll w k refreshBlock.body = some (midRefresh k r a b c d e new prior) := by
  change assignAll w k [(⟨99,[.field 7,.field 7,.field 5]⟩,.use (.at ⟨146,[]⟩)),
      (⟨151,[]⟩,.ref ⟨99,[.field 7,.field 7]⟩)] = _
  simp [assignAll,Rhs.eval,Arg.eval,load,locate,walk,store,put,sub,live,elapsed,Store.set,midRefresh,beforeTime,Shell.packet,Refresh.timings]

theorem refresh_call (cli img : Array String) (svc : Services) (t : Store) (r : Shell)
    (a b c d e prior : Nat) (live : t 99 = r.packet (beforeTime a b c d e (rendering svc) prior))
    (layout : BaseReport.refreshLayout img = true) (capture : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (fit : Refresh.total a b c d e (rendering svc) < 2^128) :
    (world cli img svc).call "Timings::refresh_total" [.ref 99 [7,7]] t =
      some (unitVal,t.set 99 (r.packet (newTime a b c d e svc))) := by
  let time := beforeTime a b c d e (rendering svc) prior
  have timeEq : BaseReport.refreshValue img time = some (newTime a b c d e svc) :=
    refresh_exact capture typed a b c d e (rendering svc) (.nat prior) fit
  change (do
    guard (BaseReport.refreshLayout img)
    let cur ← sub (t 99) [7,7]
    let next ← BaseReport.refreshValue img cur
    let new ← put next (t 99) [7,7]
    return (unitVal,t.set 99 new)) = _
  have t99 : t 99 = r.packet time := live
  have atTime : sub (r.packet time) [7,7] = some time := rfl
  have written : put (newTime a b c d e svc) (r.packet time) [7,7] = some (r.packet (newTime a b c d e svc)) := rfl
  simp only [layout,guard,ite_true,Bind.bind,Option.bind_some,t99,atTime,timeEq,written]
  rfl

/-- General checked call continuation, keeping the large world opaque. -/
theorem call_next {w : World} {s t u : Store} {dst : Loc} {name : String} {args : List Arg} {values : List Val} {n : Nat} {v : Val}
    (read : args.mapM (Arg.eval w s) = some values) (called : w.call name values s = some (v,t))
    (written : store t dst v = some u) :
    (End.call dst name args n).next w s = some (n,u) := by
  change (do let xs ← args.mapM (Arg.eval w s)
             let (v,t) ← w.call name xs s
             let u ← store t dst v
             return (n,u)) = _
  simp only [Bind.bind,read,Option.bind_some,called,written]
  rfl

theorem refresh_step_raw (cli img : Array String) (svc : Services) (k : Store) (r : Shell)
    (a b c d e old prior : Nat) (live : k 99 = r.packet (beforeTime a b c d e old prior))
    (elapsed : k 146 = .nat (rendering svc))
    (layout : BaseReport.refreshLayout img = true) (capture : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (fit : Refresh.total a b c d e (rendering svc) < 2^128) :
    advance (world cli img svc) refreshBlock k = some (97,s97 k r a b c d e svc) := by
  let t := midRefresh k r a b c d e (rendering svc) prior
  have assigned : assignAll (world cli img svc) k refreshBlock.body = some t := refresh_assign (world cli img svc) k r a b c d e old prior _ live elapsed
  have called := refresh_call cli img svc t r a b c d e prior rfl layout capture typed fit
  have read : [Arg.at ⟨151,[]⟩].mapM (Arg.eval (world cli img svc) t) = some [.ref 99 [7,7]] := rfl
  have same : (t.set 99 (r.packet (newTime a b c d e svc))).set 150 unitVal = s97 k r a b c d e svc := by
    funext j
    by_cases h99 : j = 99 <;> simp [t,midRefresh,s97,Store.set,h99]
  have written : store (t.set 99 (r.packet (newTime a b c d e svc))) ⟨150,[]⟩ unitVal =
      some (s97 k r a b c d e svc) := by rw [← same]; rfl
  have next := call_next (name:="Timings::refresh_total") (n:=97) read called written
  unfold advance
  rw [assigned,Option.bind_some]
  change (End.call ⟨150,[]⟩ "Timings::refresh_total" [.at ⟨151,[]⟩] 97).next (world cli img svc) t = _
  exact next

theorem refresh_step (cli img : Array String) (svc : Services) (s : Store) (r : Shell)
    (a b c d e old prior : Nat) (draft : String)
    (layout : BaseReport.refreshLayout img = true) (capture : BaseReport.refreshCapture.check img = true)
    (typed : Refresh.admitted Refresh.text = true)
    (fit : Refresh.total a b c d e (rendering svc) < 2^128) :
    advance (world cli img svc) runnerCode[96] (afterClock s r a b c d e old prior draft svc) =
      some (97,s97 (afterClock s r a b c d e old prior draft svc) r a b c d e svc) := by
  rw [show runnerCode[96] = refreshBlock from rfl]
  exact refresh_step_raw cli img svc _ r a b c d e old prior rfl rfl layout capture typed fit

end RegexRel.OneReader.RelationCliJson
