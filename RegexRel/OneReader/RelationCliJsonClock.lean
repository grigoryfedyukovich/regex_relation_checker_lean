import RegexRel.OneReader.RelationCliJsonPrelude

namespace RegexRel.OneReader.RelationCliJson
open RelationCli (runnerBody runnerCode)
open MatchWorkerBoundary (runUntil)
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

/-- Raw caller report shell; no status or timing is replaced by the
harness. Only the live timing place changes in the continuation. -/
structure Shell where
  a : Val
  b : Val
  c : Val
  d : Val
  status : Val
  witness : Val
  diagnostic : Val
  p : Val
  q : Val
  x : Val
  y : Val
  z : Val
  u : Val
  v : Val
  semantics : Val

def Shell.packet (r : Shell) (time : Val) : Val :=
  .node "Report" [r.a,r.b,r.c,r.d,r.status,r.witness,r.diagnostic,
    .node "Statistics" [r.p,r.q,r.x,r.y,r.z,r.u,r.v,time],r.semantics]

def s88 (s : Store) (r : Shell) (a b c d e old prior : Nat) : Store :=
  prelude s (r.packet (beforeTime a b c d e old prior))
def s89 (s : Store) (old prior : Nat) (svc : Services) : Store :=
  (clockRecord ((s.set 135 (.nat old)).set 136 (.nat prior)) "RenderStart" svc.start).set 137 (startValue svc.start)
def s90 (s : Store) (draft : String) : Store := (s.set 142 (.ref 99 [])).set 141 (ok (.str draft))
def s91 (s : Store) (draft : String) : Store := s.set 140 (ok (.str draft))
def s92 (s : Store) (draft : String) : Store := s.set 139 (cont (.str draft))
def s93 (s : Store) := s.set 143 (.nat 0)
def s95 (s : Store) (draft : String) (svc : Services) : Store :=
  let t := ((s.set 145 (.str draft)).set 138 (.str draft)).set 149 (.ref 137 [])
  (clockRecord t "RenderFinish" svc.finish).set 148 (.nat (rendering svc))
def s96 (s : Store) (svc : Services) : Store := (s.set 147 (.ref 148 [])).set 146 (.nat (rendering svc))
def afterClock (s : Store) (r : Shell) (a b c d e old prior : Nat) (draft : String) (svc : Services) : Store :=
  s96 (s95 (s93 (s92 (s91 (s90 (s89 (s88 s r a b c d e old prior) old prior svc) draft) draft) draft)) draft svc) svc

theorem clock_exact (cli img : Array String) (svc : Services) (s : Store) (r : Shell)
    (a b c d e old prior : Nat) (draft : String)
    (serialized : svc.serialize (r.packet (beforeTime a b c d e old prior)) = some draft)
    (ordered : svc.start ≤ svc.finish) (fit : rendering svc < 2^128) :
    runUntil (world cli img svc) runnerCode 125 20 88 (s88 s r a b c d e old prior) =
      runUntil (world cli img svc) runnerCode 125 13 96 (afterClock s r a b c d e old prior draft svc) := by
  let w := world cli img svc
  let k88 := s88 s r a b c d e old prior
  let k89 := s89 k88 old prior svc
  let k90 := s90 k89 draft
  let k91 := s91 k90 draft
  let k92 := s92 k91 draft
  let k93 := s93 k92
  let k95 := s95 k93 draft svc
  let k96 := s96 k95 svc
  have m88 : advance w runnerCode[88] k88 = some (89,k89) := rfl
  rw [until_step (code:=runnerCode) (p:=88) (fuel:=19) (by decide) rfl m88]
  have m89 : advance w runnerCode[89] k89 = some (90,k90) := by
    let t := k89.set 142 (.ref 99 [])
    have assigned : assignAll w k89 runnerCode[89].body = some t := rfl
    unfold advance
    rw [assigned]
    have callEq : w.call "serde_json::to_string_pretty::<regexrel::Report>" [.ref 99 []] t = some (ok (.str draft),t) := by
      change (do
        let text ← svc.serialize (r.packet (beforeTime a b c d e old prior))
        return (ok (.str text),t)) = _
      rw [serialized]
      rfl
    change (w.call "serde_json::to_string_pretty::<regexrel::Report>" [.ref 99 []] t).bind _ = _
    rw [callEq]
    rfl
  rw [until_step (code:=runnerCode) (p:=89) (fuel:=18) (by decide) rfl m89]
  have m90 : advance w runnerCode[90] k90 = some (91,k91) := rfl
  rw [until_step (code:=runnerCode) (p:=90) (fuel:=17) (by decide) rfl m90]
  have m91 : advance w runnerCode[91] k91 = some (92,k92) := rfl
  rw [until_step (code:=runnerCode) (p:=91) (fuel:=16) (by decide) rfl m91]
  have m92 : advance w runnerCode[92] k92 = some (93,k93) := rfl
  rw [until_step (code:=runnerCode) (p:=92) (fuel:=15) (by decide) rfl m92]
  have m93 : advance w runnerCode[93] k93 = some (95,k95) := by
    let t := ((k93.set 145 (.str draft)).set 138 (.str draft)).set 149 (.ref 137 [])
    have assigned : assignAll w k93 runnerCode[93].body = some t := rfl
    unfold advance
    rw [assigned]
    have callEq : w.call "Instant::elapsed" [.ref 137 []] t = some (.nat (rendering svc),clockRecord t "RenderFinish" svc.finish) := by
      change (do
        guard (svc.start == svc.start && decide (svc.start ≤ svc.finish))
        return (Val.nat (rendering svc),clockRecord t "RenderFinish" svc.finish) : Option (Val × Store)) = _
      simp [ordered,guard]
    change (w.call "Instant::elapsed" [.ref 137 []] t).bind _ = _
    rw [callEq]
    rfl
  rw [until_step (code:=runnerCode) (p:=93) (fuel:=14) (by decide) rfl m93]
  have m95 : advance w runnerCode[95] k95 = some (96,k96) := by
    let t := k95.set 147 (.ref 148 [])
    have assigned : assignAll w k95 runnerCode[95].body = some t := rfl
    unfold advance
    rw [assigned]
    have callEq : w.call "Duration::as_millis" [.ref 148 []] t = some (.nat (rendering svc),t) := by
      change (do
        guard (decide (rendering svc < 2^128))
        return (Val.nat (rendering svc),t) : Option (Val × Store)) = _
      simp [show rendering svc < 340282366920938463463374607431768211456 from fit,guard]
    change (w.call "Duration::as_millis" [.ref 148 []] t).bind _ = _
    rw [callEq]
    rfl
  rw [until_step (code:=runnerCode) (p:=95) (fuel:=13) (by decide) rfl m95]
  rfl

end RegexRel.OneReader.RelationCliJson
