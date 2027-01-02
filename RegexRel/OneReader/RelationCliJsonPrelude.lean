import RegexRel.OneReader.RelationCliJsonWorld

namespace RegexRel.OneReader.RelationCliJson
open RelationCli (runnerBody runnerCode)
open MatchWorkerBoundary (runUntil)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem until_step {w code target p q s t c fuel}
    (ne : p ≠ target) (at_ : code[p]? = some c) (moved : advance w c s = some (q,t)) :
    runUntil w code target (fuel+1) p s = runUntil w code target fuel q t := by
  simp only [runUntil,ne,ite_false,Bind.bind,at_,Option.bind_some,moved]

def prelude (s : Store) (r : Val) : Store :=
  s |>.set 101 (ok r) |>.set 100 (cont r) |>.set 131 (.nat 0) |>.set 133 r |>.set 99 r |>.set 134 (.bool true)

theorem prelude_exact (cli img : Array String) (e : Services) (s : Store) (r : Val)
    (report : s 102 = ok r) (json : sub (s 1) [6] = some (.bool true)) :
    runUntil (world cli img e) runnerCode 125 24 83 s =
      runUntil (world cli img e) runnerCode 125 20 88 (prelude s r) := by
  let w := world cli img e
  let a := s.set 101 (ok r)
  have step83 : advance w runnerCode[83] s = some (84,a) := by
    change ((do
      let v ← load s ⟨102,[]⟩
      w.call "Result::<regexrel::Report, AnalyzeError>::map_err::<(u8, std::string::String), fn(AnalyzeError) -> (u8, std::string::String) {render_analysis_error}>"
        [v,.node "Function" [.str "render_analysis_error"]] s).bind (fun (v,t) => some (84,t.set 101 v))) = _
    have value : load s ⟨102,[]⟩ = some (ok r) := by simp [load,locate,walk,sub,report]
    rw [value]
    rfl
  rw [until_step (code:=runnerCode) (p:=83) (fuel:=23) (by decide) rfl step83]
  let b := a.set 100 (cont r)
  have step84 : advance w runnerCode[84] a = some (85,b) := rfl
  rw [until_step (code:=runnerCode) (p:=84) (fuel:=22) (by decide) rfl step84]
  let c := b.set 131 (.nat 0)
  have step85 : advance w runnerCode[85] b = some (86,c) := rfl
  rw [until_step (code:=runnerCode) (p:=85) (fuel:=21) (by decide) rfl step85]
  have step86 : advance w runnerCode[86] c = some (88,prelude s r) := by
    have atCli : load (((c.set 133 r).set 99 r)) ⟨1,[.field 6]⟩ = some (.bool true) := by
      simpa [c,b,a,load,locate,walk,Store.set] using json
    have assigned : assignAll w c runnerCode[86].body = some (prelude s r) := by
      change assignAll w c [(⟨133,[]⟩,.use (.at ⟨100,[.variant "Continue",.field 0]⟩)),(⟨99,[]⟩,.use (.at ⟨133,[]⟩)),(⟨134,[]⟩,.use (.at ⟨1,[.field 6]⟩))] = _
      have a0 : load c ⟨100,[.variant "Continue",.field 0]⟩ = some r := rfl
      have a1 : load (c.set 133 r) ⟨133,[]⟩ = some r := rfl
      simp only [assignAll,List.foldlM_cons,List.foldlM_nil,Rhs.eval,Arg.eval,a0,Option.bind_some]
      have put0 : store c ⟨133,[]⟩ r = some (c.set 133 r) := rfl
      rw [put0]
      have put1 : store (c.set 133 r) ⟨99,[]⟩ r = some ((c.set 133 r).set 99 r) := rfl
      simp only [Bind.bind,Option.bind_some,a1,put1,atCli]
      rfl
    unfold advance
    rw [assigned]
    rfl
  rw [until_step (code:=runnerCode) (p:=86) (fuel:=20) (by decide) rfl step86]

end RegexRel.OneReader.RelationCliJson
