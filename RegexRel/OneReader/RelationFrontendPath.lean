import RegexRel.OneReader.RelationFrontendWorld
import RegexRel.OneReader.MatchPathRun

namespace RegexRel.OneReader.RelationFrontend
open ParserOuter
open MatchSizeBuilderCalls (follow follow_step follow_last)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- A finite path witness has an actual reached Store and checked advances
through every original captured block. It is not a path parameter of run. -/
def Reaches (w : World) (code : List Code) (pcs : List Nat) (s : Store) (P : Store → Prop) : Prop :=
  ∃ t, follow w code pcs s = some t ∧ P t

theorem Reaches.step {w code p q rest s P c t} (found : code[p]? = some c)
    (moved : advance w c s = some (q,t)) (tail : Reaches w code (q::rest) t P) :
    Reaches w code (p::q::rest) s P := by
  obtain ⟨u,ran,post⟩ := tail
  exact ⟨u,(follow_step found moved rest).trans ran,post⟩

theorem Reaches.stop {w code p s P} (h : P s) : Reaches w code [p] s P :=
  ⟨s,follow_last _ _ _ _,h⟩

theorem Reaches.post {w code pcs s P Q} (reached : Reaches w code pcs s P)
    (imp : ∀ t, P t → Q t) : Reaches w code pcs s Q := by
  obtain ⟨t,ran,h⟩ := reached
  exact ⟨t,ran,imp t h⟩

theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

macro "frontBlock" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Reaches.step rfl (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      truth,world,tagNumber,initialEmpty,initialBinary,configOwner,emptyPlan,binaryPlan,
      setSame,setOther,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | with_reducible rfl) ?_))

end RegexRel.OneReader.RelationFrontend
