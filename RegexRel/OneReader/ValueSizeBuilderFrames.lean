import RegexRel.OneReader.ValueCallOverlay
import RegexRel.OneReader.MatchSizeBuilderCalls

/-! Actual required_states and from_expr frames. Input adaptation is part of
the existing value bridge; the first-party result is computed by the pinned
body, never provided as a packet. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ValueMemory (Frame CallRegistry RegistryFit Memory)
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def sizeBuilderNames (name : String) : Bool :=
  name == "required_states" || name == "Nfa::from_expr"

def selectSizeBuilderFrame (img : Array String) (sf B R d bf sizeId buildId : Nat)
    (name : String) (args : List Val) (s : Store) : Option Frame :=
  match name,args with
  | "required_states",[.ref 6 [],.nat cap] => do
    let (tree,_) ← FrontendValueAdapter.adapt 100 [] (s 6)
    guard (SizeRec.check img && cap < SizeRec.word)
    let base := Store.set (fun _ => .released) 100 tree
    return ⟨sizeId,SizeRec.requiredCode,2,0,SizeRec.frame base [.ref 100 [],.nat cap],
      fun out => some (out 0,s)⟩
  | "Nfa::from_expr",[.ref 6 []] => do
    let (_,tree) ← FrontendValueAdapter.adapt 100 [] (s 6)
    guard (BuilderEntry.check img)
    return ⟨buildId,BuilderEntry.code,bf,0,BuilderEntry.frame tree,fun out => some (out 0,s)⟩
  | _,_ => none

theorem selectSizeBuilderFrame_call (base : World) (world : Nat → World)
    (img : Array String) (sf B R d bf sizeId buildId : Nat)
    (sizeWorld : world sizeId = SizeRec.world sf)
    (buildWorld : world buildId = BuilderEntry.world (BuilderEntry.fullCall img B R d))
    (name : String) (args : List Val) (s : Store) (f : Frame)
    (sel : selectSizeBuilderFrame img sf B R d bf sizeId buildId name args s = some f) :
    sizeBuilderNames name = true ∧
      (install base img sf B R d bf).call name args s = f.invoke world := by
  unfold selectSizeBuilderFrame at sel
  split at sel
  next cap =>
    cases adapted : FrontendValueAdapter.adapt 100 [] (s 6) with
    | none => simp [adapted] at sel
    | some pair =>
      rcases pair with ⟨tree,other⟩
      by_cases gate : (SizeRec.check img && decide (cap < SizeRec.word)) = true
      · simp [adapted,gate,guard] at sel
        subst f
        refine ⟨rfl,?_⟩
        have ok := Bool.and_eq_true_iff.mp gate
        have width : cap < SizeRec.word := of_decide_eq_true ok.2
        simp [install,requiredRaw,adapted,ok.1,width,guard,Frame.invoke,sizeWorld,SizeRec.invoke]
        let result := run (SizeRec.world sf) SizeRec.requiredCode 2 0
          (SizeRec.frame (Store.set (fun _ => Val.released) 100 tree) [.ref 100 [],.nat cap])
        change result.map (fun out => (out 0,s)) = result.bind (fun out => some (out 0,s))
        cases result <;> rfl
      · simp [adapted,gate,guard] at sel
  next =>
    cases adapted : FrontendValueAdapter.adapt 100 [] (s 6) with
    | none => simp [adapted] at sel
    | some pair =>
      rcases pair with ⟨other,tree⟩
      by_cases gate : BuilderEntry.check img = true
      · simp [adapted,gate,guard] at sel
        subst f
        refine ⟨rfl,?_⟩
        simp [install,builderRaw,adapted,BuilderEntry.runEntry,gate,Frame.invoke,buildWorld]
        cases run (BuilderEntry.world (BuilderEntry.fullCall img B R d)) BuilderEntry.code bf 0
          (BuilderEntry.frame tree) <;> rfl
      · simp [adapted,gate,guard] at sel
  next _ _ _ => contradiction

theorem sizeBuilderFrame_fallback (base : World) (img : Array String) (sf B R d bf : Nat)
    (name : String) (args : List Val) (s : Store)
    (outside : sizeBuilderNames name = false) :
    (install base img sf B R d bf).call name args s = base.call name args s := by
  have a : name ≠ "required_states" := by intro h; subst name; contradiction
  have b : name ≠ "Nfa::from_expr" := by intro h; subst name; contradiction
  exact unrelated_call base img sf B R d bf name args s a b

variable {State Ref : Type}
def sizeBuilderRegistry (r : CallRegistry State) (baseId sizeId buildId : Nat)
    (img : Array String) (sf B R d bf : Nat) : CallRegistry State :=
  r.overlay baseId (install (r.world baseId) img sf B R d bf)
    sizeBuilderNames (selectSizeBuilderFrame img sf B R d bf sizeId buildId)

theorem sizeBuilderRegistry_fit {m : Memory State Ref} {r : CallRegistry State}
    (fit : RegistryFit m r) (baseId sizeId buildId : Nat) (img : Array String) (sf B R d bf : Nat)
    (sizeWorld : r.world sizeId = SizeRec.world sf)
    (buildWorld : r.world buildId = BuilderEntry.world (BuilderEntry.fullCall img B R d)) :
    RegistryFit m (sizeBuilderRegistry r baseId sizeId buildId img sf B R d bf) :=
  fit.overlay _ _ _ _
    (fun name args s f _ sel => (selectSizeBuilderFrame_call (r.world baseId) r.world img sf B R d bf
      sizeId buildId sizeWorld buildWorld name args s f sel).2)
    (sizeBuilderFrame_fallback (r.world baseId) img sf B R d bf)

end RegexRel.OneReader.MatchSizeBuilderCalls
