import RegexRel.OneReader.MatchSizeRefusalCall

namespace RegexRel.OneReader.MatchSizeRefusal
open ParserOuter MatchParserRefusal
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open SourceMatch.Size
open RustAstAdapter (Expr)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def baseWithZero (base : World) : World :=
  { base with const := fun n => if n = "std::time::Duration::ZERO" then some (.nat 0) else base.const n }

def sizeWorld (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (sf B R depth bf : Nat) : World :=
  MatchSizeBuilderCalls.install (installRefusal (baseWithZero base) img r enc cfg form) img sf B R depth bf

def reportValue (r : Runtime) (enc : Value → Val) (cfg : NativeConfig) (why : Refusal) (parse : Nat) : Val :=
  BuildRefusal.shaped r enc (input cfg (kindOf why) 0 parse 0) (.node "Some" [.str "regex"]) (.node "None" [])

theorem refusalTag (why : Refusal) :
    SizeRec.outcome (.error why) = .node "Err" [BuilderErrorMessage.tag (kindOf why)] := by cases why <;> rfl

@[simp] theorem zero (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (sf B R depth bf : Nat) :
    (sizeWorld base img r enc cfg form sf B R depth bf).const "std::time::Duration::ZERO" = some (.nat 0) := rfl

theorem sizeWorld_report {img : Array String} (gate : BuildRefusal.gate img = true)
    (base : World) (r : Runtime) (enc : Value → Val) (cfg : NativeConfig) (form : ConfigForm)
    (sf B R depth bf : Nat) (why : Refusal) (parse : Nat) (fits : parse < 2^128) (s : Store)
    (config : s 70 = form.packet cfg) (owner : s 71 = .node "AutomataBackend" []) :
    (sizeWorld base img r enc cfg form sf B R depth bf).call "build_refusal_report"
      [.node "Match" [],.str "regex",BuilderErrorMessage.tag (kindOf why),counts 0,.ref 70 [],times parse 0,matchReceiver] s =
      some (reportValue r enc cfg why parse,s.set 74 (BuildRefusal.expectedLog r enc)) := by
  have fit : parse+0 < 2^128 := by simpa using fits
  simp [sizeWorld,MatchSizeBuilderCalls.install,installedRefusal_exact gate _ r enc cfg form _ 0 parse 0 fit s config owner,
    reportValue]

@[simp] theorem sizeWorld_drop (base : World) (img : Array String) (r : Runtime) (enc : Value → Val)
    (cfg : NativeConfig) (form : ConfigForm) (sf B R depth bf : Nat) (s : Store) (expr : Val) :
    (sizeWorld base img r enc cfg form sf B R depth bf).call "@drop" [.ref 6 [],expr] s =
      some (.node "()" [],s.set 73 (MatchRoute.record (s 73) 6 expr)) := rfl

structure Fields (cfg : NativeConfig) (form : ConfigForm) (parse : Nat) (expr history : Val) (s : Store) : Prop where
  ref : s 3 = .ref 70 []
  backend : s 4 = matchReceiver
  expr : s 6 = expr
  elapsed : s 22 = .nat parse
  cfg : s 70 = form.packet cfg
  owner : s 71 = .node "AutomataBackend" []
  history : s 73 = history
  worker : s 94 = noWorker

def Exit (r : Runtime) (enc : Value → Val) (cfg : NativeConfig) (why : Refusal) (parse : Nat)
    (expr history : Val) (s : Store) : Prop :=
  s 0 = .node "Ok" [reportValue r enc cfg why parse] ∧ s 6 = .released ∧
    s 73 = MatchRoute.record history 6 expr ∧ s 74 = BuildRefusal.expectedLog r enc ∧ s 94 = noWorker

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      dropArgs,finishDrop,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

/-- Complete original bb14→bb16→bb33→bb34 size-refusal suffix.
The actual report-local journal and caller's expression destruction are
both retained; no graph builder, budget or worker call is reached. -/
theorem sizeSuffix {img : Array String} (gate : BuildRefusal.gate img = true)
    (base : World) (r : Runtime) (enc : Value → Val) (cfg : NativeConfig) (form : ConfigForm)
    (sf B R depth bf : Nat) (why : Refusal) (parse : Nat) (fits : parse < 2^128)
    (s : Store) (expr history : Val) (fields : Fields cfg form parse expr history s)
    (refused : s 24 = SizeRec.outcome (.error why)) :
    Returns (sizeWorld base img r enc cfg form sf B R depth bf) MatchRoute.coreCode 14 s
      (Exit r enc cfg why parse expr history) := by
  obtain ⟨ref,backend,owned,elapsed,conf,owner,hist,worker⟩ := fields
  have called (t : Store) (cfgReady : t 70 = form.packet cfg) (ownerReady : t 71 = .node "AutomataBackend" []) :=
    sizeWorld_report gate base r enc cfg form sf B R depth bf why parse fits t cfgReady ownerReady
  have tag : s 24 = .node "Err" [BuilderErrorMessage.tag (kindOf why)] := refused.trans (refusalTag why)
  refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      dropArgs,finishDrop,tag,ref,backend,elapsed]
    rw [show Val.node "" [.nat 0,.node "None" []] = counts 0 from rfl,
        show Val.node "" [.nat parse,.nat 0] = times parse 0 from rfl, called]
    all_goals first | rfl | simp [conf,owner]) ?_
  go []
  go [owned,hist]
  refine Returns.done rfl rfl rfl ?_
  simp [Exit,owned,hist,worker]

theorem configShape (cfg : NativeConfig) (form : ConfigForm) :
    ∃ a rest, form.packet cfg = MatchRoute.config a cfg.cap.toNat rest := by
  rw [← form_nativeCfg]
  unfold nativeParserCfg ParserAtomLeaves.leafCfg MatchRoute.config
  exact ⟨_,_,rfl⟩

/-- Join the already-proved actual required_states call and discriminant at
bb12/13 to the full captured refusal suffix. Only the independent size
model's refusal case (and a numeric fuel bound) is supplied, not the
compiled callee answer or a report. -/
theorem sizeFrom12 {img : Array String} (reportGate : BuildRefusal.gate img = true)
    (sizeGate : SizeRec.check img = true) (base : World)
    (okTag : base.tagNumber "Ok" = 0) (errTag : base.tagNumber "Err" = 1)
    (r : Runtime) (enc : Value → Val) (cfg : NativeConfig) (form : ConfigForm)
    (fuel B R depth bf : Nat) (why : Refusal) (parse : Nat) (fits : parse < 2^128)
    (s : Store) (tree : Expr) (history : Val) (fields : Fields cfg form parse (ParserGroup.modelValue tree) history s)
    (small : cfg.cap.toNat < SizeRec.word) (enough : 2*sizeOf tree+1 ≤ fuel)
    (refused : required tree cfg.cap.toNat = .error why) :
    Returns (sizeWorld base img r enc cfg form (fuel+1) B R depth bf) MatchRoute.coreCode 12 s
      (Exit r enc cfg why parse (ParserGroup.modelValue tree) history) := by
  obtain ⟨a,rest,shape⟩ := configShape cfg form
  let t := MatchSizeBuilderCalls.requiredAfter s cfg.cap.toNat (SizeRec.outcome (.error why))
  let base' := installRefusal (baseWithZero base) img r enc cfg form
  have h12 := MatchSizeBuilderCalls.required_edge (w:=base') fields.expr a
    cfg.cap.toNat fuel B R depth bf rest fields.ref (fields.cfg.trans shape) sizeGate small enough
  rw [refused] at h12
  have t24 : t 24 = SizeRec.outcome (.error why) := by simp [t,MatchSizeBuilderCalls.requiredAfter]
  have h13 := MatchSizeBuilderCalls.size_branch (w:=base') (img:=img) (.error why) t24 (fuel+1)
    B R depth bf (show base'.tagNumber "Ok" = 0 from okTag) (show base'.tagNumber "Err" = 1 from errTag)
  refine Returns.back rfl (by simp) h12 ?_
  refine Returns.back rfl (by simp) h13 ?_
  apply sizeSuffix reportGate base r enc cfg form (fuel+1) B R depth bf why parse fits _ _ history
  · obtain ⟨ref,backend,expr,elapsed,conf,owner,hist,worker⟩ := fields
    constructor <;> simp [t,MatchSizeBuilderCalls.requiredAfter,MatchSizeBuilderCalls.requiredFrame, *]
  · simp [t,MatchSizeBuilderCalls.requiredAfter]

end RegexRel.OneReader.MatchSizeRefusal
