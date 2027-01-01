import RegexRel.OneReader.MatchSizeBuilderEdges
import RegexRel.OneReader.ParserAtomNextReportCall

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter
open SourceMatch.Size SourceMatch.Trust BuilderRec BuilderRecRepeat
open RustNfaArena RustNfaCompile
open RustAstAdapter (Expr)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

/-- A checked prefix stops at the last requested pc; every earlier pc is
actually advanced and its successor is compared. It cannot skip a call or
select a different branch when the supplied path is wrong. -/
def follow (w : World) (code : List Code) (pcs : List Nat) (s : Store) : Option Store :=
  match pcs with
  | [] | [_] => some s
  | p::q::rest => do
    let c ← code[p]?
    let (next,t) ← advance w c s
    guard (next == q)
    follow w code (q::rest) t
termination_by pcs.length

theorem follow_step {w : World} {code : List Code} {p q : Nat} {s t : Store} {c : Code}
    (found : code[p]? = some c) (moved : advance w c s = some (q,t)) (rest : List Nat) :
    follow w code (p::q::rest) s = follow w code (q::rest) t := by
  rw [follow]
  simp [found,moved,guard]

theorem follow_last (w : World) (code : List Code) (p : Nat) (s : Store) :
    follow w code [p] s = some s := by rw [follow]

def frontendWorld (e : MatchRoute.Calls) (img : Array String) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (sf B R d bf : Nat) :=
  install (installReportParser (MatchRoute.world e) img pb cfg form) img sf B R d bf

def prefixRun (img : Array String) (e : MatchRoute.Calls) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (sf B R d bf : Nat)
    (s : Store) (pattern input : String) (backend : Val) (pcs : List Nat) : Option Store := do
  guard (MatchRoute.check img)
  let code ← compile MatchRoute.coreText
  follow (frontendWorld e img pb cfg form sf B R d bf) code pcs
    (MatchRoute.initial s (.str pattern) (.str input) (form.packet cfg) backend)

def started (s : Store) : Store := s.set 5 (.node "Instant" [])
def parsedAt (s : Store) (expr : Val) : Store := s.set 7 (.node "Ok" [expr])
def acceptedAt (s : Store) : Store := s.set 8 (.nat 0)
def timedAt (s : Store) (expr dur : Val) : Store :=
  (((s.set 9 expr).set 6 expr).set 23 (.ref 5 [])).set 22 dur
def sizeStart (s : Store) (expr dur : Val) : Store :=
  timedAt (acceptedAt (parsedAt (started s) expr)) expr dur

theorem configShape (cfg : NativeConfig) (form : ConfigForm) :
    ∃ a rest, form.packet cfg = MatchRoute.config a cfg.cap.toNat rest := by
  rw [← form_nativeCfg]
  unfold nativeParserCfg ParserAtomLeaves.leafCfg MatchRoute.config
  exact ⟨_,_,rfl⟩

/-- Actual Match core bb0 → bb1 → bb2 → bb5 → bb12. Both parser and
caller are checked. The only clock assumption here is the external
elapsed sample, not a first-party parse answer. -/
theorem parsedPrefix {img : Array String} {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    (callerGate : MatchRoute.check img = true) (parserGate : parserPublicGate img = true)
    (text : List String) (scope : SourceMatch.Scope.Canonical cfg text) (member : pattern ∈ text)
    (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (e : MatchRoute.Calls) (form : ConfigForm) (s : Store) (input : String) (backend : Val) :
    ∃ pb, ∀ sf B R d bf,
      prefixRun img e pb cfg form sf B R d bf s pattern input backend [0,1,2,5,12] =
        some (sizeStart (MatchRoute.initial s (.str pattern) (.str input) (form.packet cfg) backend)
          (ParserGroup.modelValue tree.expr) e.parseTime) := by
  obtain ⟨pb,hp⟩ := checkedReportParse_accepts parserGate cfg form text scope pattern member tree parsed
  refine ⟨pb,fun sf B R d bf => ?_⟩
  let t := MatchRoute.initial s (.str pattern) (.str input) (form.packet cfg) backend
  let w := frontendWorld e img pb cfg form sf B R d bf
  let expr := ParserGroup.modelValue tree.expr
  have h0 : advance w MatchRoute.coreCode[0] t = some (1,started t) := by
    simp [w,frontendWorld,install,installReportParser,MatchRoute.world,advance,MatchRoute.coreCode,
      assignAll,End.next,load,store,locate,walk,sub,put,started]
  have h1 : advance w MatchRoute.coreCode[1] (started t) = some (2,parsedAt (started t) expr) := by
    simp [w,frontendWorld,install,installReportParser,MatchRoute.world,advance,MatchRoute.coreCode,
      assignAll,End.next,Arg.eval,load,store,locate,walk,sub,put,started,parsedAt,t,MatchRoute.initial,hp,expr]
  have h2 : advance w MatchRoute.coreCode[2] (parsedAt (started t) expr) =
      some (5,acceptedAt (parsedAt (started t) expr)) := by
    simp [w,frontendWorld,install,installReportParser,MatchRoute.world,advance,MatchRoute.coreCode,
      assignAll,End.next,Arg.eval,Rhs.eval,load,store,locate,walk,sub,put,truth,parsedAt,acceptedAt]
  have h5 : advance w MatchRoute.coreCode[5] (acceptedAt (parsedAt (started t) expr)) =
      some (12,sizeStart t expr e.parseTime) := by
    simp [w,frontendWorld,install,installReportParser,MatchRoute.world,advance,MatchRoute.coreCode,
      assignAll,End.next,Arg.eval,Rhs.eval,load,store,locate,walk,sub,put,truth,parsedAt,acceptedAt,timedAt,sizeStart]
  have compiled := callerGate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at compiled
  unfold prefixRun
  rw [callerGate,compiled.2.1]
  change follow w MatchRoute.coreCode [0,1,2,5,12] t = some (sizeStart t expr e.parseTime)
  rw [follow_step (by rfl) h0,follow_step (by rfl) h1,follow_step (by rfl) h2,follow_step (by rfl) h5,follow_last]

/-- Actual successful size path: enter build timer bb15, then the actual
from_expr call at bb17, stopping with the raw graph in the caller store.
Only an arbitrary *initial* store and the reachable size result are used. -/
theorem sizedToBuilt {img : Array String} {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    {n : Nat} (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (sized : required tree.expr cfg.cap.toNat = .ok n) (small : cfg.cap.toNat ≤ 2^20)
    (entryGate : BuilderEntry.check img = true) (builderGate : repeatGate img = true)
    (e : MatchRoute.Calls) (pb : PublicParserBudget) (form : ConfigForm) (sf extra : Nat) (s : Store)
    (held : s 6 = ParserGroup.modelValue tree.expr) (count : s 24 = SizeRec.outcome (.ok n)) :
    follow (frontendWorld e img pb cfg form sf (bodyFuel tree.expr).1 (bodyFuel tree.expr).2
      (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra)) MatchRoute.coreCode [15,17,18] s =
      (SourceMatch.Build.run (ArenaPlan.reserve tree) tree).map (fun g =>
        builderAfter ((s.set 28 (.nat n)).set 36 (.node "Instant" [])) (BuilderEntry.encodeNfa g)) := by
  let w := frontendWorld e img pb cfg form sf (bodyFuel tree.expr).1 (bodyFuel tree.expr).2
      (plan (ArenaPlan.reserve tree).wordMax tree.expr).depth (3+extra)
  let t := (s.set 28 (.nat n)).set 36 (.node "Instant" [])
  have h15 : advance w MatchRoute.coreCode[15] s = some (17,t) := by
    simp [w,frontendWorld,install,installReportParser,MatchRoute.world,advance,MatchRoute.coreCode,
      assignAll,End.next,Arg.eval,Rhs.eval,load,store,locate,walk,sub,put,count,SizeRec.outcome,SizeRec.ok,t]
  have retained : t 6 = ParserGroup.modelValue tree.expr := by simp [t,held]
  have hb := builder_edge (w:=installReportParser (MatchRoute.world e) img pb cfg form) retained parsed sized small entryGate builderGate sf extra
  change follow w MatchRoute.coreCode [15,17,18] s = _
  rw [follow_step (by rfl) h15]
  change advance w MatchRoute.coreCode[17] t = _ at hb
  cases built : SourceMatch.Build.run (ArenaPlan.reserve tree) tree with
  | none =>
    have bad : advance w MatchRoute.coreCode[17] t = none := by simpa [built] using hb
    rw [follow]
    change (advance w MatchRoute.coreCode[17] t).bind (fun (v : Nat × Store) => do
      guard (v.1 == 18)
      follow w MatchRoute.coreCode [18] v.2) = none
    rw [bad]
    rfl
  | some g =>
    have good : advance w MatchRoute.coreCode[17] t = some (18,builderAfter t (BuilderEntry.encodeNfa g)) := by
      simpa [built] using hb
    rw [follow_step (by rfl) good [],follow_last]
    rfl

end RegexRel.OneReader.MatchSizeBuilderCalls
