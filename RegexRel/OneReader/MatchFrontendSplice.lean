import RegexRel.OneReader.MatchFrontendPrefix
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

/-- Checked call paths compose at the exact boundary PC without reexecuting
the last block or inserting an unchecked store. -/
theorem follow_splice (w : World) (code : List Code) (first : List Nat)
    (q : Nat) (rest : List Nat) (s : Store) :
    follow w code (first ++ q::rest) s =
      (follow w code (first ++ [q]) s).bind (follow w code (q::rest)) := by
  induction first generalizing s with
  | nil => simp [List.nil_append,follow_last]
  | cons p ps ih =>
    cases ps with
    | nil =>
      simp only [List.cons_append,List.nil_append]
      rw [follow,follow]
      simp [Option.bind_assoc,follow_last]
    | cons k ks =>
      simp only [List.cons_append]
      rw [follow,follow]
      cases hc : code[p]? with
      | none => rfl
      | some c =>
        cases ha : advance w c s with
        | none => simp [hc,ha]
        | some result =>
          obtain ⟨next,t⟩ := result
          by_cases h : next = k
          · simp [hc,ha,guard,h]
            exact ih t
          · simp [hc,ha,guard,h]

theorem prefix_splice (img : Array String) (e : MatchRoute.Calls) (pb : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (sf B R d bf : Nat) (s : Store)
    (pattern input : String) (backend : Val) (first : List Nat) (q : Nat) (rest : List Nat)
    (gate : MatchRoute.check img = true) :
    prefixRun img e pb cfg form sf B R d bf s pattern input backend (first ++ q::rest) =
      (prefixRun img e pb cfg form sf B R d bf s pattern input backend (first ++ [q])).bind
        (follow (frontendWorld e img pb cfg form sf B R d bf) MatchRoute.coreCode (q::rest)) := by
  have compiled := gate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at compiled
  simp only [prefixRun,gate,compiled.2.1]
  exact follow_splice _ _ _ _ _ _

def callerInitial (s : Store) (cfg : NativeConfig) (form : ConfigForm)
    (pattern input : String) (backend : Val) :=
    MatchRoute.initial s (.str pattern) (.str input) (form.packet cfg) backend

def beforeSize (e : MatchRoute.Calls) (s : Store) (cfg : NativeConfig) (form : ConfigForm)
    (pattern input : String) (backend : Val) (tree : Parsed) :=
    sizeStart (callerInitial s cfg form pattern input backend) (ParserGroup.modelValue tree.expr) e.parseTime

def afterSize (e : MatchRoute.Calls) (s : Store) (cfg : NativeConfig) (form : ConfigForm)
    (pattern input : String) (backend : Val) (tree : Parsed) :=
    requiredAfter (beforeSize e s cfg form pattern input backend tree) cfg.cap.toNat
      (SizeRec.outcome (required tree.expr cfg.cap.toNat))

/-- Actual caller prefix through b12: it executes parse and size and
returns the actual count/refusal packet with the live expression unchanged.
No callee result is passed to the runner. -/
theorem canonicalSizePrefix {img : Array String} {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    (callerGate : MatchRoute.check img = true) (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (e : MatchRoute.Calls) (form : ConfigForm) (s : Store) (input : String) (backend : Val) :
    ∃ pb, ∀ B R d bf,
      prefixRun img e pb cfg form (2*sizeOf tree.expr+2) B R d bf s pattern input backend [0,1,2,5,12,13] =
        some (afterSize e s cfg form pattern input backend tree) := by
  obtain ⟨pb,hp⟩ := parsedPrefix callerGate parserGate texts scope member parsed e form s input backend
  refine ⟨pb,fun B R d bf => ?_⟩
  let t := beforeSize e s cfg form pattern input backend tree
  have ref : t 3 = .ref 70 [] := by simp [t,beforeSize,sizeStart,timedAt,acceptedAt,parsedAt,started,callerInitial,MatchRoute.initial]
  have packet : t 70 = form.packet cfg := by simp [t,beforeSize,sizeStart,timedAt,acceptedAt,parsedAt,started,callerInitial,MatchRoute.initial]
  have held : t 6 = ParserGroup.modelValue tree.expr := by simp [t,beforeSize,sizeStart,timedAt]
  obtain ⟨a,rest,shape⟩ := configShape cfg form
  have width : cfg.cap.toNat < SizeRec.word := cfg.cap.toNat_lt
  have step := required_edge (w:=installReportParser (MatchRoute.world e) img pb cfg form)
    (img:=img) held a cfg.cap.toNat (2*sizeOf tree.expr+1) B R d bf rest ref (packet.trans shape)
    sizeGate width (Nat.le_refl _)
  have fuel : 2*sizeOf tree.expr+2 = (2*sizeOf tree.expr+1)+1 := by omega
  rw [fuel]
  rw [show [0,1,2,5,12,13] = [0,1,2,5] ++ 12::[13] by rfl,prefix_splice img e pb cfg form _ B R d bf s pattern input backend [0,1,2,5] 12 [13] callerGate]
  simp only [List.cons_append,List.nil_append,hp,Option.bind_some]
  exact (follow_step (by rfl) step [ ]).trans (follow_last _ _ _ _)

/-- Extend the exact parser and size prefix by the actual discriminant.
This gives the exact boundary on either error or success before any
builder or refusal-report service can be invoked. -/
theorem canonicalSizeBranch {img : Array String} {cfg : NativeConfig} {pattern : String} {tree : Parsed}
    (callerGate : MatchRoute.check img = true) (parserGate : parserPublicGate img = true)
    (sizeGate : SizeRec.check img = true) (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (member : pattern ∈ texts) (parsed : SourceMatch.Guarded.parse cfg pattern = .ok tree)
    (e : MatchRoute.Calls) (form : ConfigForm) (s : Store) (input : String) (backend : Val) :
    ∃ pb, ∀ B R d bf,
      let outcome := required tree.expr cfg.cap.toNat
      let pc := match outcome with | .ok _ => 15 | .error _ => 14
      let tag := match outcome with | .ok _ => 0 | .error _ => 1
      prefixRun img e pb cfg form (2*sizeOf tree.expr+2) B R d bf s pattern input backend
        [0,1,2,5,12,13,pc] =
        some ((afterSize e s cfg form pattern input backend tree).set 27 (.nat tag)) := by
  obtain ⟨pb,hp⟩ := canonicalSizePrefix callerGate parserGate sizeGate texts scope member parsed e form s input backend
  refine ⟨pb,fun B R d bf => ?_⟩
  dsimp only
  let t := afterSize e s cfg form pattern input backend tree
  have held : t 24 = SizeRec.outcome (required tree.expr cfg.cap.toNat) := by simp [t,afterSize,requiredAfter]
  cases result : required tree.expr cfg.cap.toNat with
  | error why =>
    rw [show [0,1,2,5,12,13,14] = [0,1,2,5,12] ++ 13::[14] by rfl,
      prefix_splice img e pb cfg form _ B R d bf s pattern input backend [0,1,2,5,12] 13 [14] callerGate]
    simp only [List.cons_append,List.nil_append,hp,Option.bind_some]
    have newer : t 24 = SizeRec.outcome (.error why) := held.trans (congrArg SizeRec.outcome result)
    have step := size_branch (w := installReportParser (MatchRoute.world e) img pb cfg form)
      (img:=img) (s:=t) (.error why) newer (2*sizeOf tree.expr+2) B R d bf rfl rfl
    exact (follow_step (by rfl) step []).trans (follow_last _ _ _ _)
  | ok n =>
    rw [show [0,1,2,5,12,13,15] = [0,1,2,5,12] ++ 13::[15] by rfl,
      prefix_splice img e pb cfg form _ B R d bf s pattern input backend [0,1,2,5,12] 13 [15] callerGate]
    simp only [List.cons_append,List.nil_append,hp,Option.bind_some]
    have newer : t 24 = SizeRec.outcome (.ok n) := held.trans (congrArg SizeRec.outcome result)
    have step := size_branch (w := installReportParser (MatchRoute.world e) img pb cfg form)
      (img:=img) (s:=t) (.ok n) newer (2*sizeOf tree.expr+2) B R d bf rfl rfl
    exact (follow_step (by rfl) step []).trans (follow_last _ _ _ _)

end RegexRel.OneReader.MatchSizeBuilderCalls
