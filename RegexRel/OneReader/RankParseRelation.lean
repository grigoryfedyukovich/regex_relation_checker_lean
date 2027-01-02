import RegexRel.OneReader.RankParseError
import RegexRel.OneReader.RelationDispatchBinaryParseRefusal

/-! The same reduction to one parser event for Empty and for failure
of the left operand of Overlap, Includes or Equivalent. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup.Early
open ClosedRegistry ParserOuter
open MatchRelA4Unsupported (FrontendError)
open RustSearchMachine (ProductQuery)
open RelationValidatorCaller (emptyCode binaryCode)
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false
attribute [local simp] RelationFrontend.setSame RelationFrontend.setOther

def relationStore (s : Store) (q : ProductQuery) : Store :=
  (s.set 7 (.nat (RelationFrontend.tagNumber (RelationClassifier.queryTag q)))).set 6 (.bool true)

def FirstError (w : World) (s : Store) (p : String) (e : FrontendError) : Prop :=
  w.call "parse" [.str p,.ref 994 []] s = some (.node "Err" [FrontendErrors.encoded e],s)

def Returned (w : World) (code : List Code) (fuel pc : Nat) (s : Store) (e : FrontendError)
    (old : Store) : Prop :=
  ∃ t, run w code fuel pc s = some t ∧ t 0 = Diagnostic.inputError e ∧
    t 990 = old 990 ∧ t 991 = old 991 ∧ t 992 = old 992 ∧ t 993 = old 993

private theorem previous {w : World} {code : List Code} {z : Code} {p q fuel : Nat} {s t : Store}
    {e : FrontendError} {old : Store}
    (at_ : code[p]? = some z) (step : advance w z s = some (q,t))
    (tail : Returned w code fuel q t e old) : Returned w code (fuel+1) p s e old := by
  unfold Returned
  rw [MatchSizeBuilderCalls.run_advance at_ step]
  exact tail

theorem relation_leaves (cfg : Setup) (d : Nat) (p : Portal) (rel : p.core.relation = true)
    (i : Nat) (position : (i = 20 || i = 35 || i = 6) = true)
    (e : FrontendError) (ordinary : e.kind ≠ .unsupported)
    (leaf : ErrorLeaf.gate cfg.img = true) (checked : errorLeafGate cfg.img = true) :
    let w := cfg.machine.eval (d+1) p.core
    (∀ t : Store, t i = .node "Err" [FrontendErrors.encoded e] → t 996 = .node "Unsupported" [] →
      w.call "<FrontendErrorKind as PartialEq>::eq" [.ref i [0,0],.ref 996 []] t =
      some (.bool false,t)) ∧
    (∀ t : Store, w.call "<FrontendError as Into<AnalyzeError>>::into" [FrontendErrors.encoded e] t =
      some (.node "Input" [FrontendErrors.encoded e],t)) := by
  intro w
  have calls (l : ErrorLeaf) (args : List Val) (t : Store) :
      w.call l.name args t = ErrorLeaf.reference cfg.img true args t l := by
    have direct : p.core.policy.child l.name = true := by cases p <;> cases l <;> rfl
    rw [ErrorLeaf.realizes leaf,← rel]
    exact cfg.error_call p l direct d args t
  obtain ⟨eqGate,intoGate⟩ := Bool.and_eq_true_iff.mp checked
  constructor
  · intro t stored promo
    have field : sub (.node "Err" [FrontendErrors.encoded e]) [0,0] = some (FrontendErrors.kindVal e.kind) := rfl
    have compare := checkedErrorKindEq_model eqGate e.kind .unsupported t
    rw [show "<FrontendErrorKind as PartialEq>::eq" = ErrorLeaf.kind.name from rfl,calls]
    simp [ErrorLeaf.reference,position,stored,promo,field,
      ← show FrontendErrors.kindVal .unsupported = .node "Unsupported" [] from rfl,compare,ordinary]
  · intro t
    rw [show "<FrontendError as Into<AnalyzeError>>::into" = ErrorLeaf.into.name from rfl,calls]
    simp [ErrorLeaf.reference,checkedErrorInto_model intoGate]

local macro "relStep" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine previous rfl (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,OneReader.load,OneReader.store,OneReader.locate,OneReader.walk,OneReader.sub,OneReader.put,End.next,truth,
      dropArgs,finishDrop,MatchRoute.initial, $h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem empty (cfg : Setup) (d extra : Nat) (s : Store) (p : String) (e : FrontendError)
    (ordinary : e.kind ≠ .unsupported)
    (leaf : ErrorLeaf.gate cfg.img = true) (checked : errorLeafGate cfg.img = true)
    (pattern : s 1 = .str p) (config : s 2 = .ref 994 []) (promo : s 996 = .node "Unsupported" []) :
    let w := cfg.machine.eval (d+1) Portal.empty.core
    w.tagNumber "Err" = 1 →
    w.const "analysis::analyze_empty_with_backend::promoted[0]" = some (.ref 996 []) →
    w.call "Instant::now" [] s = some (.node "Instant" [],s) →
    FirstError w (s.set 4 (.node "Instant" [])) p e →
    Returned w emptyCode (extra+8) 0 s e s := by
  intro w tags promoted clock parsed
  obtain ⟨kind,into⟩ := relation_leaves cfg d .empty rfl 6 rfl e ordinary leaf checked
  rw [show cfg.machine.eval (d+1) Portal.empty.core = w from rfl] at kind into
  unfold FirstError at parsed
  relStep [clock]
  relStep [pattern,config,parsed]
  relStep [tags]
  relStep [kind,promo,promoted]
  relStep []
  relStep [into]
  relStep []
  refine ⟨_,rfl,?_⟩
  simp [Diagnostic.inputError,Diagnostic.err]

theorem binary (cfg : Setup) (d extra : Nat) (s : Store) (q : ProductQuery) (p : String)
    (e : FrontendError) (ordinary : e.kind ≠ .unsupported)
    (leaf : ErrorLeaf.gate cfg.img = true) (checked : errorLeafGate cfg.img = true)
    (query : s 1 = RelationValidator.queryValue q) (pattern : s 2 = .str p)
    (config : s 4 = .ref 994 []) (promo : s 996 = .node "Unsupported" []) :
    let w := cfg.machine.eval (d+1) Portal.binary.core
    w.tagNumber = RelationFrontend.tagNumber →
    w.const "analysis::analyze_binary_with_backend::promoted[0]" = some (.ref 996 []) →
    w.call "Instant::now" [] (relationStore s q) = some (.node "Instant" [],relationStore s q) →
    FirstError w ((relationStore s q).set 18 (.node "Instant" [])) p e →
    Returned w binaryCode (extra+11) 0 s e s := by
  intro w tags promoted clock parsed
  obtain ⟨kind,into⟩ := relation_leaves cfg d .binary rfl 20 rfl e ordinary leaf checked
  rw [show cfg.machine.eval (d+1) Portal.binary.core = w from rfl] at kind into
  have tag : w.tagNumber "Err" = 1 := by rw [tags]; rfl
  let start := s.set 7 (.nat (RelationFrontend.tagNumber (RelationClassifier.queryTag q)))
  have zero : advance w binaryCode[0] s = some (2,start) := by
    cases q <;> simp [advance,assignAll,Rhs.eval,Arg.eval,OneReader.load,OneReader.store,
      OneReader.locate,OneReader.walk,OneReader.sub,OneReader.put,End.next,truth,
      binaryCode,start,query,RelationValidator.queryValue,RelationClassifier.queryTag,tags,
      RelationFrontend.tagNumber]
  have second : advance w binaryCode[2] start = some (3,relationStore s q) := rfl
  have third : advance w binaryCode[3] (relationStore s q) = some (9,relationStore s q) := rfl
  refine previous rfl zero (previous rfl second (previous rfl third ?_))
  unfold FirstError at parsed
  unfold relationStore at clock parsed ⊢
  relStep [clock]
  relStep [pattern,config,parsed]
  relStep [tag]
  relStep [kind,promo,promoted]
  relStep []
  relStep [into]
  relStep []
  refine ⟨_,rfl,?_⟩
  simp [Diagnostic.inputError,Diagnostic.err]

end RegexRel.OneReader.ForwardCli.DefaultStartup.Early
