import RegexRel.OneReader.RankParseRelation
import RegexRel.OneReader.RankCliEarly

/-! Transport the early relation refusal through the live selection
receiver, dispatch and the checked diagnostic publisher. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
open ClosedCli ClosedRegistry ParserOuter
open ValueMemory (E4V Memory BoxAccess plain plainBox allowed)
open MatchRelA4Unsupported (FrontendError)
open RustSearchMachine (ProductQuery)
open RelationDispatch (refusalSeed)
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

def relationPrefix : World where
  tagNumber := RelationFrontend.tagNumber
  const n :=
    if n = "analysis::analyze_empty_with_backend::promoted[0]" ∨
       n = "analysis::analyze_binary_with_backend::promoted[0]" then some (.ref 996 []) else none
  call n args s :=
    if n = "Instant::now" ∧ args = [] then some (.node "Instant" [],s) else none

def firstCommand (p x : String) : Option ProductQuery → Dispatch.Command
  | none => .empty p
  | some .overlap => .overlap p x
  | some .inclusion => .inclusion p x
  | some .equivalence => .equivalence p x

def firstStore (s : Store) : Option ProductQuery → Store
  | none => s.set 4 (.node "Instant" [])
  | some q => (Early.relationStore s q).set 18 (.node "Instant" [])

def firstCall (cfg : Setup) (d : Nat) (seed : Store) (p x : String) (q : Option ProductQuery)
    (json verbose : Bool) (rule : Val) : ClosedRegistry.Invocation :=
  (frameCall cfg (d+1) (refusalSeed seed) (firstCommand p x q) json verbose rule).rooted relationPrefix

theorem first_now (cfg : Setup) (d : Nat) (seed : Store) (p x : String) (q : Option ProductQuery)
    (json verbose : Bool) (rule : Val) (t : Store) :
    (firstCall cfg d seed p x q json verbose rule).evaluator.call "Instant::now" [] t =
      some (.node "Instant" [],t) := by
  let u := frameCall cfg (d+1) (refusalSeed seed) (firstCommand p x q) json verbose rule
  have ext : u.command.portal.core.policy.outside "Instant::now" = true := by
    cases u.command.portal <;> decide
  exact u.outside_eq relationPrefix "Instant::now" [] t ext

theorem first_return (cfg : Setup) (d : Nat) (seed : Store) (p x : String) (q : Option ProductQuery)
    (json verbose : Bool) (rule : Val) (e : FrontendError) (ordinary : e.kind ≠ .unsupported)
    (leaf : ErrorLeaf.gate cfg.img = true) (checked : errorLeafGate cfg.img = true)
    (fuel : 11 ≤ cfg.fuel) :
    let a := firstCall cfg d seed p x q json verbose rule
    Early.FirstError a.evaluator (firstStore a.core.initial q) p e →
      Early.Returned a.evaluator a.core.code cfg.fuel 0 a.core.initial e a.core.initial := by
  intro a parsed
  have now := first_now cfg d seed p x q json verbose rule
  cases q with
  | none =>
    have done := Early.empty a.setup d (cfg.fuel-8) a.core.initial p e ordinary
      leaf checked rfl rfl rfl rfl rfl (now _) parsed
    rw [Nat.sub_add_cancel (show 8 ≤ cfg.fuel by omega)] at done
    exact done
  | some tag =>
    have bin : a.command.portal = Portal.binary := by cases tag <;> rfl
    have at1 : a.core.initial 1 = RelationValidator.queryValue tag := by cases tag <;> rfl
    have at2 : a.core.initial 2 = .str p := by cases tag <;> rfl
    have at4 : a.core.initial 4 = .ref 994 [] := by cases tag <;> rfl
    have at996 : a.core.initial 996 = .node "Unsupported" [] := by cases tag <;> rfl
    have asBinary : a.evaluator = a.setup.machine.eval (d+1) Portal.binary.core := by
      unfold ClosedRegistry.Invocation.evaluator
      rw [bin]
      rfl
    have clock : ∀ t, a.evaluator.call "Instant::now" [] t = some (.node "Instant" [],t) := now
    rw [asBinary] at clock parsed
    have tags : (a.setup.machine.eval (d+1) Portal.binary.core).tagNumber = RelationFrontend.tagNumber := rfl
    have done := Early.binary a.setup d (cfg.fuel-11) a.core.initial tag p e ordinary
      leaf checked at1 at2 at4 at996 tags rfl (clock _) parsed
    rw [Nat.sub_add_cancel fuel] at done
    have code : a.core.code = RelationValidatorCaller.binaryCode := by
      change a.command.portal.code = _
      rw [bin]
      rfl
    rw [asBinary,code]
    exact done

theorem diagnostic_of_first_error (cfg : Setup) {cli : Array String} (g : Gates cli cfg.img)
    (diag : RelationCliDiagnostic.check cli = true) (d : Nat) (seed : Store) (p x : String)
    (q : Option ProductQuery) (json verbose : Bool) (rule : Val) (e : FrontendError)
    (ordinary : e.kind ≠ .unsupported)
    (leaf : ErrorLeaf.gate cfg.img = true) (checked : errorLeafGate cfg.img = true)
    (fuel : 11 ≤ cfg.fuel)
    (typed : (registryCommand (firstCommand p x q)).portal.checked cfg.img = true) :
    let a := firstCall cfg d seed p x q json verbose rule
    let cmd := firstCommand p x q
    let suffix := fun _ : Bool => Diagnostic.suffix cli
    let initial := (refusalSeed seed).set promotionOwner backend
    let arg := Dispatch.argument (header json verbose rule) cmd
    let machine := execution a.setup cli suffix (d+2) (refusalSeed seed) cmd json verbose rule
    Early.FirstError a.evaluator (firstStore a.core.initial q) p e →
    ∃ child,
      let after := OrdinarySelection.callerReturn (dispatchCaller (refusalSeed seed) cmd json verbose rule) child
        (registryCommand cmd)
      let out := Diagnostic.finalError (after.set 102 (Diagnostic.inputError e)) e
      selectedCore a.setup (d+2) (refusalSeed seed) cmd json verbose rule = some child ∧
      child 0 = Diagnostic.inputError e ∧ child 990 = a.core.initial 990 ∧
      child 991 = a.core.initial 991 ∧ child 992 = a.core.initial 992 ∧ child 993 = a.core.initial 993 ∧
      machine.run false = some out ∧
      machine.Trace plain plainBox json initial (initial.set 1 arg) out ∧
      (install a.setup cli suffix (d+2)).CloneFreeDirectory (d+3) (machine.job json initial) ∧
      ∀ {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}, E4V m →
        ∀ {x y : State}, m.view x = initial.set 1 arg → machine.Trace m box json initial x y →
          m.view y = out ∧ allowed [] (m.history y) = true ∧
          (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) := by
  intro a cmd suffix initial arg machine parsed
  obtain ⟨child,ran,err,c,v,r,w⟩ :=
    first_return cfg d seed p x q json verbose rule e ordinary leaf checked fuel parsed
  have selected : selectedCore a.setup (d+2) (refusalSeed seed) cmd json verbose rule = some child :=
    selected_core_of_core_run ran
  exact ⟨child,selected,err,c,v,r,w,diagnostic_of_selected_core a.setup g diag (d+2) (refusalSeed seed)
    cmd json verbose rule e (Bool.and_eq_true_iff.mp typed).2 selected err⟩

end RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
