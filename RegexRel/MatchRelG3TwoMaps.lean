module

public import RegexRel.MatchRelG3NativeLive
public import RegexRel.MatchRelD1MirTwoMapsBackend

@[expose] public section
namespace RegexRel.MatchRelG3TwoMaps

open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open RustPublicParsedMatch (sourceWord)
open RustNfaArena (Resources)
open MatchRelD1MirInit (EdgeKey brzozowskiWithTwoMaps antimirovWithTwoMaps
  brzozowski_with_two_maps_exact antimirov_with_two_maps_exact
  brzozowski_with_map_exact antimirov_with_map_exact)
open MatchRelD2MirFromExpr (capturedFromExpr captured_success_normal)
open MatchRelG3LiveMaps (MapSeed oriented_subject_width)
open MatchRelG3Measured (Hashes)
open MatchRelG3Dispatch (WorkerCalls)
open MatchRelG3NativeModel (Address)
open MatchSource (Samples)
open MatchConfig (Job Checked)
open MatchOrient (Run)
open MatchCLI (Request)
open MatchReport (RawResult)

def derivative {M T : Type} (inner : MapSeed Reg M) (outer : MapSeed EdgeKey T)
    (address : UInt64) (reserve : Nat → Bool) (wordMax : Nat)
    (hash : MatchRelD2Steps.MemoKey → UInt64) (samples : Samples)
    (expression : Expr) (subject : String) (request : Request) : Option RawResult := do
  let key ← capturedFromExpr address reserve wordMax expression
  (brzozowskiWithTwoMaps inner.calls inner.empty outer.calls outer.empty (fun r => [r]) hash key subject
    ⟨request.cap, request.deadline, 2^64 - 1⟩ samples).toOption

def partials {M T : Type} (inner : MapSeed NormalForm M) (outer : MapSeed EdgeKey T)
    (address : UInt64) (reserve : Nat → Bool) (wordMax : Nat)
    (hash : MatchRelD3MemoWalk.TermKey → UInt64) (samples : Samples)
    (expression : Expr) (subject : String) (request : Request) : Option RawResult :=
  match converted : capturedFromExpr address reserve wordMax expression with
  | none => none
  | some key =>
    let normal := captured_success_normal address reserve wordMax expression key converted
    (antimirovWithTwoMaps inner.calls inner.empty outer.calls outer.empty (fun r => [r]) hash key normal subject
      ⟨request.cap, request.deadline, 2^64 - 1⟩ samples).toOption

theorem derivative_eq {M T : Type} (inner : MapSeed Reg M) (outer : MapSeed EdgeKey T)
    (address : UInt64) (reserve : Nat → Bool) (wordMax : Nat) (hash : MatchRelD2Steps.MemoKey → UInt64)
    (samples : Samples) (expression : Expr) (subject : String) (request : Request)
    (width : (sourceWord subject).length < 2^64) :
    derivative inner outer address reserve wordMax hash samples expression subject request =
      MatchRelG3LiveMaps.derivative inner address reserve wordMax hash samples expression subject request := by
  let cfg : MatchRelD3MirAntimirov.Config := ⟨request.cap, request.deadline, 2^64 - 1⟩
  have fits : (sourceWord subject).length ≤ cfg.wordMax := by
    change (sourceWord subject).length ≤ 2^64 - 1
    omega
  unfold derivative MatchRelG3LiveMaps.derivative
  cases capturedFromExpr address reserve wordMax expression with
  | none => rfl
  | some key =>
    change (brzozowskiWithTwoMaps inner.calls inner.empty outer.calls outer.empty
      (fun r => [r]) hash key subject cfg samples).toOption =
        (MatchRelD1MirInit.brzozowskiWithMap inner.calls inner.empty
          (fun r => [r]) hash key subject cfg samples).toOption
    rw [brzozowski_with_two_maps_exact inner.calls inner.laws inner.empty inner.absent
      outer.calls outer.laws outer.empty outer.absent (fun r => [r]) (fun _ => rfl)
      hash key subject cfg samples fits,
      brzozowski_with_map_exact inner.calls inner.laws inner.empty inner.absent
        (fun r => [r]) (fun _ => rfl) hash key subject cfg samples fits]

theorem partials_eq {M T : Type} (inner : MapSeed NormalForm M) (outer : MapSeed EdgeKey T)
    (address : UInt64) (reserve : Nat → Bool) (wordMax : Nat) (hash : MatchRelD3MemoWalk.TermKey → UInt64)
    (samples : Samples) (expression : Expr) (subject : String) (request : Request)
    (width : (sourceWord subject).length < 2^64) :
    partials inner outer address reserve wordMax hash samples expression subject request =
      MatchRelG3LiveMaps.partials inner address reserve wordMax hash samples expression subject request := by
  let cfg : MatchRelD3MirAntimirov.Config := ⟨request.cap, request.deadline, 2^64 - 1⟩
  have fits : (sourceWord subject).length ≤ cfg.wordMax := by
    change (sourceWord subject).length ≤ 2^64 - 1
    omega
  unfold partials MatchRelG3LiveMaps.partials
  split <;> rename_i ran
  · split
    · rfl
    · rename_i _ converted
      rw [ran] at converted
      cases converted
  · rename_i key
    split
    · rename_i failed
      rw [ran] at failed
      cases failed
    · rename_i other converted
      have same := Option.some.inj (converted.symm.trans ran)
      subst other
      dsimp only
      rw [antimirov_with_two_maps_exact inner.calls inner.laws inner.empty inner.absent
        outer.calls outer.laws outer.empty outer.absent (fun r => [r]) (fun _ => rfl)
        hash key _ subject cfg samples fits,
        antimirov_with_map_exact inner.calls inner.laws inner.empty inner.absent
          (fun r => [r]) (fun _ => rfl) hash key _ subject cfg samples fits]

def methods {B A T : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A) (outer : MapSeed EdgeKey T)
    (address : UInt64) (h : Hashes) (rs : Resources) (samples : Samples) : WorkerCalls Request :=
  let base := MatchRelG3Converted.methods address h rs samples
  let reserve := fun slots => decide (slots ≤ rs.wordMax)
  {base with
    brzozowski := fun expression subject request =>
      if (sourceWord subject).length < 2^64 then
        derivative brz outer address reserve rs.wordMax h.derivative samples expression subject request
      else base.brzozowski expression subject request,
    antimirov := fun expression subject request =>
      if (sourceWord subject).length < 2^64 then
        partials anti outer address reserve rs.wordMax h.partials samples expression subject request
      else base.antimirov expression subject request}

theorem methods_eq {B A T : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A) (outer : MapSeed EdgeKey T)
    (address : UInt64) (h : Hashes) (rs : Resources) (samples : Samples) :
    methods brz anti outer address h rs samples = MatchRelG3LiveMaps.methods brz anti address h rs samples := by
  have brzEq :
      (methods brz anti outer address h rs samples).brzozowski =
        (MatchRelG3LiveMaps.methods brz anti address h rs samples).brzozowski := by
    funext expression subject request
    by_cases width : (sourceWord subject).length < 2^64
    · simp only [methods, MatchRelG3LiveMaps.methods, ite_eq_left width]
      exact derivative_eq brz outer address _ _ _ _ expression subject request width
    · simp only [methods, MatchRelG3LiveMaps.methods, ite_eq_right width]
  have antiEq :
      (methods brz anti outer address h rs samples).antimirov =
        (MatchRelG3LiveMaps.methods brz anti address h rs samples).antimirov := by
    funext expression subject request
    by_cases width : (sourceWord subject).length < 2^64
    · simp only [methods, MatchRelG3LiveMaps.methods, ite_eq_left width]
      exact partials_eq anti outer address _ _ _ _ expression subject request width
    · simp only [methods, MatchRelG3LiveMaps.methods, ite_eq_right width]
  unfold methods MatchRelG3LiveMaps.methods at *
  exact congrArg₂ (WorkerCalls.mk (MatchRelG3Converted.methods address h rs samples).nfa) brzEq antiEq

def analyze {B A T : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A) (outer : MapSeed EdgeKey T)
    (a : Address) (h : Hashes) (j : Job) (c : Checked) (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :=
  MatchRelG3NativeLive.analyzeWith a (methods brz anti outer a.value h j.rs samples) j c sel u

theorem analyze_eq {B A T : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A) (outer : MapSeed EdgeKey T)
    (a : Address) (h : Hashes) (j : Job) (c : Checked) (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :
    analyze brz anti outer a h j c sel u samples = MatchRelG3NativeModel.analyze a h j c sel u samples := by
  unfold analyze
  rw [methods_eq]
  exact MatchRelG3NativeLive.analyze_eq brz anti a h j c sel u samples

/-- For a subject that fits the pinned UTF-8 byte width, either residual
    entry carries both physical maps in the selected orientation. -/
theorem addressable_calls {B A T : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (a : Address) (h : Hashes) (j : Job) (c : Checked)
    (sel : RegexConfig.Selection) (samples : Samples) (expr : Expr) (addressable : j.subject.utf8ByteSize < 2^64) :
    let mode := MatchOrient.mode sel.orientation
    let input := MatchOrient.send mode j.subject
    let tree := MatchOrient.orient mode expr
    let request := MatchConfig.request j c
    let reserve := fun slots => decide (slots ≤ j.rs.wordMax)
    let workers := methods brz anti outer a.value h j.rs samples
    workers.brzozowski tree input request =
      derivative brz outer a.value reserve j.rs.wordMax h.derivative samples tree input request ∧
    workers.antimirov tree input request =
      partials anti outer a.value reserve j.rs.wordMax h.partials samples tree input request := by
  simp only [methods, ite_eq_left (oriented_subject_width _ _ addressable), true_and]

end RegexRel.MatchRelG3TwoMaps
