import RegexRel.OneReader.ReportAssumptionsFacts
import RegexRel.OneReader.BaseReport
import RegexRel.OneReader.UnsupportedReport

/-! Replace just the original assumptions call service. The runtime record
is used only in the refinement proof, never to choose the returned vector.
The config is resolved through the actual borrowed caller place at the
call edge. All other first-party and E3 services remain unchanged. -/
namespace RegexRel.OneReader.ReportAssumptionsAdapter
open MatchJSON (Settings)
open MatchRelA4BaseReport (Runtime Value assumptionStrings)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def vector (cfg : Settings) := Val.node "slice" ((assumptionStrings cfg).map Val.str)

/-- Contract for how the legacy runtime is encoded, not a result premise.
Native invocationRuntime supplies exactly these strings. -/
def RuntimeFits (r : Runtime) (enc : Value → Val) (cfg : Settings) : Prop :=
  r.assumptions = .strings (assumptionStrings cfg) ∧
  enc (.strings (assumptionStrings cfg)) = vector cfg

theorem runtime_value {r enc cfg} (h : RuntimeFits r enc cfg) :
    enc r.assumptions = vector cfg := h.1 ▸ h.2

/-- Execute the entire 76630 body at the service edge. The library's
successful allocation/formatting model has its own explicit conditions;
all release observations are retained as the returned tuple. -/
def checkedCall (img : Array String) (args : List Val) (s : Store) : Option (Val × Val × Val × Val) := do
  let [config] := args | none
  let cfg ← BaseReport.resolveConfig s config
  ReportAssumptions.run img cfg

def replace (img : Array String) (old : World) : World where
  tagNumber := old.tagNumber
  const := old.const
  call name args s :=
    if name = "assumptions" then
      (checkedCall img args s).map fun (result,_,_,_) => (result,s)
    else old.call name args s

/-- The checked nested call produces the old encoded runtime value and
both release markers/drop event for the configuration actually read. -/
theorem checkedCall_exact {img cfg s ref} (gate : ReportAssumptions.gate img = true)
    (fit : ReportAssumptions.WordFit cfg)
    (resolved : BaseReport.resolveConfig s ref = some cfg) :
    checkedCall img [ref] s = some (vector cfg,.released,.released,ReportAssumptions.expectedDrop cfg) := by
  unfold checkedCall
  simp only [resolved,Option.bind_some]
  exact ReportAssumptions.model_exact gate cfg fit


theorem resolves {s : Store} {cfg : Settings} {local_ : Nat}
    (ref : s local_ = .ref 45 []) (owner : s 45 = BaseReport.configValue cfg) :
    BaseReport.resolveConfig s (s local_) = some cfg := by
  rw [ref]
  unfold BaseReport.resolveConfig receiver
  rw [owner]
  change (BaseReport.configModel (BaseReport.configValue cfg)) = some cfg
  exact BaseReport.configModel_value cfg

theorem replacement_value {img old cfg s ref} (gate : ReportAssumptions.gate img = true)
    (fit : ReportAssumptions.WordFit cfg)
    (resolved : BaseReport.resolveConfig s ref = some cfg) :
    (replace img old).call "assumptions" [ref] s = some (vector cfg,s) := by
  simp only [replace,ite_true,checkedCall_exact gate fit resolved,Option.map_some]

theorem baseAssumption {img r enc cfg s ref}
    (gate : ReportAssumptions.gate img = true) (fit : ReportAssumptions.WordFit cfg)
    (runtime : RuntimeFits r enc cfg)
    (resolved : BaseReport.resolveConfig s ref = some cfg) :
    (replace img (BaseReport.world img r enc)).call "assumptions" [ref] s =
      (BaseReport.world img r enc).call "assumptions" [ref] s := by
  rw [replacement_value gate fit resolved]
  change some (vector cfg,s) =
    (BaseReport.resolveConfig s ref).bind (fun _ => some (enc r.assumptions,s))
  rw [resolved,runtime_value runtime]; rfl

theorem unsupportedAssumption {img r enc cfg s ref}
    (gate : ReportAssumptions.gate img = true) (fit : ReportAssumptions.WordFit cfg)
    (runtime : RuntimeFits r enc cfg)
    (resolved : BaseReport.resolveConfig s ref = some cfg) :
    (replace img (UnsupportedReport.world img r enc)).call "assumptions" [ref] s =
      (UnsupportedReport.world img r enc).call "assumptions" [ref] s := by
  rw [replacement_value gate fit resolved]
  change some (vector cfg,s) =
    (BaseReport.resolveConfig s ref).bind (fun _ => some (enc r.assumptions,s))
  rw [resolved,runtime_value runtime]; rfl

/-- Values loaded, moved or constructed by block assignment do not depend
on the callee field of a world. -/
theorem arg_replace (img : Array String) (old : World) (s : Store) (a : Arg) :
    a.eval (replace img old) s = a.eval old s := by cases a <;> rfl

theorem rhs_replace (img : Array String) (old : World) (s : Store) (rhs : Rhs) :
    rhs.eval (replace img old) s = rhs.eval old s := by cases rhs <;> rfl

theorem assigns_replace (img : Array String) (old : World) (s : Store) (xs : List (Loc × Rhs)) :
    assignAll (replace img old) s xs = assignAll old s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,r⟩
    simp only [assignAll,List.foldlM_cons,rhs_replace]

/-- Protected values in the original live config frame. -/
def Kept (cfg : Settings) (local_ : Nat) (s : Store) : Prop :=
  s local_ = .ref 45 [] ∧ s 45 = BaseReport.configValue cfg

def Plain (local_ : Nat) (p : Loc) : Prop :=
  p.path = [] ∧ p.base ≠ local_ ∧ p.base ≠ 45

theorem kept_set {cfg local_ s i v} (h : Kept cfg local_ s) (a : i ≠ local_) (b : i ≠ 45) :
    Kept cfg local_ (s.set i v) := by
  obtain ⟨r,owner⟩ := h
  simp [Kept,Store.set,Ne.symm a,Ne.symm b,r,owner]

theorem kept_store {cfg local_ s t p v} (h : Kept cfg local_ s) (plain : Plain local_ p)
    (ran : store s p v = some t) : Kept cfg local_ t := by
  rcases p with ⟨base,path⟩
  obtain ⟨rfl,a,b⟩ := plain
  change some (s.set base v) = some t at ran
  cases ran
  exact kept_set h a b

theorem kept_assigns {w cfg local_ s t xs}
    (h : Kept cfg local_ s) (safe : ∀ pair ∈ xs, Plain local_ pair.1)
    (ran : assignAll w s xs = some t) : Kept cfg local_ t := by
  induction xs generalizing s with
  | nil => cases ran; exact h
  | cons x xs ih =>
    rcases x with ⟨p,r⟩
    change ((r.eval w s).bind (store s p)).bind (fun mid => assignAll w mid xs) = some t at ran
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨v,_,stored⟩ := Option.bind_eq_some_iff.mp first
    exact ih (kept_store h (safe (p,r) (by simp)) stored) (fun pair m => safe pair (by simp [m])) rest

end RegexRel.OneReader.ReportAssumptionsAdapter
