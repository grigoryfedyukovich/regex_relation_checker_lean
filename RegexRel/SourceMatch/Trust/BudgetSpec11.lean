module

public import RegexRel.SourceMatch.Trust.BudgetRun11

/-! Source-level caller control, proved from the admitted instruction
sequences. The specification computes its duration from the saved origin
and the later read, and classifies a refusal before invoking any backend. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.BudgetRun11

open BudgetCode11
open RustAstAdapter (Expr)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)

def parsingEvents (t : Ticks) : List (Event G) :=
  [.now t.parseStart, .elapsed t.parseStart t.parseRead]

def buildEvents (t : Ticks) (cfg : NativeConfig) (exprs : List Expr) : List (Event G) :=
  [.now t.buildStart] ++ exprs.map Event.built ++
    [.elapsed t.buildStart t.buildRead, .remaining cfg t.building]

def parsedFailure (t : Ticks) (q : Query) (side : String) (cfg : NativeConfig) (id : Nat)
    (e : FrontendError) : Result G :=
  if e.kind = .unsupported then
    ⟨parsingEvents t, .ok (.unsupported ⟨q,cfg,t.parsing,0,id⟩ side e)⟩
  else
    ⟨[.now t.parseStart], .error (.parse e)⟩

def refused (events : List (Event G)) (metadata : Metadata) (label : Guarded.Label)
    (reason : Guarded.Reason) (counts : Guarded.Sizes) : Result G :=
  ⟨events, .ok (.refusal metadata ⟨label,reason,counts⟩)⟩

/-- The witness validator is called with the graph and input supplied to
the worker and with the report assembled from that same worker outcome. -/
def validationCall (svc : Services G) (metadata : Metadata) (route : Route)
    (exprs : List Expr) (input : Option String) (worker : NativeConfig) : Validation G :=
  let graphs := exprs.map svc.compile
  let outcome : BackendCall G := ⟨route,metadata.query,metadata.receiver,exprs,graphs,input,worker⟩
  ⟨route,metadata.query,.backend metadata graphs input outcome,graphs,input⟩

def backendResult (svc : Services G) (events : List (Event G)) (metadata : Metadata)
    (route : Route) (exprs : List Expr) (input : Option String) (worker : NativeConfig) :
    Result G :=
  let graphs := exprs.map svc.compile
  let outcome : BackendCall G := ⟨route,metadata.query,metadata.receiver,exprs,graphs,input,worker⟩
  let call := validationCall svc metadata route exprs input worker
  ⟨events ++ [.backend outcome, .validate call], (svc.validate call).mapError .validation⟩

def afterBuild (svc : Services G) (cfg : NativeConfig) (id : Nat) (t : Ticks)
    (route : Route) (q : Query) (label : Guarded.Label) (exprs : List Expr)
    (input : Option String) (counts : Guarded.Sizes) : Result G :=
  let events := parsingEvents t ++ buildEvents t cfg exprs
  let metadata : Metadata := ⟨q,cfg,t.parsing,t.building,id⟩
  match Guarded.remaining cfg (millis t.building) with
  | none => refused events metadata label .timeout counts
  | some worker => backendResult svc events metadata route exprs input worker

def one (svc : Services G) (cfg : NativeConfig) (id : Nat) (t : Ticks)
    (route : Route) (q : Query) (pat : String) (input : Option String) : Result G :=
  match Guarded.parse cfg pat with
  | .error error => parsedFailure t q "regex" cfg id error
  | .ok parsed =>
    match Size.required parsed.expr cfg.cap.toNat with
    | .error reason =>
      refused (parsingEvents t) ⟨q,cfg,t.parsing,0,id⟩ .regex (.size reason) ⟨0,none⟩
    | .ok n => afterBuild svc cfg id t route q .regex [parsed.expr] input ⟨n,none⟩

def pair (svc : Services G) (cfg : NativeConfig) (id : Nat) (t : Ticks)
    (q : Query) (left right : String) : Result G :=
  match q with
  | .empty | .fullMatch => ⟨[], .error (.internal (invalidQueryMessage q))⟩
  | .overlap | .includes | .equivalent =>
    match Guarded.parse cfg left with
    | .error e => parsedFailure t q "left" cfg id e
    | .ok l =>
      match Guarded.parse cfg right with
      | .error e => parsedFailure t q "right" cfg id e
      | .ok r =>
        match Size.required l.expr cfg.cap.toNat with
        | .error reason =>
          refused (parsingEvents t) ⟨q,cfg,t.parsing,0,id⟩ .left (.size reason) ⟨0,none⟩
        | .ok n =>
          match Size.required r.expr cfg.cap.toNat with
          | .error reason =>
            refused (parsingEvents t) ⟨q,cfg,t.parsing,0,id⟩ .right (.size reason) ⟨n,none⟩
          | .ok m =>
            afterBuild svc cfg id t .binary q .right [l.expr,r.expr] none ⟨n,some m⟩

def model (svc : Services G) (cfg : NativeConfig) (id : Nat) (t : Ticks) : Args → Result G
  | .empty pattern => one svc cfg id t .empty .empty pattern none
  | .binary q l r => pair svc cfg id t q l r
  | .fullMatch pattern input => one svc cfg id t .fullMatch .fullMatch pattern (some input)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

theorem empty_correct (svc : Services G) (budget : BudgetMir10.Graph) (cfg : NativeConfig)
    (id : Nat) (t : Ticks) (pat : String)
    (budgetCorrect : ∀ ms, BudgetMir10.exec budget cfg ms = some (Guarded.remaining cfg ms)) :
    execute svc budget emptyCode cfg id t (.empty pat) = some (model svc cfg id t (.empty pat)) := by
  change Motion.evaluate svc budget (.parse cfg pat _) = some (one svc cfg id t .empty .empty pat none)
  cases hp : Guarded.parse cfg pat with
  | error e =>
    rw [Motion.evaluate, hp]
    simp only [one, hp]
    rcases e with ⟨kind, _, _, _⟩
    cases kind <;> rfl
  | ok p =>
    rw [Motion.evaluate, hp]
    simp only [one, hp]
    change Motion.evaluate svc budget (.count p.expr cfg.cap.toNat _) = _
    cases hs : Size.required p.expr cfg.cap.toNat with
    | error e => rw [Motion.evaluate, hs]; rfl
    | ok n =>
      rw [Motion.evaluate, hs]
      simp only [afterBuild]
      change Motion.evaluate svc budget (.remaining cfg t.building _) = _
      rw [Motion.evaluate, budgetCorrect]
      cases hb : Guarded.remaining cfg (millis t.building) with
      | none => rfl
      | some worker =>
        simp only
        change Motion.evaluate svc budget (.validate (validationCall svc
          ⟨.empty,cfg,t.parsing,t.building,id⟩ .empty [p.expr] none worker) _) = _
        rw [Motion.evaluate]
        simp only [backendResult]
        cases hv : svc.validate (validationCall svc ⟨.empty,cfg,t.parsing,t.building,id⟩
          .empty [p.expr] none worker) <;> rfl

theorem match_correct (svc : Services G) (budget : BudgetMir10.Graph) (cfg : NativeConfig)
    (id : Nat) (t : Ticks) (pat input : String)
    (budgetCorrect : ∀ ms, BudgetMir10.exec budget cfg ms = some (Guarded.remaining cfg ms)) :
    execute svc budget fullMatchCode cfg id t (.fullMatch pat input) = some (model svc cfg id t (.fullMatch pat input)) := by
  change Motion.evaluate svc budget (.parse cfg pat _) = some (one svc cfg id t .fullMatch .fullMatch pat (some input))
  cases hp : Guarded.parse cfg pat with
  | error e =>
    rw [Motion.evaluate, hp]
    simp only [one, hp]
    rcases e with ⟨kind, _, _, _⟩
    cases kind <;> rfl
  | ok p =>
    rw [Motion.evaluate, hp]
    simp only [one, hp]
    change Motion.evaluate svc budget (.count p.expr cfg.cap.toNat _) = _
    cases hs : Size.required p.expr cfg.cap.toNat with
    | error e => rw [Motion.evaluate, hs]; rfl
    | ok n =>
      rw [Motion.evaluate, hs]
      simp only [afterBuild]
      change Motion.evaluate svc budget (.remaining cfg t.building _) = _
      rw [Motion.evaluate, budgetCorrect]
      cases hb : Guarded.remaining cfg (millis t.building) with
      | none => rfl
      | some worker =>
        simp only
        change Motion.evaluate svc budget (.validate (validationCall svc
          ⟨.fullMatch,cfg,t.parsing,t.building,id⟩ .fullMatch [p.expr] (some input) worker) _) = _
        rw [Motion.evaluate]
        simp only [backendResult]
        cases hv : svc.validate (validationCall svc ⟨.fullMatch,cfg,t.parsing,t.building,id⟩
          .fullMatch [p.expr] (some input) worker) <;> rfl

theorem binary_correct (svc : Services G) (budget : BudgetMir10.Graph) (cfg : NativeConfig)
    (id : Nat) (t : Ticks) (query : Query) (left right : String)
    (budgetCorrect : ∀ ms, BudgetMir10.exec budget cfg ms = some (Guarded.remaining cfg ms)) :
    execute svc budget binaryCode cfg id t (.binary query left right) =
      some (model svc cfg id t (.binary query left right)) := by
  cases query <;> try rfl
  all_goals
    change Motion.evaluate svc budget (.parse cfg left _) = _
    cases hl : Guarded.parse cfg left with
    | error e =>
      rw [Motion.evaluate, hl]
      simp only [model, pair, hl]
      rcases e with ⟨kind, _, _, _⟩
      cases kind <;> rfl
    | ok l =>
      rw [Motion.evaluate, hl]
      simp only [model, pair, hl]
      change Motion.evaluate svc budget (.parse cfg right _) = _
      cases hr : Guarded.parse cfg right with
      | error e =>
        rw [Motion.evaluate, hr]
        rcases e with ⟨kind, _, _, _⟩
        cases kind <;> rfl
      | ok r =>
        rw [Motion.evaluate, hr]
        simp only
        change Motion.evaluate svc budget (.count l.expr cfg.cap.toNat _) = _
        cases hn : Size.required l.expr cfg.cap.toNat with
        | error rn => rw [Motion.evaluate, hn]; rfl
        | ok n =>
          rw [Motion.evaluate, hn]
          simp only
          change Motion.evaluate svc budget (.count r.expr cfg.cap.toNat _) = _
          cases hm : Size.required r.expr cfg.cap.toNat with
          | error rm => rw [Motion.evaluate, hm]; rfl
          | ok m =>
            rw [Motion.evaluate, hm]
            simp only [afterBuild]
            change Motion.evaluate svc budget (.remaining cfg t.building _) = _
            rw [Motion.evaluate, budgetCorrect]
            cases hb : Guarded.remaining cfg (millis t.building) with
            | none => rfl
            | some worker =>
              simp only
              first
              | change Motion.evaluate svc budget (.validate (validationCall svc
                  ⟨.overlap,cfg,t.parsing,t.building,id⟩ .binary [l.expr,r.expr] none worker) _) = _
              | change Motion.evaluate svc budget (.validate (validationCall svc
                  ⟨.includes,cfg,t.parsing,t.building,id⟩ .binary [l.expr,r.expr] none worker) _) = _
              | change Motion.evaluate svc budget (.validate (validationCall svc
                  ⟨.equivalent,cfg,t.parsing,t.building,id⟩ .binary [l.expr,r.expr] none worker) _) = _
              rw [Motion.evaluate]
              simp only [backendResult]
              split <;> rename_i hv <;> rw [hv] <;> rfl

theorem execute_correct (svc : Services G) (budget : BudgetMir10.Graph) (cfg : NativeConfig)
    (id : Nat) (t : Ticks) (args : Args)
    (budgetCorrect : ∀ ms, BudgetMir10.exec budget cfg ms = some (Guarded.remaining cfg ms)) :
    execute svc budget args.route.proved cfg id t args = some (model svc cfg id t args) := by
  cases args with
  | empty pat => exact empty_correct svc budget cfg id t pat budgetCorrect
  | binary q l r => exact binary_correct svc budget cfg id t q l r budgetCorrect
  | fullMatch pat input => exact match_correct svc budget cfg id t pat input budgetCorrect

end RegexRel.SourceMatch.Trust.BudgetRun11
