import RegexRel.OneReader.Promotions
import RegexRel.OneReader.MatchPathRun
import RegexRel.OneReader.ParserAtomNextMatchRefusal

namespace RegexRel.OneReader.MatchCheckedEntry
open MatchRoute
open MatchSizeBuilderCalls
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) : s.set k v j = s j := by simp [Store.set,ne]

/-- Observations returned at the public entry: actual returned Rust value,
caller drops, report-local retirement, worker trace, validation retirement. -/
structure Observation where
  result : Val
  callerDrops : Val
  reportDrops : Val
  worker : Val
  validationDrops : Val
  deriving Repr

def observe (s : Store) : Observation := ⟨s 0,s 73,s 74,s 94,s 95⟩

def backend : Val := .dynRef "analysis::RelationBackend" 71 []
def entryFrame (s : Store) (pat input cfg receiver : Val) : Store :=
  ((((s.set 1 pat).set 2 input).set 3 (.ref 70 [])).set 70 cfg).set 71 receiver
def promotion (img : Array String) (s : Store) :=
  (Promotions.runChecked img #[] .matchBackend s).map Promotions.observe

def seed (s : Store) : Store := s.set 94 MatchParserRefusal.noWorker

def entered (s : Store) (pat input cfg : Val) : Store :=
  ((entryFrame (seed s) pat input cfg (.node "AutomataBackend" [])).set 5 (.ref 71 [])).set 4 backend

def coreInitial (s : Store) (pat input cfg : Val) : Store :=
  MatchRoute.initial (entered s pat input cfg) pat input cfg backend

def passBack (outer inner : Store) : Store :=
  (((outer.set 73 (inner 73)).set 74 (inner 74)).set 94 (inner 94)).set 95 (inner 95)

/-- The outer entry only calls the checked core on its actual input and
promoted backend receiver. There is no report or search callback. -/
def entryService (img : Array String) (core : World) (fuel : Nat) : World where
  tagNumber _ := 0
  const name := if name = "analysis::analyze_match::promoted[0]" then some (.ref 71 []) else none
  call name args s :=
    match name,args with
    | "analyze_match_with_backend",[pat,input,.ref 70 [],b] => do
      guard (MatchRoute.check img)
      let code ← compile coreText
      let inner ← run core code fuel 0 (MatchRoute.initial s pat input (s 70) b)
      return (inner 0,passBack s inner)
    | _,_ => none

/-- Includes the original two-block public entry and separately checked
promotion. A malformed or replaced capture is not admitted. -/
def runPublic (img : Array String) (core : World) (s : Store) (pat input cfg : Val)
    (fuel : Nat) : Option Observation := do
  guard (MatchRoute.check img)
  let (_,_,some receiver) ← promotion img s | none
  let code ← compile entryText
  let out ← run (entryService img core fuel) code 2 0 (entryFrame (seed s) pat input cfg receiver)
  return observe out

theorem promotion_seed (s : Store) (pat input cfg : Val) :
    entered s pat input cfg 71 = .node "AutomataBackend" [] ∧
    entered s pat input cfg 94 = MatchParserRefusal.noWorker ∧
    entered s pat input cfg 73 = s 73 ∧ entered s pat input cfg 74 = s 74 ∧
    entered s pat input cfg 95 = s 95 := by
  simp [entered,entryFrame,seed]

/-- If the core executes to an actual return, the pinned public wrapper
invokes that very core with its live inputs and preserves every journal. -/
theorem runPublic_exact {img : Array String} (gate : MatchRoute.check img = true)
    (promoted : Promotions.check img #[] .matchBackend = true)
    (core : World) (s : Store) (pat input cfg : Val) (fuel : Nat) :
    runPublic img core s pat input cfg fuel =
      (run core coreCode fuel 0 (coreInitial s pat input cfg)).map observe := by
  let a := entryFrame (seed s) pat input cfg (.node "AutomataBackend" [])
  let t := entered s pat input cfg
  let w := entryService img core fuel
  have promo := Promotions.checked_exact img #[] .matchBackend s promoted
  change promotion img s = some (_,_,some (Val.node "AutomataBackend" [])) at promo
  have checks := gate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at checks
  unfold runPublic
  rw [gate,promo]
  simp only [guard,ite_true,checks.2.2]
  change (run w entryCode 2 0 a).bind (fun out => some (observe out)) = _
  have invoke : run w entryCode 2 0 a =
      (w.call "analyze_match_with_backend" [pat,input,.ref 70 [],backend] t).bind
        (fun ans => some (ans.2.set 0 ans.1)) := by
    rw [run]
    change (do
      let v ← w.call "analyze_match_with_backend" [pat,input,.ref 70 [],backend] t
      let st ← store v.2 ⟨0,[]⟩ v.1
      pure (1,st)).bind (fun z => run w entryCode 1 z.1 z.2) = _
    simp [Option.bind_assoc,store,locate,put,run,entryCode,assignAll]
  rw [invoke]
  have config : t 70 = cfg := by simp [t,entered,entryFrame,seed]
  have child : w.call "analyze_match_with_backend" [pat,input,.ref 70 [],backend] t =
      (run core coreCode fuel 0 (coreInitial s pat input cfg)).map (fun u => (u 0,passBack t u)) := by
    simp [w,entryService,gate,checks.2.1,config,coreInitial,t,guard]
    change ((run core coreCode fuel 0 (coreInitial s pat input cfg)).bind (fun u => some (u 0,passBack t u))) =
      (run core coreCode fuel 0 (coreInitial s pat input cfg)).map (fun u => (u 0,passBack t u))
    cases run core coreCode fuel 0 (coreInitial s pat input cfg) <;> rfl
  rw [child]
  cases h : run core coreCode fuel 0 (coreInitial s pat input cfg) with
  | none => rfl
  | some out =>
    simp [observe,passBack]

theorem returns_public {img : Array String} (gate : MatchRoute.check img = true)
    (promoted : Promotions.check img #[] .matchBackend = true)
    (core : World) (s : Store) (pat input cfg : Val) (P : Store → Prop)
    (body : Returns core coreCode 0 (coreInitial s pat input cfg) P) :
    ∃ n out, P out ∧ ∀ k, runPublic img core s pat input cfg (n+k) = some (observe out) := by
  obtain ⟨n,out,post,ran⟩ := body
  exact ⟨n,out,post,fun k => by rw [runPublic_exact gate promoted,ran k]; rfl⟩

end RegexRel.OneReader.MatchCheckedEntry
