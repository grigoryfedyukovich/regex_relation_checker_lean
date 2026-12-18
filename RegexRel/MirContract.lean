module

public import RegexRel.MirCost
public import RegexRel.AnalysisContract

@[expose] public section
namespace RegexRel.MirContract

open MirTrace MirLocals MirEntry MirLoop MirCost
open RustNfaArena
open RustNfaMatch (Report prefixStates)
open RustPublicParsedMatch (sourceWord)
open RustParserAnchors (checkedWhole)
open RegexSourceLanguage (Policy PatternLanguage)
open AnalysisFiles (extract pinned)
open AnalysisFirstStop (Earliest tests)
open AnalysisGateway (project)
open SlicePublic (Fits)

/-- A budget counts executed blocks. Arrival at the return costs zero. -/
def drive {α : Type} (m : MirTrace.Machine α) :
    Nat → State α → Option (List Nat × State α)
  | 0, s => if m.graph s.1 = .ret then some ([],s) else none
  | n+1, s =>
    if m.graph s.1 = .ret then some ([],s) else do
      let u ← step m s
      let (xs,t) ← drive m n u
      return (s.1 :: xs,t)

theorem drives {α} {m : MirTrace.Machine α} {s xs t n}
    (path : Ends m s xs t) (budget : xs.length ≤ n) : drive m n s = some (xs,t) := by
  induction xs generalizing s n with
  | nil =>
    obtain ⟨h,stop⟩ := path
    cases (Option.some.inj (show some s = some t from h))
    cases n <;> rw [drive,ite_eq_left stop]
  | cons pc xs ih =>
    obtain ⟨eq,u,next,tail⟩ := cons_iff.mp path.1
    have more : m.graph s.1 ≠ .ret := by
      intro ret
      rw [halted ret] at next
      contradiction
    cases n with
    | zero => simp at budget
    | succ n =>
      have rest := ih (s := u) (n := n) ⟨tail,path.2⟩ (Nat.le_of_succ_le_succ budget)
      subst pc
      simp only [drive,ite_eq_right more,Option.bind_eq_bind,next,Option.bind_some,
        rest,Option.pure_def]

def decoded (p : MirBlocks.Flags) (c : Context) : MirTrace.Machine Regs :=
  ⟨MirBlocks.program p,act c,test c⟩

def execute (text : String) (c : Context) (fuel : Nat) : Option (List Nat × State Regs) :=
  (MirBlocks.load text).bind fun p => drive (decoded p c) fuel boot

def Valid (text : String) (c : Context) (xs : List Nat) (z : State Regs) : Prop :=
  ∃ p, MirBlocks.load text = some p ∧ Ends (decoded p c) boot xs z

theorem valid_iff (text : String) (c : Context) (xs : List Nat) (z : State Regs) :
    Valid text c xs z ↔ text = MirBlocks.listing ∧ Ends (machine c) boot xs z := by
  constructor
  · rintro ⟨p,ok,path⟩
    obtain ⟨bound,rfl⟩ := (MirBlocks.load_iff _ _).mp ok
    exact ⟨bound,path⟩
  · rintro ⟨bound,path⟩
    exact ⟨_,(MirBlocks.load_iff _ _).mpr ⟨bound,rfl⟩,path⟩

theorem mismatch {text} (diff : text ≠ MirBlocks.listing) (c : Context) (fuel : Nat) :
    execute text c fuel = none := by rw [execute,MirBlocks.refused diff]; rfl

def cost (r : Report) :=
  5 + 12*r.position.cursor + 4*r.position.seen.card + lastCost r.stop

theorem unique_execution {c : Context} {r : Report} {text}
    (image : text = MirBlocks.listing)
    (fits : c.subject.length ≤ maxWord)
    (ran : SliceBackend.backend SliceReplay.original c.debug c.g c.slots c.cap c.deadline
      (ms c) c.subject = some r) :
    ∃ xs, Exact r xs ∧ execute text c (cost r) = some (xs,halt (expected c r)) ∧
      ∀ ys z, Valid text c ys z ↔ ys = xs ∧ z = halt (expected c r) := by
  obtain ⟨tail,path,shape⟩ := complete fits ran
  have exactCost := exact_trace path shape
  have budget : (initTrace ++ tail).length = cost r := exactCost.2.2.2.2.2.1
  refine ⟨_,exactCost,?_,?_⟩
  · have loaded := (MirBlocks.load_iff text MirBlocks.original).mpr ⟨image,rfl⟩
    rw [execute,loaded,Option.bind_some]
    exact drives path budget.le
  · intro ys z
    rw [valid_iff]
    constructor
    · exact fun h => MirTrace.unique h.2 path
    · rintro ⟨rfl,rfl⟩
      exact ⟨image,path⟩

def clock (nanos : Nat → Nat) (i : Nat) := nanos i / 1000000

/-- Four checked source files, one accepted compiler listing and a bounded
subject yield a unique returning execution of the projected machine. -/
theorem contract (cs ns a t text : String) (ok : extract cs ns a t = pinned)
    (image : text = MirBlocks.listing)
    (debug : Bool) (policy : Policy) (resources : Resources) (pattern s : String)
    (cap d : Nat) (nanos : Nat → Nat) (out : RustParserRecursive.Parsed)
    (sameWord : resources.wordMax = policy.wordMax) (positiveWord : 1 ≤ policy.wordMax)
    (repeatFits : policy.maxRepeat ≤ policy.wordMax)
    (parsed : checkedWhole policy pattern = .ok out)
    (room : RustNfaCompile.BuildEnvelope resources [] out.expr)
    (fits : s.length ≤ maxWord) :
    ∃ g start keys r xs,
      RustNfaCompile.fromExpr resources out.expr = some g ∧
      RustNfaStep.startSubset g resources.stateSlots = some start ∧
      prefixStates g resources.stateSlots (sourceWord s) start = some keys ∧
      (let c : Context := ⟨g,resources.stateSlots,debug,s,cap,d,nanos⟩
       let o := project g.states.length cap d s r
       Exact r xs ∧ execute text c (cost r) = some (xs,halt (expected c r)) ∧
       (∀ ys z, Valid text c ys z ↔ ys = xs ∧ z = halt (expected c r)) ∧
       AnalysisContract.check (extract cs ns a t) debug policy resources pattern s cap d (clock nanos) =
         .ok (some (.returned "in_process_automata" o)) ∧
       Earliest cap d 0 (tests (clock nanos) 0 {start} keys.tail)
         r.position.cursor (AnalysisExecute.reason r.stop) ∧
       MatchExactAdmission.Charges s.length r ∧
       o.visited = (expected c r).visited ∧ o.generated = (expected c r).generated ∧
       (o.witness = some ⟨s,"in_language",s.length⟩ ↔ (expected c r).witness = some s) ∧
       AnalysisContract.Answers o.verdict (sourceWord s ∈ PatternLanguage policy pattern.toList)
         (Fits keys s cap d (clock nanos))) := by
  obtain ⟨g,start,keys,r,built,first,route,ran,_,reported,earliest,charges,_,_,_,_,_,answers⟩ :=
    AnalysisContract.contract cs ns a t ok debug policy resources pattern s cap d (clock nanos)
      out sameWord positiveWord repeatFits parsed room
  let c : Context := ⟨g,resources.stateSlots,debug,s,cap,d,nanos⟩
  obtain ⟨xs,counts,driven,all⟩ := unique_execution (c := c) image fits ran
  obtain ⟨vis,gen,wit,_⟩ := AnalysisDispatch.projection g.states.length cap d s r
  have raw := MirEntry.output c r (s.length - r.polls)
  exact ⟨g,start,keys,r,xs,built,first,route,counts,driven,all,reported,earliest,charges,
    vis,gen,wit.trans raw.2.2.2.2.1.symm,answers⟩

end RegexRel.MirContract
