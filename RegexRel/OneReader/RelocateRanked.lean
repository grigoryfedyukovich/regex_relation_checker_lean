import RegexRel.OneReader.GroupSccNextAtomGroupLocal
import RegexRel.OneReader.RelocateCursorEval
import RegexRel.OneReader.RelocateAtom

/-! Ranked induction over the installed machine. The two adapters mention
only the leaf tables inside atom and repeat. In particular, neither may
assume that a recursive call at the current depth has returned. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedRegistry ClosedStack
open ParserGroup (Id fixed Owner SccLocalBudget)
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

def AltBound (input : String) (child : Invoke) : Prop :=
  ∀ pos stop v, pos ≤ input.toList.length →
    child .alt (Owner input pos token) = some (v,Owner input stop token) →
    stop ≤ input.toList.length

theorem TokenSccSchedule.altBound {img : Array String} {policy : RegexSourceLanguage.Policy}
    {input : String} {cfg : Val} {depth level : Nat} {s : TokenSchedule}
    (known : TokenSccSchedule img policy input cfg depth s) (le : level ≤ depth) :
    AltBound input (tokenDispatch img policy.maxRepeat input cfg s level) := by
  intro pos stop v inside called
  cases level with
  | zero => cases called
  | succ n =>
    obtain ⟨p,shape,_,rank,_⟩ := tokenDispatch_in called
    have pe : some pos = some p := congrArg ParserGroup.readPos shape
    cases Option.some.inj pe
    let child := tokenDispatch img policy.maxRepeat input cfg s (n+1)
    let fuel := ParserGroup.sccFuel input pos
    have call := known.ranked (n+1) le .alt pos inside rank fuel (by simp [fuel,ParserGroup.sccFuel])
    obtain ⟨err,bound,eq⟩ :=
      ParserGroup.sccAltAnswer_actual policy input token child fuel pos inside call
    have same := (Prod.mk.inj (Option.some.inj (called.symm.trans eq))).2
    have index := congrArg ParserGroup.readPos same
    exact Nat.le_trans (Nat.le_of_eq (Option.some.inj index)) bound

def AtomTable (live : Bool) (m : Setup) (cfg : Val) (input : String) (slack : Nat) : Prop :=
  ∀ d, slack ≤ d → ∀ (child : Invoke) (k pos : Nat) (b : SccLocalBudget), 200 < k →
    pos ≤ input.toList.length → Covers m.fuel b →
    let W := parserWorld live m d .atom
    CarriesAt cfg child W.call → AltBound input child →
    W.tagNumber = ClassParser.tags ∧
      AtomCalls k b.atomBlocks input pos cfg
        (ParserAtomLeaves.groupWorld m.img b.atomClip b.atomClass
          (ParserGroup.sccRebaseAlt (realChild input cfg child) input cfg)) W

def RepeatTable (live : Bool) (m : Setup) (cfg : Val) (input : String)
    (limit slack : Nat) : Prop :=
  ∀ d, slack ≤ d → ∀ (child : Invoke) (k : Nat) (b : SccLocalBudget), 200 < k →
    Covers m.fuel b →
    let W := parserWorld live m d .repeat
    CarriesAt cfg child W.call →
    LibraryAt cfg k (ParserGroup.repeatWorld m.img child
      (tokenBrace m.img limit input b.braceNumber b.braceBlocks)) W

variable {m : Setup} {cfg : Val} {input : String} {policy : RegexSourceLanguage.Policy} {s : TokenSchedule}
    {depth level : Nat}

private def allowance (b : SccLocalBudget) : Id → Nat
  | .alt => b.altBlocks
  | .concat => b.concatBlocks
  | .repeat => b.repeatBlocks
  | .atom => b.atomBlocks
  | _ => b.cursorBlocks

private theorem allowance_le {b : SccLocalBudget} {f : Nat} (ok : Covers f b) (id : Id) :
    allowance b id ≤ f := by
  cases id
  · exact ok.alt
  · exact ok.concat
  · exact ok.rep
  · exact ok.atom
  all_goals exact ok.cursor

private theorem composite {live : Bool} {slack d k pos stop limit : Nat} {id : Id}
    {child : Invoke} {b : SccLocalBudget} {v : Val}
    (h : GroupReady m) (atom : AtomTable live m cfg input slack)
    (repeat_ : RepeatTable live m cfg input limit slack) (enough : slack ≤ d+1)
    (flat : solid cfg = true) (value : solid v = true) (inside : pos ≤ input.toList.length)
    (room : 200 < k) (cover : Covers m.fuel b)
    (ih : CarriesAt cfg child (parserWorld live m (d+1) id).call)
    (bound : AltBound input child)
    (old : TokenBodyRun m.img limit input cfg child b id pos stop v)
    (main : ¬ CursorBody id) :
    InstalledAt cfg (parserWorld live m (d+1) id) k (fixed.main id)
      (allowance b id) input pos stop v := by
  have services (i : Id) (other : i ≠ .atom) :=
    group_services live d h.library h.fuel (h.service i other)
  cases id with
  | alt =>
    have t := services .alt (by decide)
    exact alt_at ih room (group_library_of_success room t.table).borrowed
      (group_ops_of_constants t.tags t.constants) flat value old
  | concat =>
    have t := services .concat (by decide)
    exact concat_at ih room (group_library_of_success room t.table).borrowed
      (group_ops_of_constants t.tags t.constants) flat value old
  | «repeat» =>
    have t := services .repeat (by decide)
    have lib := repeat_ (d+1) enough child k b room cover ih
    refine repeat_at ih room lib ?_ flat value old
    intro c a y p
    have ops := group_ops_of_constants (k := k) (invoke := child) t.tags t.constants c a y p
    exact ⟨ops.tag,ops.const⟩
  | atom =>
    obtain ⟨tags,calls⟩ := atom (d+1) enough child k pos b room inside cover ih bound
    exact fun more S c a y p brr held =>
      atom_from_scc room tags calls flat value old more S c a y p brr.1 brr.2 held
  | offset | peek | bump => exact (main (by simp [CursorBody])).elim

private theorem cursorAt {live : Bool} {d pos stop limit : Nat} {id : Id} {v : Val}
    {parent : String} {child : Invoke} {b : SccLocalBudget}
    (h : GroupReady m) (caller : Ordinary parent)
    (inside : pos ≤ input.toList.length) (cover : Covers m.fuel b)
    (facts : ParserGroup.SccCursorFacts input token b.cursorDepth b.cursorBlocks)
    (old : TokenBodyRun m.img limit input cfg child b id pos stop v)
    (cursor : CursorBody id) :
    Writes ((engine live m).eval (d+1+1+1) (.direct parent)).call
      (parserName id) input pos stop v := by
  rcases cursor with rfl | rfl | rfl <;>
    simp only [TokenBodyRun] at old <;> obtain ⟨hv,hs,_⟩ := old <;> subst v <;> subst stop
  · exact h.install live caller (d+1+1) .peek cover.cursor fun _ room =>
      peek_installed room (group_services live (d+1) h.library h.fuel (h.service .peek (by decide)))
        (facts.1 pos inside).1
  · exact h.offset live caller d cover.cursor inside facts
  · exact h.bump live caller d cover.cursor inside facts

/-- Lower levels use the very same machine, input and configuration.
Selection, fresh widths, and the common fuel allowance are internal to
the induction. Only the two outgoing leaf tables remain parameters. -/
theorem TokenSccSchedule.carries {live : Bool} {slack : Nat}
    (known : TokenSccSchedule m.img policy input cfg depth s)
    (h : GroupReady m) (flat : solid cfg = true)
    (fuel : scheduleFuel depth input.toList.length s ≤ m.fuel)
    (atom : AtomTable live m cfg input slack)
    (repeat_ : RepeatTable live m cfg input policy.maxRepeat slack)
    (le : level ≤ depth) {parent : String} (caller : Ordinary parent) :
    CarriesAt cfg (tokenDispatch m.img policy.maxRepeat input cfg s level)
      ((engine live m).eval (level+slack+2) (.direct parent)).call := by
  induction level generalizing parent with
  | zero =>
    intro name id named o v next called
    simp [tokenDispatch] at called
  | succ level ih =>
    intro name id named o v next called
    have actual := identify_iff.mp named
    subst name
    obtain ⟨pos,stop,rfl,rfl,inside,_,value,old⟩ := known.old_run le called
    refine ⟨.str input,charList input,pos,stop,rfl,rfl,rfl,charList_solid input,value,?_⟩
    have cover := schedule_covers fuel id le inside
    rw [Nat.succ_add]
    by_cases cursor : CursorBody id
    · obtain ⟨j,n,fixed_,facts⟩ := known.cursor
      have fact : ParserGroup.SccCursorFacts input token (s (level+1) id pos).cursorDepth
          (s (level+1) id pos).cursorBlocks := by
        rw [(fixed_ _ _ _).1,(fixed_ _ _ _).2]
        exact facts
      have answer := cursorAt (live := live) (d := level+slack) h caller inside cover fact old cursor
      exact fun S c a y p _ held => answer S c a y p held
    obtain ⟨k,room,pick⟩ := eval_parser_on live h.image caller id
    have child := ih (by omega) (parser_ordinary id)
    have exec := composite (d := level+slack+1) h atom repeat_ (by omega) flat value
      inside room cover child (known.altBound (by omega)) old cursor
    intro S c a y p borrow held
    have bound := allowance_le cover id
    obtain ⟨Y,put_,done⟩ := exec (m.fuel - allowance (s (level+1) id pos) id) S c a y p borrow held
    rw [Nat.add_sub_of_le bound] at done
    exact ⟨Y,put_,(pick (level+slack+2) _ _).trans done⟩

#print axioms TokenSccSchedule.carries
end RegexRel.OneReader.Relocate
