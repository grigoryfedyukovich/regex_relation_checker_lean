module

public import RegexRel.SourceMatch.Trust.OnlineCuts
public import RegexRel.SourceMatch.Trust.OnlineLeafDemand
public import RegexRel.SourceMatch.Trust.OnlineCursorLeaf
public import RegexRel.SourceMatch.Trust.OnlineCursorRepeat

/-! A prefix-sensitive payload preflight. Each suspended call places its
owned storage in the active scope. Vector growth, recursive calls and
grammar continuations occur under thunks, so denial cannot enter a later
branch. Local non-bracket leaf values use the inherited label contract. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineCuts

open SourceMatch.Resource.FrontendLifetime
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter Pending leafBytes repeatBox)
open RustParserRecursive (Parsed Sequence nextChar concatNode altNode stopsConcat)
open ParserSites (Result)
open RegexSourceLanguage (Policy)
variable {mir : String}

structure Layer where
  atom : Nat → Plan Parsed
  concat : Pending → Nat → Plan Sequence
  branches : Pending → Nat → Plan Sequence
  alt : Nat → Plan Parsed

def Represents (g : Layer) (m : Grammar.Layer) : Prop :=
  (∀ i, Models (g.atom i) (m.atom i)) ∧
  (∀ v i, Models (g.concat v i) (m.concat v i)) ∧
  (∀ v i, Models (g.branches v i) (m.branches v i)) ∧
  (∀ i, Models (g.alt i) (m.alt i))

def localResult (p : Policy) (text : String) (i : Nat) :=
  ParserSites.atomStep p text (fun j => .error (ParserSites.abortAt text j)) i

def ClassPlan (im : ClassAllocation.Image mir) (p : Policy) (text : String)
    (s : ClassRoute.Ready) (bracket : Nat → Plan Parsed) : Prop :=
  ∀ i, nextChar text i = some '[' →
    Models (bracket i) (NestedParserStorage.classLeaf (NestedParserStorage.classRun im p s i)
      (localResult p text i))

def atom (p : Policy) (text : String) (bracket : Nat → Plan Parsed)
    (inner : Nat → Plan Parsed) (i : Nat) : Plan Parsed :=
  if nextChar text i = some '[' then bracket i
  else if nextChar text i = some '(' ∧ nextChar text (i+1) ≠ some '?' then
    after (inner (i+1)) fun t bytes =>
      charge .group i bytes (fun _ => ParserSites.groupEnd text i t)
  else
    let r := localResult p text i
    charge .leaf i (leafBytes r) (fun _ => r)

def concat (p : Policy) (text : String) (g : Layer) (v : Pending) (i : Nat) :
    Plan Sequence :=
  if stopsConcat text i then
    hold (.finalizing i v) (done .concatEnd i v.retained fun _ => ⟨[],i⟩)
  else
    after (hold (.concat i v) (g.atom i)) fun x bytes =>
    after (hold (.concat i v) (charge .repeat i bytes fun _ =>
      (ParserSites.repeatAt p text x.expr x.next).map fun (body,j) =>
        (body,j,bytes + repeatBox x.next j))) fun (body,j,kept) _ =>
    after (observe (.concatPush v kept) j (v.pushPeak kept)
      fun _ => g.concat (v.push kept) j) fun tail total =>
      done .concatReturn i total fun _ => ⟨body :: tail.expressions,tail.next⟩

def branches (text : String) (g : Layer) (v : Pending) (i : Nat) : Plan Sequence :=
  if nextChar text i = some '|' then
    after (hold (.branches i v) (g.concat .empty (i+1))) fun x bytes =>
    after (observe (.altPush v bytes) x.next (v.pushPeak bytes)
      fun _ => g.branches (v.push bytes) x.next) fun xs total =>
      done .branchReturn i total fun _ =>
        ⟨concatNode text (i+1) x.next x.expressions :: xs.expressions,xs.next⟩
  else hold (.finalizing i v) (done .branchesEnd i v.retained fun _ => ⟨[],i⟩)

def alt (text : String) (g : Layer) (i : Nat) : Plan Parsed :=
  after (hold (.seed i) (g.concat .empty i)) fun x bytes =>
    let v := Pending.first bytes
    after (observe (.initialize bytes) i v.live
      fun _ => g.branches v x.next) fun xs total =>
      done .altReturn i total fun _ =>
        ⟨altNode text i xs.next (concatNode text i x.next x.expressions) xs.expressions,xs.next⟩

def layer (p : Policy) (text : String) (bracket : Nat → Plan Parsed) : Nat → Layer
  | 0 =>
    let stop {α : Type} (i : Nat) : Plan α :=
      charge .cutoff i 0 fun _ => .error (ParserSites.abortAt text i)
    ⟨fun i => stop i,fun v i => hold (.concat i v) (stop i),
      fun v i => hold (.branches i v) (stop i),fun i => stop i⟩
  | n+1 =>
    let g := layer p text bracket n
    ⟨atom p text bracket g.alt,concat p text g,branches text g,alt text g⟩

theorem atom_exact (im : ClassAllocation.Image mir) (p : Policy) (text : String)
    (s : ClassRoute.Ready) (bracket : Nat → Plan Parsed) (hc : ClassPlan im p text s bracket)
    (inner : Nat → Plan Parsed) (earlier : Nat → Meter Parsed)
    (ih : ∀ j, Models (inner j) (earlier j)) (i : Nat) :
    Models (atom p text bracket inner i) (NestedParserStorage.atom im p text s earlier i) := by
  rw [atom,NestedParserStorage.atom]
  split
  · rename_i h
    have eq : ParserSites.atomStep p text (fun j => (earlier j).result) i =
        localResult p text i := by rw [localResult,ParserSites.atomStep,ParserSites.atomStep,h]; rfl
    rw [eq]
    exact hc i h
  · rw [Grammar.atom]
    split
    · exact after_exact (ih _) (fun _ _ => charge_exact _ _ _ _)
    · exact charge_exact _ _ _ _

theorem concat_exact (p : Policy) (text : String) (g : Layer) (m : Grammar.Layer)
    (ih : Represents g m) (v : Pending) (i : Nat) :
    Models (concat p text g v i) (Grammar.concat p text m v i) := by
  rw [concat,Grammar.concat]
  split
  · exact hold_exact (.finalizing i v) (done_exact _ _ _ _)
  · apply after_exact (hold_exact (.concat i v) (ih.1 i))
    intro x bytes
    apply after_exact (hold_exact (.concat i v) (charge_exact _ _ _ _))
    rintro ⟨body,j,kept⟩ _
    exact after_exact (observe_exact _ _ _ _ (ih.2.1 _ _)) (fun _ _ => done_exact _ _ _ _)

theorem branches_exact (text : String) (g : Layer) (m : Grammar.Layer)
    (ih : Represents g m) (v : Pending) (i : Nat) :
    Models (branches text g v i) (Grammar.branches text m v i) := by
  rw [branches,Grammar.branches]
  split
  · apply after_exact (hold_exact (.branches i v) (ih.2.1 _ _))
    intro x bytes
    exact after_exact (observe_exact _ _ _ _ (ih.2.2.1 _ _)) (fun _ _ => done_exact _ _ _ _)
  · exact hold_exact (.finalizing i v) (done_exact _ _ _ _)

theorem alt_exact (text : String) (g : Layer) (m : Grammar.Layer)
    (ih : Represents g m) (i : Nat) :
    Models (alt text g i) (Grammar.alt text m i) := by
  rw [alt,Grammar.alt]
  apply after_exact (hold_exact (.seed i) (ih.2.1 _ _))
  intro x bytes
  exact after_exact (observe_exact _ _ _ _ (ih.2.2.1 _ _)) (fun _ _ => done_exact _ _ _ _)

theorem layer_exact (im : ClassAllocation.Image mir) (p : Policy) (text : String)
    (s : ClassRoute.Ready) (bracket : Nat → Plan Parsed) (hc : ClassPlan im p text s bracket)
    (n : Nat) :
    Represents (layer p text bracket n) (NestedParserStorage.layer im p text s n) := by
  induction n with
  | zero =>
    rw [layer,NestedParserStorage.layer,Grammar.layer]
    exact ⟨fun _ => charge_exact _ _ _ _,
      fun v i => hold_exact (.concat i v) (charge_exact _ _ _ _),
      fun v i => hold_exact (.branches i v) (charge_exact _ _ _ _),
      fun _ => charge_exact _ _ _ _⟩
  | succ n ih =>
    rw [layer,NestedParserStorage.layer]
    exact ⟨atom_exact im p text s bracket hc _ _ ih.2.2.2, concat_exact p text _ _ ih,
      branches_exact text _ _ ih, alt_exact text _ _ ih⟩

/-- The global reservation grammar retains its original request and owner
order, with scalar and byte-offset reads taken from the initialized cursor. -/
def cursorAtom (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (bracket inner : Nat → Plan Parsed) (i : Nat) : Plan Parsed :=
  let route := im.norm.classes.sh.esc
  let cursor := route.cls.cursor
  let peek := OnlineCursorSteps.read cursor s
  if peek i = some '[' then bracket i
  else if peek i = some '(' ∧ peek (i+1) ≠ some '?' then
    after (inner (i+1)) fun t bytes =>
      charge .group i bytes (fun _ => OnlineCursorSteps.groupEnd cursor s i t)
  else
    let bytes := OnlineLeafDemand.demand peek (EscapeRoute.rules route) i
    charge .leaf i bytes fun _ => OnlineCursorLeaf.value im p s i

def cursorConcat (cursor : CursorRoute.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (g : Layer) (v : Pending) (i : Nat) : Plan Sequence :=
  if OnlineCursorSteps.stopsConcat cursor s i then
    hold (.finalizing i v) (done .concatEnd i v.retained fun _ => ⟨[],i⟩)
  else
    after (hold (.concat i v) (g.atom i)) fun x bytes =>
    after (hold (.concat i v) (charge .repeat i bytes fun _ =>
      (OnlineCursorRepeat.repeatAt cursor.lexical.parser.base.quant cursor p s x.expr x.next).map
        fun (body,j) => (body,j,bytes + repeatBox x.next j))) fun (body,j,kept) _ =>
    after (observe (.concatPush v kept) j (v.pushPeak kept)
      fun _ => g.concat (v.push kept) j) fun tail total =>
      done .concatReturn i total fun _ => ⟨body :: tail.expressions,tail.next⟩

def cursorBranches (cursor : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (g : Layer) (v : Pending) (i : Nat) : Plan Sequence :=
  if OnlineCursorSteps.read cursor s i = some '|' then
    after (hold (.branches i v) (g.concat .empty (i+1))) fun x bytes =>
    after (observe (.altPush v bytes) x.next (v.pushPeak bytes)
      fun _ => g.branches (v.push bytes) x.next) fun xs total =>
      done .branchReturn i total fun _ =>
        ⟨OnlineCursorSteps.concatNode s (i+1) x.next x.expressions :: xs.expressions,xs.next⟩
  else hold (.finalizing i v) (done .branchesEnd i v.retained fun _ => ⟨[],i⟩)

def cursorAlt (s : ClassRoute.Ready) (g : Layer) (i : Nat) : Plan Parsed :=
  after (hold (.seed i) (g.concat .empty i)) fun x bytes =>
    let v := Pending.first bytes
    after (observe (.initialize bytes) i v.live
      fun _ => g.branches v x.next) fun xs total =>
      done .altReturn i total fun _ =>
        ⟨OnlineCursorSteps.altNode s i xs.next
          (OnlineCursorSteps.concatNode s i x.next x.expressions) xs.expressions,xs.next⟩

def cursorLayer (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (bracket : Nat → Plan Parsed) : Nat → Layer
  | 0 =>
    let stop {α : Type} (i : Nat) : Plan α :=
      charge .cutoff i 0 fun _ => .error (ClassEntrySpans.abortAt s i)
    ⟨fun i => stop i,fun v i => hold (.concat i v) (stop i),
      fun v i => hold (.branches i v) (stop i),fun i => stop i⟩
  | n+1 =>
    let prev := cursorLayer im p s bracket n
    let cursor := im.norm.classes.sh.esc.cls.cursor
    ⟨cursorAtom im p s bracket prev.alt,cursorConcat cursor p s prev,cursorBranches cursor s prev,
      cursorAlt s prev⟩

theorem cursor_atom_eq (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (bracket inner : Nat → Plan Parsed) (i : Nat) :
    cursorAtom im p s bracket inner i = atom p s.state.input bracket inner i := by
  unfold cursorAtom atom
  dsimp only
  have read : OnlineCursorSteps.read im.norm.classes.sh.esc.cls.cursor s =
      nextChar s.state.input := funext (OnlineCursorSteps.read_exact _ s)
  rw [read]
  split
  · rfl
  · rename_i outside
    split
    · simp only [OnlineCursorSteps.group_end_exact]
    · rw [OnlineCursorLeaf.value_exact im p s i outside]
      unfold EscapeRoute.rules
      rw [ClassEscape.escape_program im.norm.classes.sh.esc.cls.cursor.lexical.parser,
        OnlineLeafDemand.exact_demand p s.state.input i outside]
      rfl

theorem cursor_concat_eq (cursor : CursorRoute.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (g : Layer) (v : Pending) (i : Nat) :
    cursorConcat cursor p s g v i = concat p s.state.input g v i := by
  have repeats := (Repetition.decode_iff.mp cursor.lexical.parser.base.repeated).2.1
  simp only [cursorConcat,concat,OnlineCursorSteps.stop_exact,repeats,OnlineCursorRepeat.repeat_exact]

theorem cursor_branches_eq (cursor : CursorRoute.Image mir) (s : ClassRoute.Ready)
    (g : Layer) (v : Pending) (i : Nat) :
    cursorBranches cursor s g v i = branches s.state.input g v i := by
  simp only [cursorBranches,branches,OnlineCursorSteps.read_exact,OnlineCursorSteps.concat_exact]

theorem cursor_alt_eq (s : ClassRoute.Ready) (g : Layer) (i : Nat) :
    cursorAlt s g i = alt s.state.input g i := by
  simp only [cursorAlt,alt,OnlineCursorSteps.alt_exact,OnlineCursorSteps.concat_exact]

/-- Every reached request, ambient scope, accepted prefix and result stay
identical when using the initialized cursor and deferring the leaf value. -/
theorem cursor_layer_eq (im : CharsetMatch.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (bracket : Nat → Plan Parsed) (n : Nat) :
    cursorLayer im p s bracket n = layer p s.state.input bracket n := by
  induction n with
  | zero => simp only [cursorLayer,layer,ClassEntrySpans.abort_at]
  | succ n ih =>
    rw [cursorLayer,layer,ih]
    dsimp only
    congr 1
    · funext i; exact cursor_atom_eq im p s bracket _ i
    · funext v i; exact cursor_concat_eq _ p s _ v i
    · funext v i; exact cursor_branches_eq _ s _ v i
    · funext i; exact cursor_alt_eq s _ i

theorem cursor_layer_exact (im : ClassAllocation.Image mir) (p : Policy) (s : ClassRoute.Ready)
    (bracket : Nat → Plan Parsed) (valid : ClassPlan im p s.state.input s bracket) (n : Nat) :
    Represents (cursorLayer im.base.base p s bracket n) (NestedParserStorage.layer im p s.state.input s n) := by
  rw [cursor_layer_eq]
  exact layer_exact im p s.state.input s bracket valid n

end RegexRel.SourceMatch.Trust.OnlineCuts
