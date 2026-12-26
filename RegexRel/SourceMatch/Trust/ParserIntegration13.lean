module

public import RegexRel.SourceMatch.Trust.LeafBridge13
public import RegexRel.SourceMatch.Trust.ParserEntry13
public import RegexRel.SourceMatch.Trust.RepeatCaller11

/-! Compose the reached dispatcher, group caller, sequence control and
finalizers by induction on the same four-phase parser budget. The
group, dot, escape, class, ordinary atoms and repetition consume the
reached interpreter results. Formatting and physical native effects
retain their existing model boundary. This theorem is a recursive *projection*
refinement, not a proof of native effects or the residual services. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserIntegration13

open RustParserRecursive (Parsed Sequence nextChar stopsConcat concatNode altNode)
open ParserSites (Result Layer)
open RegexSourceLanguage (Policy)

structure Image (mir : String) where
  leaves : LeafBridge13.Image mir
  address : MatchRelB2MirEndpoint.Address
  atom : AtomDispatch13.Image (Artifact.rows mir)
  group : GroupCaller13.Image (Artifact.rows mir)
  controls : ParserControls13.Image (Artifact.rows mir)
  finalizers : ParserSequence13.Image (Artifact.rows mir)
  repeats : RepeatCaller11.Program (Artifact.rows mir)

abbrev Image.cursor (im : Image mir) : CursorRoute.Image mir := im.leaves.cursor

def atomStep (im : Image mir) (p : Policy) (s : CursorRoute.State)
    (inner : Nat → Result Parsed) (i : Nat) : Option (Result Parsed) := do
  match ← AtomDispatch13.route im.atom im.cursor s i with
  | none => return .error (ParserSites.abortAt s.input i)
  | some reached =>
    if reached.dest = 17 then GroupCaller13.run im.group im.controls im.cursor s inner i
    else if reached.dest = 15 then LeafBridge13.dot im.leaves im.address p s i
    else if reached.dest = 16 then
      if ready : s.entries = RustParserStream.charIndices s.input ∧ s.input.utf8ByteSize < 2^64 then
        return LeafBridge13.classValue im.leaves im.address p ⟨s,ready.1,ready.2⟩ i
      else none
    else if reached.dest = 14 then LeafBridge13.escapeChecked im.leaves im.address p s i reached.item
    else return LeafBridge13.ordinary im.leaves p reached

theorem destination_group (ch : Char) : AtomDispatch13.destination ch = 17 ↔ ch = '(' := by
  unfold AtomDispatch13.destination
  split_ifs <;> simp_all

theorem destination_dot (ch : Char) : AtomDispatch13.destination ch = 15 ↔ ch = '.' := by
  unfold AtomDispatch13.destination
  split_ifs <;> simp_all

theorem destination_class (ch : Char) : AtomDispatch13.destination ch = 16 ↔ ch = '[' := by
  unfold AtomDispatch13.destination
  split_ifs <;> simp_all

theorem destination_escape (ch : Char) : AtomDispatch13.destination ch = 14 ↔ ch = '\\' := by
  unfold AtomDispatch13.destination
  split_ifs <;> simp_all

theorem atom_exact (im : Image mir) (p : Policy) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (inner : Nat → Result Parsed) (i : Nat) :
    atomStep im p s inner i = some (ParserSites.atomStep p s.input inner i) := by
  unfold atomStep
  rw [im.atom.route_exact im.cursor s entries width i]
  unfold ParserSites.atomStep nextChar
  cases seen : RustParserStream.peek s.input i with
  | none => rfl
  | some e =>
    simp only [Option.map_some,Bind.bind,Option.bind_some,destination_group,destination_dot,destination_class,destination_escape]
    by_cases opens : e.character = '('
    · rw [ite_eq_left opens,opens]
      exact im.group.exact im.controls im.cursor s entries width inner i e seen opens
    · rw [ite_eq_right opens]
      by_cases isDot : e.character = '.'
      · rw [ite_eq_left isDot,isDot]
        exact LeafBridge13.dot_exact im.leaves im.address p s entries width i e seen isDot
      · rw [ite_eq_right isDot]
        by_cases isClass : e.character = '['
        · rw [ite_eq_left isClass,dite_eq_left (And.intro entries width),isClass]
          exact congrArg some (LeafBridge13.class_exact im.leaves im.address p ⟨s,entries,width⟩ i)
        · rw [ite_eq_right isClass]
          by_cases isEscape : e.character = '\\'
          · rw [ite_eq_left isEscape,isEscape]
            exact LeafBridge13.escape_checked_exact im.leaves im.address p s i e entries width seen
          · rw [ite_eq_right isEscape]
            have h := LeafBridge13.ordinary_exact im.leaves p s.input i e opens isDot isClass isEscape
            split <;> simp_all

def catStep (im : Image mir) (p : Policy) (s : CursorRoute.State)
    (a : Nat → Result Parsed) (rest : Nat → Result Sequence) (i : Nat) : Option (Result Sequence) := do
  let dest ← (ParserChoiceBridge13.read im.cursor s i).map im.controls.code.val.concat.run
  match dest with
  | 16 => return .ok ⟨[],i⟩
  | 9 =>
    match a i with
    | .error f => return .error f
    | .ok x =>
      if ready : s.entries = RustParserStream.charIndices s.input ∧ s.input.utf8ByteSize < 2^64 then
        let repeated ← im.repeats.repeatAt im.cursor p ⟨s,ready.1,ready.2⟩ x.expr x.next
        return do
          let (body,j) ← repeated
          let tail ← rest j
          pure ⟨body::tail.expressions,tail.next⟩
      else none
  | _ => none

theorem cat_exact (im : Image mir) (p : Policy) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64)
    (a : Nat → Result Parsed) (rest : Nat → Result Sequence) (i : Nat) :
    catStep im p s a rest i = some (ParserSites.concatStep p s.input a rest i) := by
  rw [catStep,ParserChoiceBridge13.concatenation im.controls im.cursor s entries,ParserSites.concatStep]
  cases stopped : stopsConcat s.input i
  · simp only [Bool.false_eq_true,↓reduceIte,Bind.bind,Option.bind_some]
    cases first : a i with
    | error f => rfl
    | ok x =>
      simp only [dite_eq_left (And.intro entries width)]
      rw [im.repeats.repeat_exact im.cursor p ⟨s,entries,width⟩ x.expr x.next,
        OnlineCursorRepeat.repeat_exact im.cursor p ⟨s,entries,width⟩ x.expr x.next]
      rfl
  · rfl

def finishCat (im : Image mir) (s : CursorRoute.State) (i : Nat) (x : Sequence) :
    Option RustAstAdapter.Expr :=
  (CursorRoute.offset im.cursor.program {s with pos := i}).bind
    (fun initial => ParserSequence13.finishConcat im.finalizers.code.val initial x.expressions)

def finishAlt (im : Image mir) (s : CursorRoute.State) (i : Nat) (first : RustAstAdapter.Expr) (tail : Sequence) :
    Option RustAstAdapter.Expr :=
  (CursorRoute.offset im.cursor.program {s with pos := i}).bind
    (fun initial => ParserSequence13.finishAlt im.finalizers.code.val initial first tail.expressions)

def branchStep (im : Image mir) (s : CursorRoute.State)
    (cat tail : Nat → Result Sequence) (i : Nat) : Option (Result Sequence) := do
  let dest ← (ParserChoiceBridge13.read im.cursor s i).map im.controls.code.val.alt.run
  match dest with
  | 23 => return .ok ⟨[],i⟩
  | 16 =>
    let bumped ← CursorRoute.bump im.cursor.program {s with pos := i}
    match cat bumped.next with
    | .error f => return .error f
    | .ok x =>
      match tail x.next with
      | .error f => return .error f
      | .ok xs =>
        let first ← finishCat im s bumped.next x
        return .ok ⟨first::xs.expressions,xs.next⟩
  | _ => none

theorem branch_exact (im : Image mir) (p : Policy) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (fuel i : Nat) :
    branchStep im s (ParserSites.layer p s.input fuel).cat (ParserSites.layer p s.input fuel).branches i =
      some (ParserSites.branchesStep s.input (ParserSites.layer p s.input fuel).cat
        (ParserSites.layer p s.input fuel).branches i) := by
  rw [branchStep,ParserChoiceBridge13.alternative im.controls im.cursor s entries,ParserSites.branchesStep]
  by_cases bar : nextChar s.input i = some '|'
  · rw [ite_eq_left bar,ite_eq_left bar]
    obtain ⟨e,seen,_⟩ := Option.map_eq_some_iff.mp bar
    simp only [Bind.bind,Option.bind_some]
    rw [CursorRoute.bump_exact im.cursor s entries width,seen]
    simp only [Option.bind_some]
    cases cat : (ParserSites.layer p s.input fuel).cat (i+1) with
    | error f => rfl
    | ok x =>
      cases rest : (ParserSites.layer p s.input fuel).branches x.next with
      | error f => simp [rest,Except.bind]
      | ok xs =>
        simp only [rest,Except.bind]
        rw [show finishCat im s (i+1) x = some (concatNode s.input (i+1) x.next x.expressions) from
          im.finalizers.concat_layer im.cursor s entries p fuel (i+1) x cat]
        rfl
  · rw [ite_eq_right bar,ite_eq_right bar]; rfl

def altStep (im : Image mir) (s : CursorRoute.State)
    (cat tail : Nat → Result Sequence) (i : Nat) : Option (Result Parsed) := do
  match cat i with
  | .error f => return .error f
  | .ok x =>
    match tail x.next with
    | .error f => return .error f
    | .ok xs =>
      let first ← finishCat im s i x
      let out ← finishAlt im s i first xs
      return .ok ⟨out,xs.next⟩

theorem alt_exact (im : Image mir) (p : Policy) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input) (fuel i : Nat) :
    altStep im s (ParserSites.layer p s.input fuel).cat (ParserSites.layer p s.input fuel).branches i =
      some (ParserSites.altStep s.input (ParserSites.layer p s.input fuel).cat
        (ParserSites.layer p s.input fuel).branches i) := by
  rw [altStep,ParserSites.altStep]
  cases cat : (ParserSites.layer p s.input fuel).cat i with
  | error f => rfl
  | ok x =>
    cases rest : (ParserSites.layer p s.input fuel).branches x.next with
    | error f => simp only [Bind.bind,Except.bind,rest] <;> rfl
    | ok xs =>
      simp only [rest,Bind.bind,Except.bind]
      rw [show finishCat im s i x = some (concatNode s.input i x.next x.expressions) from
        im.finalizers.concat_layer im.cursor s entries p fuel i x cat]
      simp only [Option.bind_some]
      rw [show finishAlt im s i (concatNode s.input i x.next x.expressions) xs =
        some (altNode s.input i xs.next (concatNode s.input i x.next x.expressions) xs.expressions) from
          im.finalizers.alt_layer im.cursor s entries p fuel i x xs cat rest]
      rfl

def fallback (s : CursorRoute.State) (i : Nat) : Result α := .error (ParserSites.abortAt s.input i)

def layer (im : Image mir) (p : Policy) (s : CursorRoute.State) : Nat → Layer
  | 0 => ⟨fallback s,fallback s,fallback s,fallback s⟩
  | fuel+1 =>
    let prev := layer im p s fuel
    ⟨fun i => (atomStep im p s prev.alt i).getD (fallback s i),
     fun i => (catStep im p s prev.leaf prev.cat i).getD (fallback s i),
     fun i => (branchStep im s prev.cat prev.branches i).getD (fallback s i),
     fun i => (altStep im s prev.cat prev.branches i).getD (fallback s i)⟩

theorem all_depths (im : Image mir) (p : Policy) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (fuel : Nat) :
    layer im p s fuel = ParserSites.layer p s.input fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [layer,ParserSites.layer,ih]
    dsimp only
    have a : (fun i => (atomStep im p s (ParserSites.layer p s.input n).alt i).getD (fallback s i)) =
        ParserSites.atomStep p s.input (ParserSites.layer p s.input n).alt := by
      funext i
      rw [atom_exact im p s entries width]; rfl
    have c : (fun i => (catStep im p s (ParserSites.layer p s.input n).leaf
        (ParserSites.layer p s.input n).cat i).getD (fallback s i)) =
        ParserSites.concatStep p s.input (ParserSites.layer p s.input n).leaf (ParserSites.layer p s.input n).cat := by
      funext i
      rw [cat_exact im p s entries width]; rfl
    have b : (fun i => (branchStep im s (ParserSites.layer p s.input n).cat
        (ParserSites.layer p s.input n).branches i).getD (fallback s i)) =
        ParserSites.branchesStep s.input (ParserSites.layer p s.input n).cat (ParserSites.layer p s.input n).branches := by
      funext i
      rw [branch_exact im p s entries width]; rfl
    have t : (fun i => (altStep im s (ParserSites.layer p s.input n).cat
        (ParserSites.layer p s.input n).branches i).getD (fallback s i)) =
        ParserSites.altStep s.input (ParserSites.layer p s.input n).cat (ParserSites.layer p s.input n).branches := by
      funext i
      rw [alt_exact im p s entries]; rfl
    rw [a,c,b,t]

def execute (im : Image mir) (entry : ParserEntry13.Image (Artifact.rows mir))
    (anchors : AnchorBridge12.Image (Artifact.rows mir)) (p : Policy) (input : String) :
    Option (Result Parsed) :=
  ParserEntry13.execute entry im.cursor anchors input fun initial =>
    (layer im p initial (6*(initial.input.toList.length+1))).alt initial.pos

theorem parse_exact (im : Image mir) (entry : ParserEntry13.Image (Artifact.rows mir))
    (anchors : AnchorBridge12.Image (Artifact.rows mir)) (p : Policy) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    execute im entry anchors p input = some (ParserSites.parse p input) := by
  unfold execute ParserEntry13.execute
  rw [CursorRoute.init_exact im.cursor input]
  let initial := Parser.Cursor.init Parser.Cursor.canonical input
  change ParserEntry13.run entry.code.val im.cursor anchors initial
    ((layer im p initial (6*(initial.input.toList.length+1))).alt initial.pos) = _
  rw [all_depths im p initial rfl width]
  have baseline := entry.parse_exact im.cursor anchors p input width
  unfold ParserEntry13.execute at baseline
  rw [CursorRoute.init_exact im.cursor input] at baseline
  exact baseline

end RegexRel.SourceMatch.Trust.ParserIntegration13
