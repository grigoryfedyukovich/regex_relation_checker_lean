module

public import RegexRel.SourceMatch.Trust.ClassUnionStorage
public import RegexRel.SourceMatch.Trust.ClassAllocationPrefix

/-!
Successful members of a bracket retain their lexical interpretation even
when a later scanner call returns an error. This invariant supplies the
raw vector shape and the width bounds without assuming a successful close.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassScannerStorage

open ClassUnionStorage (ready singleton_ready)
open ClassAllocationPrefix (Operand Scan)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy ClassToken ClassItem Escape)
open RustCharsetPrimitives (u32Max)

def Typed (policy : Policy) (item : Operand) : Prop :=
  ∃ first, item.1.meaning policy first = .ok item.2

theorem member_typed (im : EscapeRoute.Image mir) (policy : Policy) (input : String)
    (first : Bool) (i k : Nat) (tok : ClassItem) (value : CharClass)
    (got : (ClassCleanup.member im policy input first i k tok).output = .ok value) :
    Typed policy (tok,value) := by
  rw [ClassCleanup.member_output, EscapeRoute.interpret_exact, EscapeRoute.rules,
    im.cls.cursor.lexical.parser.expected, ClassEscape.escape_program,
    ClassRoute.controls_exact, ClassEscape.interpret_exact, ClassLoop.interpret_exact] at got
  exact ⟨first, (ParserSites.item_eq policy input first i k tok).symm.trans
    (congrArg ParserSites.projectHit got)⟩

theorem scan_typed (p : ClassCleanup.Program) (im : EscapeRoute.Image mir) (policy : Policy)
    (s : ClassRoute.Ready) (start fuel : Nat) (seen : Bool) (i count : Nat) :
    ∀ entry ∈ (ClassAllocationPrefix.walk p im policy s start fuel seen i count).members,
      Typed policy entry := by
  induction fuel generalizing seen i count with
  | zero => simp [ClassAllocationPrefix.walk]
  | succ n ih =>
    rw [ClassAllocationPrefix.walk]
    dsimp only
    split
    · generalize ClassLoop.head (ClassRoute.controls im.cls) seen
          (ClassRoute.peek im.cls.cursor.program s.state i) = edge
      by_cases eof : edge = 17
      · subst edge; simp [Scan.failed]
      by_cases close : edge = 19
      · subst edge
        cases ClassRoute.take im.cls.cursor.program s.state i with
        | none => simp
        | some pulled =>
          obtain ⟨_,next⟩ := pulled
          by_cases good : im.cls.program.closeBump = 20 <;> simp [good]
      by_cases member : edge = 27
      · subst edge
        cases ClassRoute.item im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls)
            s.state seen i with
        | none =>
          obtain ⟨_,_⟩ := ClassCleanup.incomplete im policy s (!seen) i
          simp [Scan.failed]
        | some next =>
          obtain ⟨tok,k⟩ := next
          dsimp only
          cases read : (ClassCleanup.member im policy s.state.input (!seen) i k tok).output with
          | error hit => simp [Scan.failed]
          | ok value =>
            dsimp only
            cases ClassCleanup.commit p tok count with
            | none => simp
            | some emitted =>
              intro entry found
              change entry ∈ (tok,value) :: _ at found
              rcases List.mem_cons.mp found with rfl | tail
              · exact member_typed im policy s.state.input (!seen) i k tok value read
              · exact ih true k (count + 1) entry tail
      · split <;> first | contradiction | simp
    · simp

theorem entries_typed (p : ClassCleanup.Program) (im : EscapeRoute.Image mir)
    (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    ∀ entry ∈ (ClassAllocationPrefix.entries p im policy s i).scan.members, Typed policy entry := by
  unfold ClassAllocationPrefix.entries
  split
  · simp
  · exact scan_typed p im policy s i _ false _ 0

private theorem char_fits (c : Char) : c.toNat ≤ u32Max :=
  RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar c)

private theorem escaped_lower (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (code : Char) (value : CharClass) :
    ClassAllocationPrefix.lower im a policy (.unit (.escaped code), value) =
      .ok (.unit (.escaped code),
        ((MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape true code)).map
          (RustCharsetAlphabet.encodeClass policy.alphabet)).getD
          (match value with
          | .interval bounds => [bounds]
          | _ => RustCharsetAlphabet.encodeClass policy.alphabet value)) := by
  have lowerCall : CharsetMatch.runShorthand im.ops.program im.norm.program im.norm.classes.sh.program
      policy.alphabet (some a.value) code =
        some (.ok ((MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape true code)).map
          (RustCharsetAlphabet.encodeClass policy.alphabet))) := by
    rw [CharsetMatch.shorthand_exact, im.norm.classes.sh.expected, ShorthandRoute.run_policy_exact]
  cases value <;> simp only [ClassAllocationPrefix.lower, CharsetMatch.lower, lowerCall] <;> rfl

/-- A successful lexical interpretation implies lowering success with the
raw Rust operand. Its token is unchanged and its vector is bounded and
normalized. This holds for each completed member of a faulty bracket. -/
theorem lower_typed (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (entry : Operand) (typed : Typed policy entry) :
    ∃ incoming, ClassAllocationPrefix.lower im a policy entry = .ok (entry.1,incoming) ∧ ready incoming := by
  obtain ⟨tok,value⟩ := entry
  obtain ⟨first, meaningful⟩ := typed
  change tok.meaning policy first = .ok value at meaningful
  cases tok with
  | unit atom =>
    cases atom with
    | raw c =>
      have same : value = RegexRel.literal c.toNat := by
        by_cases slash : c = '\\'
        · simp [ClassItem.meaning, ClassToken.meaning, slash, Bind.bind, Except.bind] at meaningful
        by_cases close : c = ']' ∧ first = false
        · simp [ClassItem.meaning, ClassToken.meaning, close, Bind.bind, Except.bind] at meaningful
        by_cases allowed : RegexSourceLanguage.acceptsChar policy c = true
        · simpa [ClassItem.meaning, ClassToken.meaning, slash, close, allowed, Bind.bind,
            Except.bind,Pure.pure,Except.pure] using (meaningful.symm)
        · simp [ClassItem.meaning,ClassToken.meaning,slash,close,allowed,Bind.bind,Except.bind] at meaningful
      subst value
      exact ⟨_,ClassAllocationPrefix.raw_singleton _ _ _ _,singleton_ready (Nat.le_refl _) (char_fits c)⟩
    | escaped code =>
      cases dispatch : RegexSourceLanguage.escape true code with
      | error why =>
        simp [ClassItem.meaning,ClassToken.meaning, dispatch, Bind.bind, Except.bind] at meaningful
      | ok parsed =>
        cases parsed with
        | literal c =>
          by_cases allowed : RegexSourceLanguage.acceptsChar policy c = true
          · have same : RegexRel.literal c.toNat = value := by
              simpa [ClassItem.meaning,ClassToken.meaning,dispatch,allowed,Bind.bind,Except.bind,
                Pure.pure,Except.pure] using meaningful
            subst value
            refine ⟨[⟨c.toNat,c.toNat⟩],?_,singleton_ready (Nat.le_refl _) (char_fits c)⟩
            rw [escaped_lower, dispatch]
            rfl
          · simp [ClassItem.meaning,ClassToken.meaning,dispatch,allowed,Bind.bind,Except.bind] at meaningful
        | charSet set =>
          have same : set = value := by
            simpa [ClassItem.meaning,ClassToken.meaning,dispatch,Bind.bind,Except.bind,Pure.pure,Except.pure]
              using meaningful
          subst value
          have fit := RustParserLeaves.escape_set_fits true code set dispatch
          obtain ⟨bounds, normal, _⟩ := RustCharsetAlphabet.encode_class_correct policy.alphabet set fit
          refine ⟨_,?_,⟨bounds,normal⟩⟩
          rw [escaped_lower, dispatch]
          rfl
  | range a₁ a₂ =>
    cases left : a₁.meaning policy first with
    | error why => simp [ClassItem.meaning,left,Bind.bind,Except.bind] at meaningful
    | ok l =>
      cases right : a₂.meaning policy false with
      | error why => simp [ClassItem.meaning,left,right,Bind.bind,Except.bind] at meaningful
      | ok r =>
        cases l <;> cases r <;>
          simp only [ClassItem.meaning,left,right,Bind.bind,Except.bind] at meaningful
        all_goals try contradiction
        rename_i lo hi
        split at meaningful
        · rename_i ordered
          have same : CharClass.interval ⟨lo.toNat,hi.toNat⟩ = value := Except.ok.inj meaningful
          subst value
          exact ⟨_,ClassAllocationPrefix.raw_range _ _ _ _ _ _,
            singleton_ready (Char.le_def.mp ordered) (char_fits hi)⟩
        · cases meaningful

end RegexRel.SourceMatch.Trust.ClassScannerStorage
