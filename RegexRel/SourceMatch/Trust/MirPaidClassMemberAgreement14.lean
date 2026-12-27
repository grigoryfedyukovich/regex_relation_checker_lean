module

public import RegexRel.SourceMatch.Trust.MirPaidClassUnion14
public import RegexRel.SourceMatch.Trust.ClassScannerStorage

/-! The actual typed raw operands of a reached class member coincide
with the admitted allocation-prefix reference. The normalized accumulator
invariant discharges the signed layout and word-width guards before the
union, on every budget, including refusal before the typed call. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPaidClassMemberAgreement14

open MirNormalization14 (WordInterval project)
open MirPaid14 (Exec Meter lift)
open MirPaidAgreement14 (Agrees Spec)
open MirPaidClassUnion14 (State lowerRaw step after request cut)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy ClassItem ClassToken)
open RustCharsetPrimitives (u32Max)
open ClassUnionStorage (ready)
open ClassScannerStorage (Typed)
open ParserClassTimeline (Cut unionCut)

theorem shorthand_value (a : Address) (owner : Nat) (p : Policy) (code : Char) :
    ∃ choice, MirClassLower14.shorthandWords a owner p.alphabet code = some choice ∧
      choice.map (List.map project) =
        (MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape true code)).map
          (RustCharsetAlphabet.encodeClass p.alphabet) := by
  obtain ⟨choice,ran⟩ := MirClassLower14.shorthand_total a owner p code
  have h := MirShorthandDispatch14.run_exact a owner p code
  rw [← MirClassLower14.shorthand_project,ran,ShorthandRoute.run_policy_exact p a true] at h
  simp only [Option.map_some] at h
  exact ⟨choice,ran,Except.ok.inj (Option.some.inj h)⟩

theorem shorthand_reference {mir : String} (im : CharsetMatch.Image mir) (a : Address)
    (p : Policy) (code : Char) :
    CharsetMatch.runShorthand im.ops.program im.norm.program im.norm.classes.sh.program
      p.alphabet (some a.value) code =
        some (.ok ((MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape true code)).map
          (RustCharsetAlphabet.encodeClass p.alphabet))) := by
  rw [CharsetMatch.shorthand_exact,im.norm.classes.sh.expected,ShorthandRoute.run_policy_exact]

private theorem escaped_reference {mir : String} (im : CharsetMatch.Image mir) (a : Address)
    (p : Policy) (code : Char) (value : CharClass) :
    ClassAllocationPrefix.lower im a p (.unit (.escaped code),value) =
      .ok (.unit (.escaped code),
        ((MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape true code)).map
          (RustCharsetAlphabet.encodeClass p.alphabet)).getD
          (match value with
          | .interval bounds => [bounds]
          | _ => RustCharsetAlphabet.encodeClass p.alphabet value)) := by
  cases value <;> simp only [ClassAllocationPrefix.lower,CharsetMatch.lower,shorthand_reference im a p code] <;> rfl

theorem lower_escaped_literal {mir : String} (im : CharsetMatch.Image mir) (a : Address)
    (owner : Nat) (p : Policy) (code c : Char)
    (dispatch : RegexSourceLanguage.escape true code = .ok (.literal c)) :
    ∃ xs, lowerRaw a owner p (.unit (.escaped code),RegexRel.literal c.toNat) =
        some (.unit (.escaped code),xs) ∧
      ClassAllocationPrefix.lower im a p (.unit (.escaped code),RegexRel.literal c.toNat) =
        .ok (.unit (.escaped code),xs.map project) := by
  obtain ⟨choice,ran,proj⟩ := shorthand_value a owner p code
  rw [dispatch] at proj
  cases choice with
  | some _ => cases proj
  | none =>
    have fit : c.toNat ≤ u32Max := RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar c)
    obtain ⟨xs,made,read⟩ := MirPaidClassUnion14.singleton_exact ⟨c.toNat,c.toNat⟩ (Nat.le_refl _) fit
    refine ⟨xs,?_,?_⟩
    · simp [lowerRaw,RegexRel.literal,ran,made,Bind.bind,Option.bind_some]
    · rw [read,escaped_reference,dispatch]
      rfl

theorem lower_escaped_set {mir : String} (im : CharsetMatch.Image mir) (a : Address)
    (owner : Nat) (p : Policy) (code : Char) (value : CharClass)
    (dispatch : RegexSourceLanguage.escape true code = .ok (.charSet value)) :
    ∃ xs, lowerRaw a owner p (.unit (.escaped code),value) = some (.unit (.escaped code),xs) ∧
      ClassAllocationPrefix.lower im a p (.unit (.escaped code),value) =
        .ok (.unit (.escaped code),xs.map project) := by
  obtain ⟨choice,ran,proj⟩ := shorthand_value a owner p code
  rw [dispatch] at proj
  cases choice with
  | none => cases proj
  | some xs =>
    have projected : xs.map project = RustCharsetAlphabet.encodeClass p.alphabet value :=
      Option.some.inj proj
    refine ⟨xs,?_,?_⟩
    · cases value <;> simp [lowerRaw,MirClassLower14.lower,ran,Bind.bind,Option.bind_some]
    · rw [projected,escaped_reference,dispatch]
      rfl

theorem lower_raw_reference {mir : String} (im : CharsetMatch.Image mir) (a : Address)
    (owner : Nat) (p : Policy) (entry : ClassItem × CharClass) (typed : Typed p entry) :
    ∃ xs, lowerRaw a owner p entry = some (entry.1,xs) ∧
      ClassAllocationPrefix.lower im a p entry = .ok (entry.1,xs.map project) ∧
      ready (xs.map project) := by
  obtain ⟨incoming,reference,shape⟩ := ClassScannerStorage.lower_typed im a p entry typed
  obtain ⟨tok,value⟩ := entry
  obtain ⟨first,meaningful⟩ := typed
  change tok.meaning p first = .ok value at meaningful
  have enough : ∃ xs, lowerRaw a owner p (tok,value) = some (tok,xs) ∧
      ClassAllocationPrefix.lower im a p (tok,value) = .ok (tok,xs.map project) := by
    cases tok with
    | unit atom =>
      cases atom with
      | raw c =>
        have same : value = RegexRel.literal c.toNat := by
          by_cases slash : c = '\\'
          · simp [ClassItem.meaning,ClassToken.meaning,slash,Bind.bind,Except.bind] at meaningful
          by_cases close : c = ']' ∧ first = false
          · simp [ClassItem.meaning,ClassToken.meaning,close,Bind.bind,Except.bind] at meaningful
          by_cases allowed : RegexSourceLanguage.acceptsChar p c = true
          · simpa [ClassItem.meaning,ClassToken.meaning,slash,close,allowed,Bind.bind,
              Except.bind,Pure.pure,Except.pure] using meaningful.symm
          · simp [ClassItem.meaning,ClassToken.meaning,slash,close,allowed,Bind.bind,Except.bind] at meaningful
        subst value
        have fit : c.toNat ≤ u32Max := RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar c)
        obtain ⟨xs,ran,proj⟩ := MirPaidClassUnion14.lower_raw_unit a owner p c ⟨c.toNat,c.toNat⟩ (Nat.le_refl _) fit
        exact ⟨xs,ran,by rw [proj]; exact ClassAllocationPrefix.raw_singleton im a p c⟩
      | escaped code =>
        cases dispatch : RegexSourceLanguage.escape true code with
        | error why => simp [ClassItem.meaning,ClassToken.meaning,dispatch,Bind.bind,Except.bind] at meaningful
        | ok parsed =>
          cases parsed with
          | literal c =>
            by_cases allowed : RegexSourceLanguage.acceptsChar p c = true
            · have same : RegexRel.literal c.toNat = value := by
                simpa [ClassItem.meaning,ClassToken.meaning,dispatch,allowed,Bind.bind,Except.bind,
                  Pure.pure,Except.pure] using meaningful
              subst value
              exact lower_escaped_literal im a owner p code c dispatch
            · simp [ClassItem.meaning,ClassToken.meaning,dispatch,allowed,Bind.bind,Except.bind] at meaningful
          | charSet set =>
            have same : set = value := by
              simpa [ClassItem.meaning,ClassToken.meaning,dispatch,Bind.bind,Except.bind,Pure.pure,Except.pure]
                using meaningful
            subst value
            exact lower_escaped_set im a owner p code set dispatch
    | range lo hi =>
      cases left : lo.meaning p first with
      | error why => simp [ClassItem.meaning,left,Bind.bind,Except.bind] at meaningful
      | ok l =>
        cases right : hi.meaning p false with
        | error why => simp [ClassItem.meaning,left,right,Bind.bind,Except.bind] at meaningful
        | ok r =>
          cases l <;> cases r <;> simp only [ClassItem.meaning,left,right,Bind.bind,Except.bind] at meaningful
          all_goals try contradiction
          rename_i loC hiC
          split at meaningful
          · rename_i ordered
            have same : CharClass.interval ⟨loC.toNat,hiC.toNat⟩ = value := Except.ok.inj meaningful
            subst value
            have fit : hiC.toNat ≤ u32Max := RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar hiC)
            obtain ⟨xs,ran,proj⟩ := MirPaidClassUnion14.lower_raw_range a owner p lo hi ⟨loC.toNat,hiC.toNat⟩
              (Char.le_def.mp ordered) fit
            exact ⟨xs,ran,by rw [proj]; exact ClassAllocationPrefix.raw_range im a p lo hi _⟩
          · cases meaningful
  obtain ⟨xs,ran,ref⟩ := enough
  refine ⟨xs,ran,ref,?_⟩
  rw [ref] at reference
  have rows : xs.map project = incoming := congrArg Prod.snd (Except.ok.inj reference)
  rw [rows]
  exact shape

theorem union_step_reference {mir : String} (m : Meter) (c : ClassCompilation.Image mir)
    (cursor owner : Nat) (s : State) (item : ClassItem) (incoming : List WordInterval)
    (old : ready s.view.rows) (fresh : ready (incoming.map project)) :
    let f := ClassUnionBudget.makeFrame item s.view (incoming.map project)
    ∃ out, out.view = f.after ∧ ready out.view.rows ∧
      Agrees m (step m c.program cursor owner s item incoming) ⟨[unionCut cursor f],some out⟩ := by
  have widths := ClassUnionStorage.union_width old fresh
  have width : s.words.length + incoming.length < 2^64 := by
    simpa [State.view] using widths.2.1
  have layout : 8 * (request item s incoming).slots < 2^63 := by
    cases item <;> simpa [request,ClassAllocation.Request.slots,State.view] using widths.2.2
  obtain ⟨receipt,ran,_,_,_,projected,_⟩ := MirClassFold14.step_exact c owner s.words item incoming width
  let out := after item s incoming receipt
  have transfer : out.view = (ClassUnionBudget.makeFrame item s.view (incoming.map project)).after := by
    change ClassUnionStorage.Buffer.mk (receipt.value.map project) (request item s incoming).slots =
      ⟨RustCharsetUnion.union u32Max (s.words.map project) (incoming.map project),
        (s.words.map project).length+(incoming.map project).length⟩
    rw [projected]
    simp [request,ClassAllocation.Request.slots]
  refine ⟨out,transfer,?_,?_⟩
  · rw [transfer]
    exact ClassUnionStorage.union_ready old fresh
  · have h := MirPaidClassUnion14.step_agrees m c.program cursor owner s item incoming layout
    rw [ran] at h
    exact h

end RegexRel.SourceMatch.Trust.MirPaidClassMemberAgreement14
