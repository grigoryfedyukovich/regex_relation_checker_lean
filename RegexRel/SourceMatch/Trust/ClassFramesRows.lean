module

public import RegexRel.SourceMatch.Trust.ClassFramesCore

/-! The decoded union uses the reserved capacity and the two prepared row
vectors. Successful publication clips or complements the normalized raw
accumulator using the selected alphabet. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassFramesRows

open ClassFramesCore (pending)
open ClassUnionStorage (Buffer ready)
open RegexSourceLanguage (ClassItem)

theorem merge_rows (im : CharsetMatch.Image mir) (i : Nat) (tok : ClassItem)
    (before : Buffer) (rows : List Interval) (old : ready before.rows) (incoming : ready rows) :
    ClassFramesCore.merge im (pending i tok before rows) tok =
      some (ClassUnionBudget.makeFrame tok before rows).after := by
  have fits := (ClassUnionStorage.union_width old incoming).2.1
  have owned : (ClassCompilation.frame ClassCompilation.canonical tok).1.owned
      (ClassCompilation.frame ClassCompilation.canonical tok).2 = true := by cases tok <;> rfl
  unfold ClassFramesCore.merge
  simp only [im.norm.classes.expected, owned, guard, ↓reduceIte, Bind.bind, Pure.pure, Option.bind_some]
  simp only [pending]
  rw [show ClassCompilation.canonical.union = MatchRelA3Charset.pinnedUnion by rfl,
    MatchRelA3Charset.pinned_union_exact _ _ fits]
  rfl

theorem publish_rows (im : CharsetMatch.Image mir) (alphabet : Alphabet) (inverted : Bool)
    (acc : List Interval) (shape : ready acc) :
    let rows := if inverted then RustCharsetAlphabet.complement alphabet acc
      else RustCharsetAlphabet.clipped alphabet acc
    CharsetMatch.publish im.ops.program im.norm.program im.norm.classes.program
      im.norm.classes.sh.program alphabet inverted acc = some (.ok rows) ∧ ready rows := by
  rw [CharsetMatch.publish_captured]
  cases inverted
  · have fits := (MatchRelA3Charset.normalized_interval_count _ shape.1 shape.2).trans_lt
      (by decide : 2^32 < 2^64)
    simp only [Bool.false_eq_true,ite_false,MatchRelA3Charset.captured_clip_exact _ _ fits]
    exact ⟨trivial,(RustCharsetAlphabet.clipped_contract _ _ shape.1 shape.2).1,
      (RustCharsetAlphabet.clipped_contract _ _ shape.1 shape.2).2.1⟩
  · simp only [ite_true,MatchRelA3Charset.captured_complement_exact]
    exact ⟨trivial,(RustCharsetAlphabet.complement_contract _ _ shape.1 shape.2).1,
      (RustCharsetAlphabet.complement_contract _ _ shape.1 shape.2).2.1⟩

open RustCharsetNormalize (NumericMember)
open RustIntervals (Normalized test)
open RustCharsetAlphabet (Encodable encodeClass)
open RustCharsetPrimitives (u32Max)

private theorem head_le (first : Interval) (tail : List Interval) (shape : Normalized (first :: tail))
    (x : Nat) (present : NumericMember (first :: tail) x) : first.lo ≤ x := by
  obtain ⟨row,member,lo,hi⟩ := present
  rcases List.mem_cons.mp member with rfl | later
  · exact lo
  · have gap := (List.pairwise_cons.mp shape.2).1 row later
    have ordered := shape.1 first (by simp)
    omega

private theorem after_head (first : Interval) (tail : List Interval) (shape : Normalized (first :: tail))
    (x : Nat) (present : NumericMember tail x) : first.hi + 1 < x := by
  obtain ⟨row,member,lo,hi⟩ := present
  exact ((List.pairwise_cons.mp shape.2).1 row member).trans_le lo

private theorem tail_shape (first : Interval) (tail : List Interval)
    (shape : Normalized (first :: tail)) : Normalized tail :=
  ⟨fun row member => shape.1 row (List.mem_cons_of_mem _ member),(List.pairwise_cons.mp shape.2).2⟩

private theorem head_bound (left right : Interval) (xs ys : List Interval)
    (_ : Normalized (left :: xs)) (r : Normalized (right :: ys))
    (same : ∀ x, NumericMember (left :: xs) x ↔ NumericMember (right :: ys) x)
    (starts : left.lo = right.lo) : left.hi ≤ right.hi := by
  by_contra late
  have point := (same (right.hi+1)).mp
    ⟨left,by simp,by rw [starts]; have h := r.1 right (by simp); omega,by omega⟩
  obtain ⟨row,member,lo,hi⟩ := point
  rcases List.mem_cons.mp member with rfl | tail
  · omega
  · have gap := (List.pairwise_cons.mp r.2).1 row tail
    omega

/-- A closed interval list with strict gaps between rows is uniquely
determined by its membership at all natural numbers. -/
theorem normalized_ext (xs ys : List Interval) (l : Normalized xs) (r : Normalized ys)
    (same : ∀ x, NumericMember xs x ↔ NumericMember ys x) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨_,member,_,_⟩ := (same y.lo).mpr ⟨y,by simp,Nat.le_refl _,r.1 y (by simp)⟩
      cases member
  | cons x xs ih =>
    cases ys with
    | nil =>
      obtain ⟨_,member,_,_⟩ := (same x.lo).mp ⟨x,by simp,Nat.le_refl _,l.1 x (by simp)⟩
      cases member
    | cons y ys =>
      have xlo := head_le x xs l y.lo ((same y.lo).mpr ⟨y,by simp,Nat.le_refl _,r.1 y (by simp)⟩)
      have ylo := head_le y ys r x.lo ((same x.lo).mp ⟨x,by simp,Nat.le_refl _,l.1 x (by simp)⟩)
      have starts := Nat.le_antisymm xlo ylo
      have ends := Nat.le_antisymm (head_bound x y xs ys l r same starts)
        (head_bound y x ys xs r l (fun i => (same i).symm) starts.symm)
      have eq : x = y := by cases x; cases y; cases starts; cases ends; rfl
      subst y
      apply congrArg (x :: ·)
      apply ih ys (tail_shape x xs l) (tail_shape x ys r)
      intro value
      constructor
      · intro present
        obtain ⟨row,member,lo,hi⟩ := (same value).mp (by
          obtain ⟨q,hq,a,b⟩ := present
          exact ⟨q,List.mem_cons_of_mem _ hq,a,b⟩)
        rcases List.mem_cons.mp member with rfl | later
        · have gap := after_head _ xs l value present
          omega
        · exact ⟨row,later,lo,hi⟩
      · intro present
        obtain ⟨row,member,lo,hi⟩ := (same value).mpr (by
          obtain ⟨q,hq,a,b⟩ := present
          exact ⟨q,List.mem_cons_of_mem _ hq,a,b⟩)
        rcases List.mem_cons.mp member with rfl | later
        · have gap := after_head _ ys r value present
          omega
        · exact ⟨row,later,lo,hi⟩

private theorem singleton_test (alphabet : Alphabet) (row : Interval) (ordered : row.lo ≤ row.hi)
    (letter : Scalar) (admit : alphabet.admits letter = true) :
    test [row] letter = (CharClass.interval row).test alphabet letter := by
  apply Bool.eq_iff_iff.mpr
  rw [RustIntervals.test_iff [row] letter
    (by simp [RustIntervals.WellFormed,ordered]) (by simp [RustIntervals.Separated])]
  simp only [List.mem_singleton,exists_eq_left,Interval.contains_iff,CharClass.test,admit,Bool.true_and]

theorem lower_meaning (im : CharsetMatch.Image mir) (a : MatchRelB2MirEndpoint.Address)
    (p : RegexSourceLanguage.Policy) (entry : ClassAllocationPrefix.Operand)
    (rows : List Interval) (typed : ClassScannerStorage.Typed p entry)
    (lowered : ClassAllocationPrefix.lower im a p entry = .ok (entry.1,rows)) :
    Encodable entry.2 ∧ ∀ ch, p.alphabet.admits ch = true → test rows ch = entry.2.test p.alphabet ch := by
  obtain ⟨tok,value⟩ := entry
  obtain ⟨first,meaning⟩ := typed
  change tok.meaning p first = .ok value at meaning
  cases tok with
  | unit t =>
    cases t with
    | raw c =>
      by_cases slash : c = '\\'
      · simp [RegexSourceLanguage.ClassItem.meaning,RegexSourceLanguage.ClassToken.meaning,
          slash,Bind.bind,Except.bind] at meaning
      by_cases close : c = ']' ∧ first = false
      · simp [RegexSourceLanguage.ClassItem.meaning,RegexSourceLanguage.ClassToken.meaning,
          close,Bind.bind,Except.bind] at meaning
      by_cases accepted : RegexSourceLanguage.acceptsChar p c = true
      · have same : RegexRel.literal c.toNat = value := by
          simpa [RegexSourceLanguage.ClassItem.meaning,RegexSourceLanguage.ClassToken.meaning,
            slash,close,accepted,Bind.bind,Except.bind,Pure.pure,Except.pure] using meaning
        subst value
        rw [ClassAllocationPrefix.raw_singleton] at lowered
        cases (Prod.mk.inj (Except.ok.inj lowered)).2
        exact ⟨RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar c),singleton_test _ _ (Nat.le_refl _)⟩
      · simp [RegexSourceLanguage.ClassItem.meaning,RegexSourceLanguage.ClassToken.meaning,
          slash,close,accepted,Bind.bind,Except.bind] at meaning
    | escaped c =>
      have call : CharsetMatch.runShorthand im.ops.program im.norm.program im.norm.classes.sh.program
          p.alphabet (some a.value) c =
          some (.ok ((MatchRelB2MirShorthandRefine.setOf (RegexSourceLanguage.escape true c)).map
            (encodeClass p.alphabet))) := by
        rw [CharsetMatch.shorthand_exact,im.norm.classes.sh.expected,ShorthandRoute.run_policy_exact]
      cases parsed : RegexSourceLanguage.escape true c with
      | error why =>
        simp [RegexSourceLanguage.ClassItem.meaning,RegexSourceLanguage.ClassToken.meaning,
          parsed,Bind.bind,Except.bind] at meaning
      | ok escaped =>
        cases escaped with
        | literal ch =>
          by_cases accepted : RegexSourceLanguage.acceptsChar p ch = true
          · have same : RegexRel.literal ch.toNat = value := by
              simpa [RegexSourceLanguage.ClassItem.meaning,RegexSourceLanguage.ClassToken.meaning,
                parsed,accepted,Bind.bind,Except.bind,Pure.pure,Except.pure] using meaning
            subst value
            change (match CharsetMatch.runShorthand im.ops.program im.norm.program im.norm.classes.sh.program
                p.alphabet (some a.value) c with
              | some (.ok ranges) => Except.ok (ClassItem.unit (.escaped c),ranges.getD [⟨ch.toNat,ch.toNat⟩])
              | some (.error err) => .error err
              | none => .error (.inl .allocation)) = _ at lowered
            rw [call,parsed] at lowered
            cases (Prod.mk.inj (Except.ok.inj lowered)).2
            exact ⟨RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar ch),singleton_test _ _ (Nat.le_refl _)⟩
          · simp [RegexSourceLanguage.ClassItem.meaning,RegexSourceLanguage.ClassToken.meaning,
              parsed,accepted,Bind.bind,Except.bind] at meaning
        | charSet set =>
          have same : set = value := by
            simpa [RegexSourceLanguage.ClassItem.meaning,RegexSourceLanguage.ClassToken.meaning,
              parsed,Bind.bind,Except.bind,Pure.pure,Except.pure] using meaning
          subst value
          have fit := RustParserLeaves.escape_set_fits true c set parsed
          have rowsem : (ClassAllocationPrefix.lower im a p (.unit (.escaped c),set)).map Prod.snd =
              .ok (encodeClass p.alphabet set) := by
            cases set <;> simp [ClassAllocationPrefix.lower,CharsetMatch.lower,call,parsed,
              MatchRelB2MirShorthandRefine.setOf] <;> rfl
          rw [lowered] at rowsem
          cases Except.ok.inj rowsem
          exact ⟨fit,fun ch _ => (RustCharsetAlphabet.encode_class_correct _ _ fit).2.2 ch⟩
  | range left right =>
    cases one : left.meaning p first with
    | error why => simp [RegexSourceLanguage.ClassItem.meaning,one,Bind.bind,Except.bind] at meaning
    | ok l =>
      cases two : right.meaning p false with
      | error why => simp [RegexSourceLanguage.ClassItem.meaning,one,two,Bind.bind,Except.bind] at meaning
      | ok r =>
        cases l <;> cases r <;>
          simp only [RegexSourceLanguage.ClassItem.meaning,one,two,Bind.bind,Except.bind] at meaning
        all_goals try contradiction
        rename_i lo hi
        split at meaning
        · rename_i ordered
          cases Except.ok.inj meaning
          rw [ClassAllocationPrefix.raw_range] at lowered
          cases (Prod.mk.inj (Except.ok.inj lowered)).2
          exact ⟨RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar hi),
            singleton_test _ _ (Char.le_def.mp ordered)⟩
        · cases meaning

theorem publish_congr (alphabet : Alphabet) (invert : Bool) (first second : List Interval)
    (shapeFirst : ready first) (shapeSecond : ready second)
    (meaning : ∀ ch, alphabet.admits ch = true → test first ch = test second ch) :
    (if invert then RustCharsetAlphabet.complement alphabet first else RustCharsetAlphabet.clipped alphabet first) =
    (if invert then RustCharsetAlphabet.complement alphabet second else RustCharsetAlphabet.clipped alphabet second) := by
  let domain := RustCharsetPrimitives.alphabetIntervals alphabet
  have dm := RustCharsetPrimitives.universe_exact alphabet
  have h (x : Nat) (inDomain : NumericMember domain x) : NumericMember first x ↔ NumericMember second x := by
    have scalar : IsScalar x := by
      obtain ⟨row,found,low,high⟩ := inDomain
      cases alphabet <;> simp [domain,RustCharsetPrimitives.alphabetIntervals] at found
      · subst row
        dsimp at low high
        exact ⟨by omega,Or.inl (by omega)⟩
      · rcases found with rfl | rfl <;> unfold IsScalar <;> dsimp at low high <;> omega
    let c : Scalar := ⟨x,scalar⟩
    have admitted : alphabet.admits c = true := by
      rw [← dm.2 c]
      exact (RustIntervals.containsRaw_iff domain x dm.1.1 dm.1.separated).mpr inDomain
    have one := RustIntervals.containsRaw_iff first x shapeFirst.2.1 shapeFirst.2.separated
    have two := RustIntervals.containsRaw_iff second x shapeSecond.2.1 shapeSecond.2.separated
    exact one.symm.trans ((congrArg (· = true) (meaning c admitted)).to_iff.trans two)
  cases invert
  · simp only [Bool.false_eq_true,ite_false,RustCharsetAlphabet.clipped]
    obtain ⟨_,normal1,_,_,_,mem1⟩ := RustCharsetIntersection.intersection_result u32Max first domain
      shapeFirst.1 (RustCharsetAlphabet.alphabet_bounded _) shapeFirst.2 dm.1
    obtain ⟨_,normal2,_,_,_,mem2⟩ := RustCharsetIntersection.intersection_result u32Max second domain
      shapeSecond.1 (RustCharsetAlphabet.alphabet_bounded _) shapeSecond.2 dm.1
    apply normalized_ext _ _ normal1 normal2
    intro x
    rw [mem1,mem2]
    constructor
    · rintro ⟨left,inside⟩
      exact ⟨(h x inside).mp left,inside⟩
    · rintro ⟨right,inside⟩
      exact ⟨(h x inside).mpr right,inside⟩
  · simp only [ite_true,RustCharsetAlphabet.complement]
    obtain ⟨_,normal1,_,mem1⟩ := RustCharsetSubtract.subtract_numeric u32Max domain first
      (RustCharsetAlphabet.alphabet_headroom _) shapeFirst.1 dm.1 shapeFirst.2
    obtain ⟨_,normal2,_,mem2⟩ := RustCharsetSubtract.subtract_numeric u32Max domain second
      (RustCharsetAlphabet.alphabet_headroom _) shapeSecond.1 dm.1 shapeSecond.2
    apply normalized_ext _ _ normal1 normal2
    intro x
    rw [mem1,mem2]
    constructor
    · rintro ⟨inside,left⟩
      exact ⟨inside,fun right => left ((h x inside).mpr right)⟩
    · rintro ⟨inside,right⟩
      exact ⟨inside,fun left => right ((h x inside).mp left)⟩

end RegexRel.SourceMatch.Trust.ClassFramesRows
