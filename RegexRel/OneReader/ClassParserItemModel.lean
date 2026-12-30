import RegexRel.OneReader.ClassParserSetModel

namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustParserClass (token readItem canExtendRange)
open RegexSourceLanguage (Policy ClassToken ClassItem Escape acceptsChar)
open RustCharsetNormalize (Bounded)
open RustCharsetPrimitives (u32Max)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

inductive ItemPlan (p : Policy) (input : String) (seen : Bool) (pos : Nat) :
    ClassItem → CharClass → Nat → Prop where
  | unit {part shape after} (first : token input pos = some (part,after))
      (meaning : part.meaning p (!seen) = .ok shape)
      (select : canExtendRange input after = false) :
    ItemPlan p input seen pos (.unit part)
      (match shape with | .literal c => literal c.toNat | .charSet set => set) after
  | range {first last after next off l r} (readFirst : token input pos = some (first,after))
      (readLast : token input (after+1) = some (last,next))
      (meaningFirst : first.meaning p (!seen) = .ok (.literal l))
      (meaningLast : last.meaning p false = .ok (.literal r))
      (select : canExtendRange input after = true)
      (dash : peek input after = some ⟨off,'-'⟩) (order : l.toNat ≤ r.toNat) :
    ItemPlan p input seen pos (.range first last) (.interval ⟨l.toNat,r.toNat⟩) next

theorem range_has_hyphen (input : String) (pos : Nat) (yes : canExtendRange input pos = true) :
    ∃ off, peek input pos = some ⟨off,'-'⟩ := by
  unfold canExtendRange at yes
  cases read : peek input pos with
  | none => simp [read] at yes
  | some entry =>
    cases next : peekN input pos 1 with
    | none => simp [read,next] at yes
    | some e =>
      have ch : entry.character = '-' := by simp [read,next] at yes; exact yes.1
      exact ⟨entry.offset,by cases entry; simp_all⟩

theorem itemPlan {p input seen pos item value next}
    (read : readItem input pos = some (item,next)) (denoted : item.meaning p (!seen) = .ok value) :
    ItemPlan p input seen pos item value next := by
  unfold readItem at read
  cases picked : token input pos with
  | none => simp [picked,bind,Option.bind] at read
  | some packet =>
    obtain ⟨first,after⟩ := packet
    by_cases choose : canExtendRange input after = true
    · cases lastRead : token input (after+1) with
      | none => simp [picked,choose,lastRead,bind,Option.bind] at read
      | some packet =>
        obtain ⟨last,finish⟩ := packet
        simp [picked,choose,lastRead,bind,Option.bind,pure] at read
        obtain ⟨rfl,rfl⟩ := read
        unfold ClassItem.meaning at denoted
        cases a : first.meaning p (!seen) with
        | error reason => simp [a,bind,Except.bind] at denoted
        | ok left =>
          cases b : last.meaning p false with
          | error reason => simp [a,b,bind,Except.bind] at denoted
          | ok right =>
            cases left <;> cases right <;> simp [a,b,bind,Except.bind,pure,Except.pure] at denoted
            rename_i l r
            split at denoted
            next order =>
              have val := Except.ok.inj denoted
              subst value
              obtain ⟨off,dash⟩ := range_has_hyphen input after choose
              exact .range picked lastRead a b choose dash order
            next => contradiction
    · have no : canExtendRange input after = false := Bool.eq_false_iff.mpr choose
      simp [picked,no,bind,Option.bind,pure] at read
      obtain ⟨rfl,rfl⟩ := read
      unfold ClassItem.meaning at denoted
      cases classified : first.meaning p (!seen) with
      | error reason => simp [classified,bind,Except.bind] at denoted
      | ok shape =>
        cases shape <;> simp [classified,bind,Except.bind,pure,Except.pure] at denoted
        · subst value; exact .unit picked classified no
        · subst value; exact .unit picked classified no

theorem tokenLiteralAdmitted {p : Policy} {first : Bool} {token : ClassToken} {c : Char}
    (ran : token.meaning p first = .ok (.literal c)) : acceptsChar p c = true := by
  cases token with
  | raw ch =>
    simp only [ClassToken.meaning] at ran
    split at ran
    · contradiction
    split at ran
    · contradiction
    split at ran
    next ok =>
      have eq := Escape.literal.inj (Except.ok.inj ran)
      subst c; exact ok
    next => contradiction
  | escaped code =>
    unfold ClassToken.meaning at ran
    cases h : RegexSourceLanguage.escape true code with
    | error reason => simp [h,bind,Except.bind] at ran
    | ok result =>
      cases result with
      | charSet set => simp [h,bind,pure,Except.bind,Except.pure] at ran
      | literal value =>
        simp only [h,bind,Except.bind] at ran
        split at ran
        next admits =>
          simp [pure,Except.pure] at ran
          exact ran ▸ admits
        next => contradiction

theorem tokenSetEncodable {p : Policy} {first : Bool} {part : ClassToken} {set : CharClass}
    (ran : part.meaning p first = .ok (.charSet set)) : RustCharsetAlphabet.Encodable set := by
  cases part with
  | raw c =>
    simp only [ClassToken.meaning] at ran
    repeat' split at ran
    all_goals simp at ran
  | escaped c =>
    unfold ClassToken.meaning at ran
    cases h : RegexSourceLanguage.escape true c with
    | error reason => simp [h,bind,Except.bind] at ran
    | ok result =>
      cases result with
      | literal v =>
        simp only [h,bind,Except.bind] at ran
        split at ran <;> simp [pure,Except.pure] at ran
      | charSet s =>
        simp [h,bind,pure,Except.bind,Except.pure] at ran
        subst set
        exact RustParserLeaves.escape_set_fits true c s h

theorem admittedRangeScalar (p : Policy) (a b : Char) (c : Scalar)
    (left : acceptsChar p a = true) (right : acceptsChar p b = true)
    (hit : a.toNat ≤ c.val ∧ c.val ≤ b.toNat) : p.alphabet.admits c = true := by
  cases mode : p.alphabet <;> simp [acceptsChar,mode,Alphabet.admits,RustDebugChar.ofChar] at left right ⊢
  omega

theorem rawRangeMeaning (p : Policy) (a b : Char) (l : acceptsChar p a = true)
    (r : acceptsChar p b = true) (order : a.toNat ≤ b.toNat) :
    ∀ c : Scalar, RustIntervals.test [⟨a.toNat,b.toNat⟩] c =
      RustIntervals.test (RustCharsetAlphabet.encodeClass p.alphabet (.interval ⟨a.toNat,b.toNat⟩)) c := by
  intro c
  rw [(RustCharsetAlphabet.encode_class_correct p.alphabet (.interval ⟨a.toNat,b.toNat⟩) (RustCharsetPrimitives.u32_fits (RustDebugChar.ofChar b))).2.2]
  rw [RustIntervals.test_singleton,CharClass.test]
  by_cases hit : (Interval.contains ⟨a.toNat,b.toNat⟩ c) = true
  · have bounds := (Interval.contains_iff _ _).mp hit
    simp [hit,admittedRangeScalar p a b c l r bounds]
  · have no := Bool.eq_false_iff.mpr hit
    simp [no]

theorem unionMatching (left right l r : List Interval)
    (a : AccOK left) (b : AccOK right) (c : AccOK l) (d : AccOK r)
    (one : ∀ s, RustIntervals.test left s = RustIntervals.test l s)
    (two : ∀ s, RustIntervals.test right s = RustIntervals.test r s) :
    ∀ s, RustIntervals.test (RustCharsetUnion.union u32Max left right) s =
      RustIntervals.test (RustCharsetUnion.union u32Max l r) s := by
  intro s
  apply Bool.eq_iff_iff.mpr
  rw [(RustCharsetUnion.union_contract u32Max left right a.1 b.1 a.2 b.2).2.2.1,
    (RustCharsetUnion.union_contract u32Max l r c.1 d.1 c.2 d.2).2.2.1,one s,two s]

end RegexRel.OneReader.ClassParser
