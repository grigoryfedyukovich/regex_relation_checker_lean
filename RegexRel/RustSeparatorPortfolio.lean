module

public import RegexRel.Separator
public import RegexRel.RustMinimumWordShortcut

@[expose] public section

namespace RegexRel.RustSeparatorPortfolio

open WordOrder MinimumWord
open RustMinimumWordShortcut (Word)
open RustAstAdapter (Expr Atom CheckedSet Span)
open PublicAst (unionLanguages concatLanguages)

def difference (left right : Language Scalar) : Language Scalar :=
  {word | word ∈ left ∧ word ∉ right}

theorem violation_cases (delimiter : Scalar) (a b c d : Language Scalar)
    (leftAbsent : Separator.Absent delimiter a) (rightAbsent : Separator.Absent delimiter c) :
    difference (Separator.language delimiter a b) (Separator.language delimiter c d) =
      Separator.language delimiter (difference a c) b +
      Separator.language delimiter a (difference b d) := by
  ext word
  constructor
  · rintro ⟨⟨left,leftIn,right,rightIn,rfl⟩,notIncluded⟩
    by_cases included : left ∈ c
    · exact Or.inr ⟨left,leftIn,right,⟨rightIn,fun found =>
        notIncluded ⟨left,included,right,found,rfl⟩⟩,rfl⟩
    · exact Or.inl ⟨left,⟨leftIn,included⟩,right,rightIn,rfl⟩
  · intro union
    rcases union with ⟨left,⟨leftIn,leftOut⟩,right,rightIn,rfl⟩ |
      ⟨left,leftIn,right,⟨rightIn,rightOut⟩,rfl⟩
    · refine ⟨⟨left,leftIn,right,rightIn,rfl⟩,?_⟩
      rintro ⟨other,otherIn,suffix,_,same⟩
      have identical := Separator.unique_split delimiter left right other suffix
        (leftAbsent left leftIn) (rightAbsent other otherIn) same
      exact leftOut (identical.1.symm ▸ otherIn)
    · refine ⟨⟨left,leftIn,right,rightIn,rfl⟩,?_⟩
      rintro ⟨other,otherIn,suffix,suffixIn,same⟩
      have identical := Separator.unique_split delimiter left right other suffix
        (leftAbsent left leftIn) (rightAbsent other otherIn) same
      exact rightOut (identical.2.symm ▸ suffixIn)

def joinMin (delimiter : Scalar) (left right : Option Word) : Option Word := do
  let prefixWord ← left
  let suffixWord ← right
  some (Separator.join delimiter prefixWord suffixWord)

theorem join_min_spec (delimiter : Scalar) {left right : Language Scalar} {a b : Option Word}
    (leftMin : ResultSpec left a) (rightMin : ResultSpec right b) :
    ResultSpec (Separator.language delimiter left right) (joinMin delimiter a b) := by
  cases a with
  | none =>
    have empty : left = 0 := leftMin
    change Separator.language delimiter left right = 0
    ext word
    simp [Separator.language,empty]
    exact fun absent => absent
  | some u =>
    cases b with
    | none =>
      have empty : right = 0 := rightMin
      change Separator.language delimiter left right = 0
      ext word
      simp [Separator.language,empty]
      exact fun absent => absent
    | some v =>
      change IsMinimum left u at leftMin
      change IsMinimum right v at rightMin
      refine ⟨⟨u,leftMin.1,v,rightMin.1,rfl⟩,?_⟩
      rintro word ⟨x,hx,y,hy,rfl⟩
      exact WordOrder.append (leftMin.2 x hx)
        (WordOrder.append (WordOrder.refl [delimiter]) (rightMin.2 y hy))

def assembledInclusion (delimiter : Scalar) (minA minB badA badB : Option Word) : Option Word :=
  unionMin (joinMin delimiter badA minB) (joinMin delimiter minA badB)

theorem inclusion_minimum (delimiter : Scalar) {a b c d : Language Scalar}
    (leftAbsent : Separator.Absent delimiter a) (rightAbsent : Separator.Absent delimiter c)
    {minA minB badA badB : Option Word}
    (memberA : ResultSpec a minA) (memberB : ResultSpec b minB)
    (prefixViolates : ResultSpec (difference a c) badA)
    (suffixViolates : ResultSpec (difference b d) badB) :
    ResultSpec (difference (Separator.language delimiter a b) (Separator.language delimiter c d))
      (assembledInclusion delimiter minA minB badA badB) := by
  rw [violation_cases delimiter a b c d leftAbsent rightAbsent]
  exact unionMin_spec (join_min_spec delimiter prefixViolates memberB)
    (join_min_spec delimiter memberA suffixViolates)

inductive Side where
  | leftOnly
  | rightOnly
  deriving DecidableEq

def chooseDirection (left right : Option Word) : Option (Word × Side) :=
  match left,right with
  | none,none => none
  | some word,none => some (word,.leftOnly)
  | none,some word => some (word,.rightOnly)
  | some u,some v => if ShortlexLE u v then some (u,.leftOnly) else some (v,.rightOnly)

def TaggedSpec (left right : Language Scalar) (result : Option (Word × Side)) : Prop :=
  ResultSpec (left + right) (result.map Prod.fst) ∧
    ∀ word side, result = some (word,side) →
      match side with
      | .leftOnly => word ∈ left
      | .rightOnly => word ∈ right

theorem tagged_minimum {left right : Language Scalar} {a b : Option Word}
    (leftMin : ResultSpec left a) (rightMin : ResultSpec right b) :
    TaggedSpec left right (chooseDirection a b) := by
  have same : (chooseDirection a b).map Prod.fst = unionMin a b := by
    cases a with
    | none => cases b <;> rfl
    | some u =>
      cases b with
      | none => rfl
      | some v => by_cases order : ShortlexLE u v <;> simp [chooseDirection,unionMin,choose,order]
  refine ⟨same.symm ▸ unionMin_spec leftMin rightMin,?_⟩
  intro word side selected
  cases a <;> cases b <;> simp [chooseDirection] at selected
  · obtain ⟨rfl,rfl⟩ := selected
    exact rightMin.1
  · obtain ⟨rfl,rfl⟩ := selected
    exact leftMin.1
  · split at selected
    · obtain ⟨rfl,rfl⟩ := selected
      exact leftMin.1
    · obtain ⟨rfl,rfl⟩ := selected
      exact rightMin.1

theorem equivalence_minimum (delimiter : Scalar) {a b c d : Language Scalar}
    (leftAbsent : Separator.Absent delimiter a) (rightAbsent : Separator.Absent delimiter c)
    {minA minB minC minD ab cd ba dc : Option Word}
    (memberA : ResultSpec a minA) (memberB : ResultSpec b minB)
    (memberC : ResultSpec c minC) (memberD : ResultSpec d minD)
    (aNotC : ResultSpec (difference a c) ab) (bNotD : ResultSpec (difference b d) cd)
    (cNotA : ResultSpec (difference c a) ba) (dNotB : ResultSpec (difference d b) dc) :
    TaggedSpec
      (difference (Separator.language delimiter a b) (Separator.language delimiter c d))
      (difference (Separator.language delimiter c d) (Separator.language delimiter a b))
      (chooseDirection (assembledInclusion delimiter minA minB ab cd)
        (assembledInclusion delimiter minC minD ba dc)) :=
  tagged_minimum (inclusion_minimum delimiter leftAbsent rightAbsent memberA memberB aNotC bNotD)
    (inclusion_minimum delimiter rightAbsent leftAbsent memberC memberD cNotA dNotB)


theorem absent_epsilon (delimiter : Scalar) : Separator.Absent delimiter (1 : Language Scalar) := by
  intro word member
  rw [(Language.mem_one word).mp member]
  simp

theorem absent_mul {delimiter : Scalar} {a b : Language Scalar}
    (left : Separator.Absent delimiter a) (right : Separator.Absent delimiter b) :
    Separator.Absent delimiter (a*b) := by
  intro word membership occurs
  obtain ⟨x,hx,y,hy,rfl⟩ := Language.mem_mul.mp membership
  exact (List.mem_append.mp occurs).elim (left x hx) (right y hy)

theorem absent_add {delimiter : Scalar} {a b : Language Scalar}
    (left : Separator.Absent delimiter a) (right : Separator.Absent delimiter b) :
    Separator.Absent delimiter (a+b) :=
  fun word member => member.elim (left word) (right word)

theorem absent_pow {delimiter : Scalar} {a : Language Scalar}
    (arg : Separator.Absent delimiter a) (count : Nat) :
    Separator.Absent delimiter (a^count) := by
  induction count with
  | zero => simpa using absent_epsilon delimiter
  | succ count ih => simpa only [pow_succ] using absent_mul ih arg

theorem absent_star {delimiter : Scalar} {a : Language Scalar} (arg : Separator.Absent delimiter a) :
    Separator.Absent delimiter (KStar.kstar a) := by
  intro word member occurs
  obtain ⟨pieces,rfl,all⟩ := Language.mem_kstar.mp member
  obtain ⟨piece,selected,found⟩ := List.mem_flatten.mp occurs
  exact arg piece (all piece selected) found

mutual
  def canConsume (delimiter : Scalar) (source : Expr) : Bool :=
    match source with
    | .empty _ | .anchorStart _ | .anchorEnd _ => false
    | .literal letter _ => decide (letter = delimiter)
    | .charSet set _ => RustIntervals.test set.val delimiter
    | .concat parts _ | .alt parts _ => canConsumeList delimiter parts
    | .repeat body lo hi _ => if lo = 0 ∧ hi = some 0 then false else canConsume delimiter body
  termination_by sizeOf source
  decreasing_by all_goals simp_wf; all_goals omega

  def canConsumeList (delimiter : Scalar) (parts : List Expr) : Bool :=
    match parts with
    | [] => false
    | part :: rest => canConsume delimiter part || canConsumeList delimiter rest
  termination_by sizeOf parts
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem nonconsuming_absent (delimiter : Scalar) (source : Expr) :
    canConsume delimiter source = false → Separator.Absent delimiter source.denote := by
  induction source using Expr.rec (motive_2 := fun parts =>
      canConsumeList delimiter parts = false →
        Separator.Absent delimiter (concatLanguages (parts.map Expr.denote)) ∧
        Separator.Absent delimiter (unionLanguages (parts.map Expr.denote))) with
  | empty span | anchorStart span | anchorEnd span =>
    intro _
    simpa only [Expr.denote] using absent_epsilon delimiter
  | literal value span =>
    simp only [canConsume,decide_eq_false_iff_not,Expr.denote]
    intro different word member
    change word = [value] at member
    subst word
    simpa [eq_comm] using different
  | charSet set span =>
    simp only [canConsume,Expr.denote]
    intro absent word member occurs
    obtain ⟨letter,accepted,rfl⟩ := member
    have same := List.mem_singleton.mp occurs
    subst delimiter
    have yes : RustIntervals.test set.val letter = true :=
      (Atom.test_eq_spec (.charSet set) letter).trans accepted
    rw [absent] at yes
    cases yes
  | concat parts span ih =>
    intro fact
    rw [Expr.denote]
    exact (ih (by simpa [canConsume] using fact)).1
  | alt parts span ih =>
    intro fact
    rw [Expr.denote]
    exact (ih (by simpa [canConsume] using fact)).2
  | «repeat» body lo hi span ih =>
    rw [canConsume]
    split
    · rename_i zero
      obtain ⟨rfl,rfl⟩ := zero
      intro _
      simpa [Expr.denote] using absent_epsilon delimiter
    · intro tested
      have bodyAbsent := ih tested
      cases hi with
      | none => simpa only [Expr.denote] using absent_mul (absent_pow bodyAbsent lo) (absent_star bodyAbsent)
      | some hi =>
        simpa only [Expr.denote] using absent_mul (absent_pow bodyAbsent lo)
          (absent_pow (absent_add (absent_epsilon delimiter) bodyAbsent) (hi-lo))
  | nil certified =>
    exact ⟨absent_epsilon delimiter,by intro word impossible; exact False.elim impossible⟩
  | cons head rest h t certified =>
    have both : canConsume delimiter head = false ∧ canConsumeList delimiter rest = false := by
      simpa only [canConsumeList,Bool.or_eq_false_iff] using certified
    refine ⟨?_,?_⟩
    · simpa only [List.map_cons,concatLanguages] using absent_mul (h both.1) (t both.2).1
    · simpa only [List.map_cons,unionLanguages] using absent_add (h both.1) (t both.2).2

def singletonAtom : Expr → Option Scalar
  | .literal value _ => some value
  | .charSet set _ =>
    match set.val with
    | [interval] =>
      if interval.lo = interval.hi then
        if scalar : IsScalar interval.lo then some ⟨interval.lo,scalar⟩ else none
      else none
    | _ => none
  | _ => none

theorem singleton_atom_exact {source : Expr} {value : Scalar}
    (returned : singletonAtom source = some value) :
    source.denote = ({[value]} : Language Scalar) := by
  cases source with
  | literal letter span =>
    have same : letter = value := Option.some.inj returned
    rw [Expr.denote,same]
    rfl
  | charSet set span =>
    match raw : set.val with
    | [] => simp [singletonAtom,raw] at returned
    | first :: rest =>
      cases rest with
      | cons second rest => simp [singletonAtom,raw] at returned
      | nil =>
        simp only [singletonAtom,raw] at returned
        split at returned
        · rename_i endpoints
          split at returned
          · rename_i valid
            have scalar := Option.some.inj returned
            have lower : first.lo = value.val := congrArg Subtype.val scalar
            ext word
            rw [Expr.denote]
            change (∃ letter, (set.val.any fun interval => interval.contains letter) = true ∧
                word = [letter]) ↔ word = [value]
            simp only [raw,List.any_cons,List.any_nil,Bool.or_false,Interval.contains_iff]
            constructor
            · rintro ⟨letter,range,rfl⟩
              have eq : letter = value := Subtype.ext (by omega)
              rw [eq]
            · intro same
              exact ⟨value,by omega,same⟩
          · simp at returned
        · simp at returned
  | empty | anchorStart | anchorEnd | alt | concat | «repeat» =>
    simp [singletonAtom] at returned

def safeFactor (delimiter : Scalar) (part : Expr) : Bool :=
  decide (singletonAtom part ≠ some delimiter) && !canConsume delimiter part

structure Split where
  before : List Expr
  atom : Expr
  after : List Expr

def splitParts (delimiter : Scalar) : List Expr → Option Split
  | [] => none
  | part :: rest =>
    if singletonAtom part = some delimiter then
      if rest.all (safeFactor delimiter) then some ⟨[],part,rest⟩ else none
    else if canConsume delimiter part then none
    else do
      let tail ← splitParts delimiter rest
      some {tail with before := part :: tail.before}

theorem split_parts_exact (delimiter : Scalar) {parts : List Expr} {split : Split}
    (accepted : splitParts delimiter parts = some split) :
    parts = split.before ++ split.atom :: split.after ∧
      singletonAtom split.atom = some delimiter ∧
      split.before.all (safeFactor delimiter) = true ∧ split.after.all (safeFactor delimiter) = true := by
  induction parts generalizing split with
  | nil => simp [splitParts] at accepted
  | cons part rest ih =>
    rw [splitParts] at accepted
    split at accepted
    next marker =>
      split at accepted
      next safe =>
        have same := Option.some.inj accepted
        subst split
        exact ⟨rfl,marker,rfl,safe⟩
      next _ => simp at accepted
    next notMarker =>
      split at accepted
      · simp at accepted
      next absent =>
        cases read : splitParts delimiter rest with
        | none => simp [read] at accepted
        | some tail =>
          have same : {tail with before := part :: tail.before} = split := by simpa [read] using accepted
          subst split
          obtain ⟨exactTail,marker,headSafe,tailSafe⟩ := ih read
          refine ⟨congrArg (List.cons part) exactTail,marker,?_,tailSafe⟩
          simp [safeFactor,notMarker,absent,headSafe]

theorem guarded_parts_absent (delimiter : Scalar) (parts : List Expr)
    (checked : parts.all (safeFactor delimiter) = true) :
    Separator.Absent delimiter (concatLanguages (parts.map Expr.denote)) := by
  induction parts with
  | nil => exact absent_epsilon delimiter
  | cons first rest ih =>
    have firstSafe := List.all_eq_true.mp checked first List.mem_cons_self
    have absent : canConsume delimiter first = false := by
      cases found : canConsume delimiter first with
      | false => rfl
      | true => simp [safeFactor,found] at firstSafe
    have tailSafe : rest.all (safeFactor delimiter) = true :=
      List.all_eq_true.mpr fun part member =>
        List.all_eq_true.mp checked part (List.mem_cons_of_mem _ member)
    exact absent_mul (nonconsuming_absent delimiter first absent) (ih tailSafe)

def topLevel : Expr → List Expr
  | .concat parts _ => parts
  | expr => [expr]

theorem top_level_meaning (expr : Expr) :
    concatLanguages ((topLevel expr).map Expr.denote) = expr.denote := by
  cases expr with
  | concat => simp only [topLevel,Expr.denote]
  | _ => simp only [topLevel,List.map_cons,List.map_nil,concatLanguages,mul_one]

theorem concat_languages_append (a b : List (Language Scalar)) :
    concatLanguages (a ++ b) = concatLanguages a * concatLanguages b := by
  induction a with
  | nil => simp [concatLanguages]
  | cons first rest ih => simp [concatLanguages,ih,mul_assoc]

def beforeLanguage (split : Split) : Language Scalar :=
  concatLanguages (split.before.map Expr.denote)

def afterLanguage (split : Split) : Language Scalar :=
  concatLanguages (split.after.map Expr.denote)

theorem split_language (delimiter : Scalar) (source : Expr) {split : Split}
    (recognized : splitParts delimiter (topLevel source) = some split) :
    source.denote = Separator.language delimiter (beforeLanguage split) (afterLanguage split) ∧
      Separator.Absent delimiter (beforeLanguage split) ∧ Separator.Absent delimiter (afterLanguage split) := by
  obtain ⟨exactParts,atom,headSafe,tailSafe⟩ := split_parts_exact delimiter recognized
  refine ⟨?_,guarded_parts_absent delimiter _ headSafe,guarded_parts_absent delimiter _ tailSafe⟩
  rw [← top_level_meaning source,exactParts,List.map_append,concat_languages_append]
  simp only [List.map_cons,concatLanguages,singleton_atom_exact atom]
  ext word
  constructor
  · intro member
    obtain ⟨a,ha,suffix,hs,rfl⟩ := Language.mem_mul.mp member
    obtain ⟨mark,hm,b,hb,rfl⟩ := Language.mem_mul.mp hs
    have equals : mark = [delimiter] := Set.mem_singleton_iff.mp hm
    subst mark
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact Language.mem_mul.mpr ⟨a,ha,delimiter :: b,
      Language.mem_mul.mpr ⟨[delimiter],Set.mem_singleton _,b,hb,rfl⟩,rfl⟩


mutual
  def containsAnchor (source : Expr) : Bool :=
    match source with
    | .anchorStart _ | .anchorEnd _ => true
    | .empty _ | .literal _ _ | .charSet _ _ => false
    | .concat parts _ | .alt parts _ => anchorsIn parts
    | .repeat body _ _ _ => containsAnchor body
  termination_by sizeOf source
  decreasing_by all_goals simp_wf; all_goals omega

  def anchorsIn (parts : List Expr) : Bool :=
    match parts with
    | [] => false
    | part :: rest => containsAnchor part || anchorsIn rest
  termination_by sizeOf parts
  decreasing_by all_goals simp_wf; all_goals omega
end

structure CommonSplit where
  delimiter : Scalar
  left : Split
  right : Split

def chooseSplit (left right : Expr) (delimiter : Scalar) : Option CommonSplit := do
  let a ← splitParts delimiter (topLevel left)
  let b ← splitParts delimiter (topLevel right)
  some ⟨delimiter,a,b⟩

def commonUniqueSeparator (left right : Expr) : Option CommonSplit :=
  if containsAnchor left || containsAnchor right then none
  else
    let candidates := ((topLevel left).filterMap singletonAtom).mergeSort (fun a b => decide (a ≤ b))
    candidates.eraseDups.findSome? (chooseSplit left right)

theorem chosen_split_returned (left right : Expr) (delimiter : Scalar) (found : CommonSplit)
    (accepted : chooseSplit left right delimiter = some found) :
    found.delimiter = delimiter ∧
      splitParts delimiter (topLevel left) = some found.left ∧
      splitParts delimiter (topLevel right) = some found.right := by
  unfold chooseSplit at accepted
  cases a : splitParts delimiter (topLevel left) with
  | none => simp [a] at accepted
  | some first =>
    cases b : splitParts delimiter (topLevel right) with
    | none => simp [a,b] at accepted
    | some second =>
      have equality : (⟨delimiter,first,second⟩ : CommonSplit) = found := by simpa [a,b] using accepted
      subst found
      exact ⟨rfl,rfl,rfl⟩

theorem split_and_witness_contract (left right : Expr) (found : CommonSplit)
    (selected : commonUniqueSeparator left right = some found) :
    containsAnchor left = false ∧ containsAnchor right = false ∧
    left.denote = Separator.language found.delimiter (beforeLanguage found.left) (afterLanguage found.left) ∧
    right.denote = Separator.language found.delimiter (beforeLanguage found.right) (afterLanguage found.right) ∧
    Separator.Absent found.delimiter (beforeLanguage found.left) ∧
    Separator.Absent found.delimiter (afterLanguage found.left) ∧
    Separator.Absent found.delimiter (beforeLanguage found.right) ∧
    Separator.Absent found.delimiter (afterLanguage found.right) := by
  unfold commonUniqueSeparator at selected
  split at selected
  · simp at selected
  next anchorFree =>
    have neither : containsAnchor left = false ∧ containsAnchor right = false := by
      cases a : containsAnchor left <;> cases b : containsAnchor right <;> simp_all
    obtain ⟨_,delimiter,_,_,result,_⟩ := List.findSome?_eq_some_iff.mp selected
    obtain ⟨same,a,b⟩ := chosen_split_returned left right delimiter found result
    have first := split_language delimiter left a
    have second := split_language delimiter right b
    rw [← same] at first second
    exact ⟨neither.1,neither.2,first.1,second.1,first.2.1,first.2.2,second.2.1,second.2.2⟩

def QueryMember := List Expr → Option (Option Word)
def QueryInclusion := List Expr → List Expr → Option (Option Word)

def MemberContract (query : QueryMember) : Prop :=
  ∀ parts result, query parts = some result →
    ResultSpec (concatLanguages (parts.map Expr.denote)) result

def InclusionContract (query : QueryInclusion) : Prop :=
  ∀ left right result, query left right = some result →
    ResultSpec (difference (concatLanguages (left.map Expr.denote))
      (concatLanguages (right.map Expr.denote))) result

def tryInclusion (member : QueryMember) (query : QueryInclusion) (left right : Expr) :
    Option (Option Word) := do
  let split ← commonUniqueSeparator left right
  let shortestBefore ← member split.left.before
  let shortestAfter ← member split.left.after
  match shortestBefore,shortestAfter with
  | some a,some b =>
    let prefixBad ← query split.left.before split.right.before
    let suffixBad ← query split.left.after split.right.after
    some (assembledInclusion split.delimiter (some a) (some b) prefixBad suffixBad)
  | _,_ => some none

theorem no_decomposition_is_neutral (member : QueryMember) (query : QueryInclusion)
    (left right : Expr) (refused : commonUniqueSeparator left right = none) :
    tryInclusion member query left right = none := by
  simp [tryInclusion,refused]

theorem try_inclusion_minimum (member : QueryMember) (query : QueryInclusion)
    (memberSound : MemberContract member) (includeSound : InclusionContract query)
    (left right : Expr) (result : Option Word)
    (ran : tryInclusion member query left right = some result) :
    ResultSpec (difference left.denote right.denote) result := by
  unfold tryInclusion at ran
  cases picked : commonUniqueSeparator left right with
  | none => simp [picked] at ran
  | some split =>
    obtain ⟨_,_,l,r,p,_,q,_⟩ := split_and_witness_contract left right split picked
    cases first : member split.left.before with
    | none => simp [picked,first] at ran
    | some shortestBefore =>
      cases second : member split.left.after with
      | none => simp [picked,first,second] at ran
      | some shortestAfter =>
        have beforeMin := memberSound _ _ first
        have afterMin := memberSound _ _ second
        rw [l,r]
        cases shortestBefore with
        | none =>
          have same : none = result := by simpa [picked,first,second] using ran
          subst result
          have empty : beforeLanguage split.left = 0 := beforeMin
          change difference _ _ = 0
          ext word
          simp [difference,Separator.language,empty]
          exact fun impossible => impossible.1
        | some a =>
          cases shortestAfter with
          | none =>
            have same : none = result := by simpa [picked,first,second] using ran
            subst result
            have empty : afterLanguage split.left = 0 := afterMin
            change difference _ _ = 0
            ext word
            simp [difference,Separator.language,empty]
            exact fun impossible => impossible.1
          | some b =>
            cases earlier : query split.left.before split.right.before with
            | none => simp [picked,first,second,earlier] at ran
            | some prefixBad =>
              cases later : query split.left.after split.right.after with
              | none => simp [picked,first,second,earlier,later] at ran
              | some suffixBad =>
                have same : assembledInclusion split.delimiter (some a) (some b) prefixBad suffixBad = result := by
                  simpa [picked,first,second,earlier,later] using ran
                subst result
                exact inclusion_minimum split.delimiter p q beforeMin afterMin
                  (includeSound _ _ _ earlier) (includeSound _ _ _ later)


def tryEquivalence (member : QueryMember) (query : QueryInclusion) (left right : Expr) :
    Option (Option (Word × Side)) := do
  let split ← commonUniqueSeparator left right
  let minA ← member split.left.before
  let minB ← member split.left.after
  let minC ← member split.right.before
  let minD ← member split.right.after
  let leftFull := joinMin split.delimiter minA minB
  let rightFull := joinMin split.delimiter minC minD
  match leftFull,rightFull with
  | some _,some _ =>
    let aNotC ← query split.left.before split.right.before
    let bNotD ← query split.left.after split.right.after
    let cNotA ← query split.right.before split.left.before
    let dNotB ← query split.right.after split.left.after
    some (chooseDirection
      (assembledInclusion split.delimiter minA minB aNotC bNotD)
      (assembledInclusion split.delimiter minC minD cNotA dNotB))
  | _,_ => some (chooseDirection leftFull rightFull)

theorem diff_empty_right (language : Language Scalar) : difference language 0 = language := by
  ext word
  constructor
  · intro found
    exact found.1
  · intro known
    exact ⟨known,fun impossible => impossible⟩

theorem diff_empty_left (language : Language Scalar) : difference 0 language = 0 := by
  ext word
  constructor
  · intro impossible
    exact impossible.1
  · intro impossible
    exact False.elim impossible

theorem try_equivalence_minimum (member : QueryMember) (query : QueryInclusion)
    (memberSound : MemberContract member) (includeSound : InclusionContract query)
    (left right : Expr) (result : Option (Word × Side))
    (ran : tryEquivalence member query left right = some result) :
    TaggedSpec (difference left.denote right.denote) (difference right.denote left.denote) result := by
  unfold tryEquivalence at ran
  cases chosen : commonUniqueSeparator left right with
  | none => simp [chosen] at ran
  | some split =>
    obtain ⟨_,_,leftIdentity,rightIdentity,leftAbsent,_,rightAbsent,_⟩ :=
      split_and_witness_contract left right split chosen
    simp [chosen] at ran
    cases a : member split.left.before with
    | none => simp [a] at ran
    | some minA =>
      simp [a] at ran
      cases b : member split.left.after with
      | none => simp [b] at ran
      | some minB =>
        simp [b] at ran
        cases c : member split.right.before with
        | none => simp [c] at ran
        | some minC =>
          simp [c] at ran
          cases d : member split.right.after with
          | none => simp [d] at ran
          | some minD =>
            simp [d] at ran
            have leftMin : ResultSpec left.denote (joinMin split.delimiter minA minB) := by
              rw [leftIdentity]
              exact join_min_spec split.delimiter (memberSound _ _ a) (memberSound _ _ b)
            have rightMin : ResultSpec right.denote (joinMin split.delimiter minC minD) := by
              rw [rightIdentity]
              exact join_min_spec split.delimiter (memberSound _ _ c) (memberSound _ _ d)
            cases first : joinMin split.delimiter minA minB with
            | none =>
              have empty : left.denote = 0 := by simpa only [first,ResultSpec] using leftMin
              have selected : chooseDirection none (joinMin split.delimiter minC minD) = result := by
                simpa only [first,Option.some.injEq] using ran
              subst result
              rw [empty,diff_empty_right,diff_empty_left]
              exact tagged_minimum rfl rightMin
            | some shortestLeft =>
              cases second : joinMin split.delimiter minC minD with
              | none =>
                have empty : right.denote = 0 := by simpa only [second,ResultSpec] using rightMin
                have selected : chooseDirection (some shortestLeft) none = result := by
                  simpa only [first,second,Option.some.injEq] using ran
                subst result
                rw [empty,diff_empty_right,diff_empty_left]
                exact tagged_minimum (by simpa only [first] using leftMin) rfl
              | some shortestRight =>
                simp only [first,second] at ran
                cases ab : query split.left.before split.right.before with
                | none => simp [ab] at ran
                | some aNotC =>
                  simp [ab] at ran
                  cases cd : query split.left.after split.right.after with
                  | none => simp [cd] at ran
                  | some bNotD =>
                    simp [cd] at ran
                    cases ba : query split.right.before split.left.before with
                    | none => simp [ba] at ran
                    | some cNotA =>
                      simp [ba] at ran
                      cases dc : query split.right.after split.left.after with
                      | none => simp [dc] at ran
                      | some dNotB =>
                        simp [dc] at ran
                        subst result
                        rw [leftIdentity,rightIdentity]
                        exact equivalence_minimum split.delimiter leftAbsent rightAbsent
                          (memberSound _ _ a) (memberSound _ _ b) (memberSound _ _ c) (memberSound _ _ d)
                          (includeSound _ _ _ ab) (includeSound _ _ _ cd)
                          (includeSound _ _ _ ba) (includeSound _ _ _ dc)

end RegexRel.RustSeparatorPortfolio
