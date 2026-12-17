module

public import RegexRel.CanonicalOverlap
public import RegexRel.RustAstAdapter
public import RegexRel.RustSearchWitness
public import RegexRel.RustNfaBackend
public import RegexRel.RustUtf8Order

@[expose] public section

namespace RegexRel.RustMinimumWordShortcut

open RustAstAdapter (Expr CheckedSet Atom)
open PublicAst (unionLanguages concatLanguages)
open WordOrder MinimumWord

abbrev Word := List Scalar

inductive Minimum where
  | empty
  | word (value : Word)
  | deferred
  deriving DecidableEq

def Sound (language : Language Scalar) : Minimum → Prop
  | .empty => language = 0
  | .word value => IsMinimum language value
  | .deferred => True

def byteSize (word : Word) : Nat :=
  (RustUtf8Order.bytes (RustSearchWitness.encode word)).length

def maxBytes : Nat := 1 <<< 20

theorem byteSize_append (left right : Word) : byteSize (left ++ right) =
    byteSize left + byteSize right := by
  simp only [byteSize, RustSearchWitness.encode, RustUtf8Order.bytes_ofList, List.map_append,
    RustUtf8Order.encodeChars, List.flatMap_append, List.length_append]

private theorem mapped_lex {left right : Word} (less : List.Lex (· < ·) left right) :
    List.Lex (· < ·) (left.map RustDebugChar.toChar) (right.map RustDebugChar.toChar) := by
  induction less with
  | nil => exact .nil
  | rel ordered =>
    apply List.Lex.rel
    exact ordered
  | cons _ ih => exact .cons ih

theorem utf8_scalar_order (left right : Word) :
    RustUtf8Order.bytes (RustSearchWitness.encode left) <
      RustUtf8Order.bytes (RustSearchWitness.encode right) ↔ left < right := by
  have ordered : StrictMono
      (fun w : Word => RustUtf8Order.bytes (RustSearchWitness.encode w)) := by
    intro l r lr
    rw [RustUtf8Order.bytes_lt_iff, String.lt_iff_toList_lt]
    simpa only [RustSearchWitness.encode, String.toList_ofList] using (List.lex_lt.mp (mapped_lex lr))
  exact ordered.lt_iff_lt

def prefers (candidate current : Word) : Bool :=
  decide (candidate.length < current.length ∨ candidate.length = current.length ∧
    RustUtf8Order.bytes (RustSearchWitness.encode candidate) <
      RustUtf8Order.bytes (RustSearchWitness.encode current))

def improve (current : Option Word) (candidate : Word) : Option Word :=
  match current with
  | none => some candidate
  | some old => some (if prefers candidate old then candidate else old)

theorem improve_spec {earlier next : Language Scalar} {current : Option Word} {candidate : Word}
    (past : ResultSpec earlier current) (new : IsMinimum next candidate) :
    ResultSpec (earlier + next) (improve current candidate) := by
  cases current with
  | none => simpa [improve, ResultSpec, show earlier = 0 from past] using new
  | some old =>
    have merged := minimum_union (show IsMinimum earlier old from past) new
    change IsMinimum (earlier + next) (if prefers candidate old then candidate else old)
    have insist : prefers candidate old = true ↔ ¬ ShortlexLE old candidate := by
      simp only [prefers, decide_eq_true_eq, utf8_scalar_order, ShortlexLE]
      rcases lt_trichotomy old.length candidate.length with shorter | equal | longer
      · simp [shorter, (ne_of_lt shorter).symm, Nat.not_lt_of_ge shorter.le]
      · simp [equal, not_le]
      · simp [longer, (ne_of_lt longer).symm, Nat.not_lt_of_ge longer.le]
    simpa only [insist, ite_not, choose] using merged

def minimumSet (set : CheckedSet) : Minimum :=
  match raw : RustIntervals.minimumRaw set.val with
  | none => .empty
  | some n => .word [⟨n, (RustIntervals.minimumRaw_sound raw).1⟩]

theorem minimum_set_spec (set : CheckedSet) (span : RustAstAdapter.Span) :
    Sound (Expr.charSet set span).denote (minimumSet set) := by
  rw [Expr.denote]
  unfold minimumSet
  split
  next absent =>
    simp only [Sound]
    have empty := (RustIntervals.minimumRaw_none_iff set.val set.property.1 set.property.2).mp absent
    ext word
    constructor
    · rintro ⟨c, accepted, rfl⟩
      have acceptedTest : Atom.test (.charSet set) c = true :=
        (Atom.test_eq_spec _ _).trans accepted
      exact Bool.noConfusion ((empty c).symm.trans acceptedTest)
    · intro impossible
      simp at impossible
  next value found =>
    obtain ⟨c, same, accepted, least⟩ :=
      RustIntervals.minimumRaw_correct set.val set.property.1 set.property.2 found
    have scalar : (⟨value, (RustIntervals.minimumRaw_sound found).1⟩ : Scalar) = c :=
      Subtype.ext same.symm
    simp only [scalar, Sound]
    change IsMinimum {word | ∃ c, set.val.any (fun i => i.contains c) = true ∧ word = [c]} [c]
    refine ⟨⟨c, (Atom.test_eq_spec (.charSet set) c).symm.trans accepted, rfl⟩, ?_⟩
    rintro _ ⟨d, member, rfl⟩
    exact (singleton_iff _ _).mpr (least d ((Atom.test_eq_spec (.charSet set) d).trans member))

def repeated (word : Word) : Nat → Word
  | 0 => []
  | count + 1 => repeated word count ++ word

theorem repeated_minimum {language : Language Scalar} {word : Word}
    (least : IsMinimum language word) (count : Nat) :
    IsMinimum (language ^ count) (repeated word count) := by
  induction count with
  | zero => simpa [repeated] using (minimum_epsilon (α := Scalar))
  | succ count ih => simpa only [pow_succ, repeated] using minimum_concat ih least

theorem repeated_bytes (word : Word) (count : Nat) : byteSize (repeated word count) =
    byteSize word * count := by
  induction count with
  | zero => rfl
  | succ count ih => simp [repeated, byteSize_append, ih, Nat.mul_succ]

theorem repeated_length (word : Word) (count : Nat) : (repeated word count).length =
    word.length * count := by
  induction count with
  | zero => rfl
  | succ count ih => simp [repeated, ih, Nat.mul_succ]

def repeatTail (language : Language Scalar) (lo : Nat) : Option Nat → Language Scalar
  | none => KStar.kstar language
  | some hi => (1 + language) ^ (hi - lo)

private theorem optional_tail_epsilon (language : Language Scalar) (count : Nat) :
    IsMinimum ((1 + language) ^ count) [] := by
  have nil : IsMinimum (1 + language) [] := ⟨Or.inl (minimum_epsilon (α := Scalar)).1, fun w _ => nil_le w⟩
  induction count with
  | zero => simpa using (minimum_epsilon (α := Scalar))
  | succ count ih => simpa [pow_succ] using minimum_concat ih nil

theorem repeat_tail_epsilon (language : Language Scalar) (lo : Nat) (hi : Option Nat) :
    IsMinimum (repeatTail language lo hi) [] := by
  cases hi with
  | none => exact minimum_star language
  | some hi => exact optional_tail_epsilon language (hi - lo)

/-- The clock and reserve decisions are observations of the enclosing run.
A path identifies the call and a position identifies a loop iteration in it. -/
structure Resources where
  wordClock : List Nat → Bool
  concatReserve : List Nat → Nat → Nat → Bool
  repeatReserve : List Nat → Nat → Bool
  repeatClock : List Nat → Nat → Bool
  usizeMax : Nat

def finishRepeat (resources : Resources) (path : List Nat) (lo : Nat) : Minimum → Minimum
  | .empty => .empty
  | .deferred => .deferred
  | .word value =>
    if value.isEmpty then .word []
    else
      let size := byteSize value * lo
      if size > resources.usizeMax || size > maxBytes ||
          !resources.repeatReserve path size ||
          !(List.range lo).all (resources.repeatClock path) then .deferred
      else .word (repeated value lo)

theorem finish_repeat_spec (resources : Resources) (path : List Nat) (lo : Nat) (hi : Option Nat)
    (positive : 0 < lo) {language : Language Scalar} {result : Minimum}
    (checked : Sound language result) :
    Sound (language ^ lo * repeatTail language lo hi) (finishRepeat resources path lo result) := by
  cases result with
  | empty =>
    change language = 0 at checked
    simp [finishRepeat, Sound, checked, zero_pow (Nat.ne_of_gt positive)]
  | deferred => trivial
  | word value =>
    have minimum := minimum_concat (repeated_minimum checked lo) (repeat_tail_epsilon language lo hi)
    have result : IsMinimum (language ^ lo * repeatTail language lo hi) (repeated value lo) := by
      simpa only [List.append_nil] using minimum
    simp only [finishRepeat]
    split
    · rename_i empty
      have nil : value = [] := List.isEmpty_iff.mp empty
      subst value
      have allNil (count : Nat) : repeated [] count = [] := by
        induction count with
        | zero => rfl
        | succ count ih => simpa only [repeated, List.append_nil] using ih
      simpa [Sound, allNil] using result
    · split
      · trivial
      · exact result


def finalizeAlt : Option Word → Minimum
  | none => .empty
  | some word => .word word

theorem finalize_alt_spec {language : Language Scalar} {best : Option Word}
    (known : ResultSpec language best) : Sound language (finalizeAlt best) := by
  cases best <;> exact known

mutual
  def compute (resources : Resources) (path : List Nat) (source : Expr) : Minimum :=
    if !resources.wordClock path then .deferred
    else match source with
      | .empty _ | .anchorStart _ | .anchorEnd _ => .word []
      | .literal value _ => .word [value]
      | .charSet set _ => minimumSet set
      | .alt branches _ => inspectAlt resources path branches 0 none
      | .concat parts _ => inspectConcat resources path parts 0 []
      | .repeat body lo hi _ =>
        if hi.any (· < lo) then .deferred
        else if lo = 0 then .word []
        else finishRepeat resources path lo (compute resources (path ++ [0]) body)
  termination_by sizeOf source
  decreasing_by all_goals simp_wf; all_goals omega

  def inspectAlt (resources : Resources) (path : List Nat) (branches : List Expr)
      (index : Nat) (best : Option Word) : Minimum :=
    match branches with
    | [] => finalizeAlt best
    | branch :: rest =>
      match compute resources (path ++ [index]) branch with
      | .deferred => .deferred
      | .empty => inspectAlt resources path rest (index + 1) best
      | .word value => inspectAlt resources path rest (index + 1) (improve best value)
  termination_by sizeOf branches
  decreasing_by all_goals simp_wf; all_goals omega

  def inspectConcat (resources : Resources) (path : List Nat) (parts : List Expr)
      (index : Nat) (earlier : Word) : Minimum :=
    match parts with
    | [] => .word earlier
    | part :: rest =>
      match compute resources (path ++ [index]) part with
      | .deferred => .deferred
      | .empty => .empty
      | .word value =>
        if byteSize earlier + byteSize value > maxBytes ||
            !resources.concatReserve path index (byteSize value) then .deferred
        else inspectConcat resources path rest (index + 1) (earlier ++ value)
  termination_by sizeOf parts
  decreasing_by all_goals simp_wf; all_goals omega
end

def AltSpec (resources : Resources) (branches : List Expr) : Prop :=
  ∀ path index (earlier : Language Scalar) best, ResultSpec earlier best →
    Sound (earlier + unionLanguages (branches.map Expr.denote))
      (inspectAlt resources path branches index best)

def ConcatSpec (resources : Resources) (parts : List Expr) : Prop :=
  ∀ path index (earlier : Language Scalar) word, IsMinimum earlier word →
    Sound (earlier * concatLanguages (parts.map Expr.denote))
      (inspectConcat resources path parts index word)

theorem compute_spec (resources : Resources) (source : Expr) :
    ∀ path, Sound source.denote (compute resources path source) := by
  induction source using Expr.rec
      (motive_2 := fun children => AltSpec resources children ∧ ConcatSpec resources children) with
  | empty span | anchorStart span | anchorEnd span =>
    intro path
    rw [compute, Expr.denote]
    split
    · trivial
    · exact minimum_epsilon
  | literal value span =>
    intro path
    rw [compute, Expr.denote]
    split
    · trivial
    · exact ⟨rfl, fun other same => by
        change other = [value] at same
        subst other
        exact WordOrder.refl _⟩
  | charSet set span =>
    intro path
    rw [compute]
    split
    · trivial
    · exact minimum_set_spec set span
  | alt branches span ih =>
    intro path
    rw [compute, Expr.denote]
    split
    · trivial
    · simpa only [zero_add] using ih.1 path 0 0 none rfl
  | concat parts span ih =>
    intro path
    rw [compute, Expr.denote]
    split
    · trivial
    · simpa only [one_mul] using ih.2 path 0 1 [] minimum_epsilon
  | «repeat» body lo hi span ih =>
    intro path
    rw [compute]
    split
    · trivial
    · split
      · trivial
      · by_cases zero : lo = 0
        · subst lo
          simp only [ite_true]
          cases hi with
          | none => simpa [Expr.denote, repeatTail, Sound] using repeat_tail_epsilon body.denote 0 none
          | some count => simpa [Expr.denote, repeatTail, Sound] using repeat_tail_epsilon body.denote 0 (some count)
        · rw [ite_eq_right zero]
          have result := finish_repeat_spec resources path lo hi (Nat.pos_of_ne_zero zero)
            (ih (path ++ [0]))
          cases hi <;> simpa [Expr.denote, repeatTail] using result
  | nil =>
    constructor
    · intro path index earlier best known
      rw [inspectAlt]
      simpa [unionLanguages] using finalize_alt_spec known
    · intro path index earlier word known
      rw [inspectConcat]
      simpa [concatLanguages, Sound] using known
  | cons child rest checked ih =>
    constructor
    · intro path index earlier best known
      rw [inspectAlt]
      cases result : compute resources (path ++ [index]) child with
      | deferred => trivial
      | empty =>
        have empty : child.denote = 0 := by simpa only [result, Sound] using checked (path ++ [index])
        simpa [unionLanguages, empty] using ih.1 path (index+1) earlier best known
      | word value =>
        have least : IsMinimum child.denote value := by simpa only [result, Sound] using checked (path ++ [index])
        simpa only [List.map_cons, unionLanguages, add_assoc] using
          ih.1 path (index+1) (earlier + child.denote) (improve best value) (improve_spec known least)
    · intro path index earlier word known
      rw [inspectConcat]
      cases result : compute resources (path ++ [index]) child with
      | deferred => trivial
      | empty =>
        have empty : child.denote = 0 := by simpa only [result, Sound] using checked (path ++ [index])
        simp [concatLanguages, Sound, empty]
      | word value =>
        have least : IsMinimum child.denote value := by simpa only [result, Sound] using checked (path ++ [index])
        change Sound _ (if byteSize word + byteSize value > maxBytes ||
          !resources.concatReserve path index (byteSize value) then .deferred
          else inspectConcat resources path rest (index + 1) (word ++ value))
        split
        · trivial
        · simpa only [List.map_cons, concatLanguages, mul_assoc] using
            ih.2 path (index+1) (earlier * child.denote) (word ++ value) (minimum_concat known least)


open RustNfaArena (Nfa interpret)
open RustNfaBackend (Compiled)

def replayFrom (nfa : Nfa) (capacity : Nat) (live : Nat → Bool) :
    Word → List Nat → Nat → Option Bool
  | [], subset, poll => if live poll then RustNfaSubset.accepting nfa subset else none
  | letter :: tail, subset, poll => do
    if !live poll then none
    else
      let next ← RustNfaStep.step nfa capacity subset letter
      if next.isEmpty then some false else replayFrom nfa capacity live tail next (poll+1)

def replay (compiled : Compiled) (live : Nat → Bool) (word : Word) : Option Bool := do
  if !live 0 then none
  else
    let start ← RustNfaStep.startSubset compiled.nfa compiled.side.capacity
    replayFrom compiled.nfa compiled.side.capacity live word start 1

theorem replay_from_sound (nfa : Nfa) (capacity : Nat) (live : Nat → Bool)
    (word : Word) (subset : List Nat) (poll : Nat) (answer : Bool)
    (ran : replayFrom nfa capacity live word subset poll = some answer) :
    RustNfaStep.matchesFrom nfa capacity word subset = some answer := by
  induction word generalizing subset poll with
  | nil =>
    by_cases timely : live poll = true
    · simpa [replayFrom, RustNfaStep.matchesFrom, timely] using ran
    · simp [replayFrom, timely] at ran
  | cons letter tail ih =>
    by_cases timely : live poll = true
    · cases moved : RustNfaStep.step nfa capacity subset letter with
      | none => simp [replayFrom, timely, moved] at ran
      | some next =>
        by_cases empty : next = []
        · simpa [replayFrom, RustNfaStep.matchesFrom, timely, moved, empty] using ran
        · simp [replayFrom, timely, moved, empty] at ran
          simp [RustNfaStep.matchesFrom, moved, empty, ih next (poll+1) ran]
    · simp [replayFrom, timely] at ran

theorem replay_membership (compiled : Compiled) (live : Nat → Bool) (word : Word) (answer : Bool)
    (ran : replay compiled live word = some answer) :
    answer = true ↔ word ∈ (RustSearchMachine.eNfa compiled.nfa compiled.side).accepts := by
  have matched : RustNfaStep.«matches» compiled.nfa compiled.side.capacity word = some answer := by
    by_cases timely : live 0 = true
    · cases started : RustNfaStep.startSubset compiled.nfa compiled.side.capacity with
      | none => simp [replay, timely, started] at ran
      | some start =>
        simp [replay, timely, started] at ran
        simpa [RustNfaStep.«matches», started] using
          replay_from_sound compiled.nfa compiled.side.capacity live word start 1 answer ran
    · simp [replay, timely] at ran
  obtain ⟨observed, checked, meaning⟩ := RustNfaStep.matches_correct
    compiled.side.wellFormed compiled.side.capacity compiled.side.reserved word
  have same := Option.some.inj (matched.symm.trans checked)
  simpa only [same, RustSearchMachine.eNfa] using meaning

inductive Choice where
  | disjoint
  | found (word : Word)
  | timedOut
  | fallback
  deriving DecidableEq

def Decision (left right : Language Scalar) : Choice → Prop
  | .disjoint => left ⊓ right = 0
  | .found word => IsMinimum (left ⊓ right) word
  | .timedOut | .fallback => True

structure ShortcutResources where
  construction : Resources
  disjointClock : Bool → Bool
  replayClock : Bool → Bool → Nat → Bool
  fallbackClock : Bool

def testCandidate (resources : ShortcutResources) (fromRight : Bool)
    (left right : Compiled) (candidate : Minimum) : Option Choice :=
  match candidate with
  | .empty => some (if resources.disjointClock fromRight then .disjoint else .timedOut)
  | .deferred => none
  | .word word =>
    match replay left (resources.replayClock fromRight false) word with
    | none => some .timedOut
    | some a =>
      match replay right (resources.replayClock fromRight true) word with
      | none => some .timedOut
      | some b => if a && b then some (.found word) else none

def shortcut (resources : ShortcutResources) (leftSource rightSource : Expr)
    (left right : Compiled) : Choice :=
  match testCandidate resources false left right (compute resources.construction [0] leftSource) with
  | some result => result
  | none =>
    match testCandidate resources true left right (compute resources.construction [1] rightSource) with
    | some result => result
    | none => if resources.fallbackClock then .fallback else .timedOut

def Represents (compiled : Compiled) (source : Expr) : Prop :=
  ∀ word, word ∈ (RustSearchMachine.eNfa compiled.nfa compiled.side).accepts ↔ word ∈ source.denote

theorem candidate_spec (resources : ShortcutResources) (fromRight : Bool)
    (left right : Compiled) (ls rs : Expr) (leftMeaning : Represents left ls)
    (rightMeaning : Represents right rs) (candidate : Minimum) (outcome : Choice)
    (derived : Sound (if fromRight then rs.denote else ls.denote) candidate)
    (ran : testCandidate resources fromRight left right candidate = some outcome) :
    Decision ls.denote rs.denote outcome := by
  cases candidate with
  | empty =>
    simp only [testCandidate, Option.some.injEq] at ran
    subst outcome
    cases fromRight
    · have zero : ls.denote = 0 := derived
      split
      · simp [Decision, zero]
      · trivial
    · have zero : rs.denote = 0 := derived
      split
      · simp [Decision, zero]
      · trivial
  | deferred => simp [testCandidate] at ran
  | word word =>
    unfold testCandidate at ran
    cases l : replay left (resources.replayClock fromRight false) word with
    | none =>
      have eq : outcome = .timedOut := by simpa [l] using ran.symm
      subst outcome
      trivial
    | some a =>
      cases r : replay right (resources.replayClock fromRight true) word with
      | none =>
        have eq : outcome = .timedOut := by simpa [l,r] using ran.symm
        subst outcome
        trivial
      | some b =>
        have success : (a && b) = true := by
          by_contra refused
          simp [l,r,refused] at ran
        have eq : outcome = .found word := by simpa [l,r,success] using ran.symm
        subst outcome
        obtain ⟨isLeft,isRight⟩ := show a = true ∧ b = true from by simpa only [Bool.and_eq_true] using success
        have inLeft := (leftMeaning word).mp ((replay_membership _ _ _ _ l).mp isLeft)
        have inRight := (rightMeaning word).mp ((replay_membership _ _ _ _ r).mp isRight)
        cases fromRight
        · exact CanonicalOverlap.common_minimum_left derived inRight
        · exact CanonicalOverlap.common_minimum_right derived inLeft

theorem concrete_shortcut_contract (resources : ShortcutResources) (ls rs : Expr)
    (left right : Compiled) (leftMeaning : Represents left ls) (rightMeaning : Represents right rs) :
    Decision ls.denote rs.denote (shortcut resources ls rs left right) := by
  unfold shortcut
  split
  · rename_i result ran
    exact candidate_spec resources false left right ls rs leftMeaning rightMeaning _ result
      (compute_spec resources.construction ls [0]) ran
  · split
    · rename_i result ran
      exact candidate_spec resources true left right ls rs leftMeaning rightMeaning _ result
        (compute_spec resources.construction rs [1]) ran
    · split <;> trivial


theorem byte_size_eq_utf8 (word : Word) : byteSize word = (RustSearchWitness.encode word).utf8ByteSize := by
  simp only [byteSize, RustUtf8Order.bytes, List.length_map, Array.length_toList,
    ByteArray.size_data, String.size_toByteArray]

theorem compiled_shortcut (resources : ShortcutResources) (ls rs : Expr)
    (leftMemory rightMemory : RustNfaArena.Resources)
    (leftSource : RustNfaCompile.SourceAdmissible leftMemory.wordMax ls)
    (rightSource : RustNfaCompile.SourceAdmissible rightMemory.wordMax rs)
    (leftSpace : RustNfaCompile.BuildEnvelope leftMemory [] ls)
    (rightSpace : RustNfaCompile.BuildEnvelope rightMemory [] rs) :
    ∃ left right, RustNfaBackend.compile leftMemory ls = some left ∧
      RustNfaBackend.compile rightMemory rs = some right ∧
      Decision ls.denote rs.denote (shortcut resources ls rs left right) := by
  obtain ⟨left,leftBuilt,leftMeaning⟩ :=
    RustNfaBackend.compile_admitted leftMemory ls leftSource leftSpace
  obtain ⟨right,rightBuilt,rightMeaning⟩ :=
    RustNfaBackend.compile_admitted rightMemory rs rightSource rightSpace
  exact ⟨left,right,leftBuilt,rightBuilt,
    concrete_shortcut_contract resources ls rs left right leftMeaning rightMeaning⟩

def crossing : CheckedSet :=
  ⟨[⟨0xD800,0xE000⟩], by simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩

theorem surrogate_lower_bound_jumps : minimumSet crossing =
    .word [⟨0xE000, by decide⟩] := by decide +kernel

end RegexRel.RustMinimumWordShortcut
