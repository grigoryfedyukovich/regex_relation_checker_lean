import RegexRel.OneReader.GroupSccFrames

/-! Unbounded-depth composition in the ordinary balanced-empty-group
fragment of the parser SCC. The predicate is relational on the typed
input cursor, so the proof covers arbitrary enclosing prefix/suffix,
configuration value, policy and nesting depth, within pinned word bounds.
Every recursive first-party parser call uses the same actual code interpreter.
This fragment is not a claim about arbitrary parser inputs. -/
namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RustParserRecursive (nextChar stopsConcat alternating concatenating alternatives
  concatNode altNode Parsed)
open RegexSourceLanguage (Policy)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def StopsGroup (input : String) (pos : Nat) : Prop :=
  peek input pos = none ∨ ∃ off, peek input pos = some ⟨off,')'⟩

inductive Spine (input : String) : Nat → Nat → Nat → Prop
  | nil {pos} : StopsGroup input pos → Spine input pos pos 0
  | wrap {start mid n openOffset closeOffset} :
      peek input start = some ⟨openOffset,'('⟩ →
      Spine input (start+1) mid n →
      peek input mid = some ⟨closeOffset,')'⟩ →
      StopsGroup input (mid+1) →
      Spine input start (mid+1) (n+1)

theorem Spine.stops {input start stop n} (s : Spine input start stop n) :
    StopsGroup input stop := by
  cases s with
  | nil h => exact h
  | wrap _ _ _ h => exact h

theorem Spine.first {input start stop n o} (s : Spine input start stop n)
    (closing : peek input stop = some ⟨o,')'⟩) :
    ∃ off ch, peek input start = some ⟨off,ch⟩ ∧ (ch = '(' ∨ ch = ')') := by
  cases s with
  | nil _ => exact ⟨o,')',closing,Or.inr rfl⟩
  | @wrap start mid n off close h _ _ _ => exact ⟨off,'(',h,Or.inl rfl⟩

theorem Spine.width {input start stop n} (s : Spine input start stop n) :
    stop = start + 2*n := by
  induction s with
  | nil => omega
  | wrap _ _ _ _ ih => omega

private theorem stoppedModel (input : String) (pos : Nat) (s : StopsGroup input pos) :
    stopsConcat input pos = true ∧ nextChar input pos ≠ some '|' ∧
      ∀ (policy : Policy) (e : RustAstAdapter.Expr),
        RustParserRepeat.parseRepeat policy input e pos = .ok (e,pos) := by
  rcases s with h | ⟨off,h⟩ <;>
    simp [stopsConcat,nextChar,h,RustParserRepeat.parseRepeat,RustParserRepeat.quantifier,
      Except.bind,Except.pure,bind,pure]

/-- Agreement for every sufficient model fuel, independent of interpreter
depth and block bounds. The model recursively constructs the same span. -/
theorem spineModel (policy : Policy) (input : String) {start stop n : Nat}
    (s : Spine input start stop n) (fuel : Nat) (large : 3*n + 2 ≤ fuel) :
    alternating policy input fuel start = .ok ⟨.empty (sourceSpan input start stop),stop⟩ := by
  induction s generalizing fuel with
  | @nil pos stopped =>
    have ht := stoppedModel input pos stopped
    obtain ⟨f,h⟩ : ∃ f, fuel = f+1+1 := ⟨fuel-2,by omega⟩
    subst fuel
    simp [alternating,concatenating,alternatives,ht.1,ht.2.1,concatNode,altNode,
      Except.bind,Except.pure,bind,pure]
  | @wrap start mid n openOffset closeOffset opening inside closing stopped ih =>
    obtain ⟨f,h⟩ : ∃ f, fuel = f+1+1+1 := ⟨fuel-3,by omega⟩
    subst fuel
    obtain ⟨o,ch,looking,plain⟩ := inside.first closing
    have startChar : nextChar input start = some '(' := by simp [nextChar,opening]
    have plain' : nextChar input (start+1) ≠ some '?' := by
      rcases plain with rfl | rfl <;> simp [nextChar,looking]
    have closes : nextChar input mid = some ')' := by simp [nextChar,closing]
    have nested := ih f (by omega)
    have a := (RustParserRecursive.plain_group_erasure policy input f start
      ⟨.empty (sourceSpan input (start+1) mid),mid⟩ startChar plain' nested closes).1
    have atStart : stopsConcat input start = false := by simp [stopsConcat,startChar]
    have ht := stoppedModel input (mid+1) stopped
    have atom : RustParserRecursive.atom policy input (f+1) start =
        .ok ⟨.empty (sourceSpan input start (mid+1)),mid+1⟩ := a
    have repModel := ht.2.2 policy (.empty (sourceSpan input start (mid+1)))
    have rest : concatenating policy input (f+1) (mid+1) = .ok ⟨[],mid+1⟩ := by
      simp [concatenating,ht.1]
    simp [alternating,concatenating,atStart,atom,repModel,rest,alternatives,ht.2.1,
      concatNode,altNode,Except.bind,Except.pure,bind,pure]


end RegexRel.OneReader.ParserGroup
