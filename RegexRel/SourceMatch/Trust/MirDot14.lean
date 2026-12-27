module

public import RegexRel.SourceMatch.Trust.TypedReleaseRegions14
public import RegexRel.SourceMatch.Trust.CharsetAny13

/-! Connect the actual CharSet::any branch to the typed alphabet constructor,
singleton newline constructor, subtraction and temporary-owner drops.
The newline constructor's output, not a supplied singleton, is consumed. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirDot14

open MirNormalization14 (WordInterval Vector project)
open MirBorrow14 (fresh borrow push handle)
open MirVectorLoans14 (moveOut moved)
open MirBox14 (Layout Usize)
open RustCharsetAlphabet (newline dotIntervals)

structure Receipt where
  universeOwner : Vector
  singletonOwner : Option Vector
  finalOwner : Vector
  value : List WordInterval

def run (layout : Layout) (owner : Nat) (address : Usize) (mode : Alphabet) (matchesNewline : Bool) :
    Option Receipt := do
  let domain ← MirAlphabet14.makeUniverse owner mode
  if matchesNewline then
    let (dead,vals) ← moveOut domain
    return ⟨dead,none,dead,vals⟩
  else
    let single ← MirCharsetConstruct14.singleton layout (owner+4) address newline
    let newSingleton := fresh (owner+6) single.value
    let (d,universeCell) ← borrow domain .shared
    let (s,singleCell) ← borrow newSingleton .shared
    let result ← MirSubtract14.body universeCell singleCell d s
    let deadUniverse ← MirAlphabet14.dropTemporary universeCell d
    let deadSingle ← MirAlphabet14.dropTemporary singleCell s
    return ⟨deadUniverse,some deadSingle,result.output,result.value⟩

theorem run_true (layout : Layout) (owner : Nat) (address : Usize) (mode : Alphabet) :
    ∃ receipt, run layout owner address mode true = some receipt ∧
      receipt.universeOwner.contents = none ∧ receipt.singletonOwner = none ∧
      receipt.finalOwner.contents = none ∧ receipt.value.map project = dotIntervals mode true := by
  let domain := fresh (owner+3) (MirAlphabet14.scalarIntervals mode)
  refine ⟨⟨moved domain,none,moved domain,MirAlphabet14.scalarIntervals mode⟩,?_,rfl,rfl,rfl,?_⟩
  · rw [run,MirAlphabet14.universe_exact]
    simp only [Bind.bind,Option.bind_some,if_true]
    change (moveOut domain).bind _ = _
    rw [MirVectorLoans14.move_exact domain _ rfl rfl]
    rfl
  · exact MirAlphabet14.scalar_projection mode

theorem run_false (layout : Layout) (owner : Nat) (address : Usize) (mode : Alphabet)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh (owner+4) address)) = true) :
    ∃ receipt, run layout owner address mode false = some receipt ∧
      receipt.universeOwner.contents = none ∧ receipt.singletonOwner.isSome = true ∧
      (∀ s, receipt.singletonOwner = some s → s.contents = none) ∧
      receipt.finalOwner.contents = none ∧ receipt.value.map project = dotIntervals mode false := by
  let domain := fresh (owner+3) (MirAlphabet14.scalarIntervals mode)
  obtain ⟨single,ranSingle,_,_,singleValue⟩ := MirCharsetConstruct14.singleton_exact layout (owner+4) address newline admitted
  let singleton := fresh (owner+6) single.value
  obtain ⟨result,ranSub,finished,projected⟩ := MirSubtract14.body_exact
    (push domain .shared) (push singleton .shared) (handle domain .shared) (handle singleton .shared)
    (MirAlphabet14.scalarIntervals mode) single.value (MirAlphabet14.read_fresh _ _) (MirAlphabet14.read_fresh _ _)
  let deadU : Vector := {domain with next := 1,epoch := 1,contents := none}
  let deadS : Vector := {singleton with next := 1,epoch := 1,contents := none}
  refine ⟨⟨deadU,some deadS,result.output,result.value⟩,?_,rfl,rfl,?_,finished,?_⟩
  · rw [run,MirAlphabet14.universe_exact]
    simp only [Bind.bind,Option.bind_some,Bool.false_eq_true,if_false]
    rw [ranSingle]
    simp only [Option.bind_some]
    rw [show borrow domain .shared = some (handle domain .shared,push domain .shared) from MirBorrow14.borrow_fresh _ _ _]
    simp only [Option.bind_some]
    rw [show borrow singleton .shared = some (handle singleton .shared,push singleton .shared) from MirBorrow14.borrow_fresh _ _ _]
    simp only [Option.bind_some]
    rw [ranSub]
    simp only [Option.bind_some]
    rw [show MirAlphabet14.dropTemporary (push domain .shared) (handle domain .shared) = some deadU from MirAlphabet14.drop_exact _ _]
    simp only [Option.bind_some]
    rw [show MirAlphabet14.dropTemporary (push singleton .shared) (handle singleton .shared) = some deadS from MirAlphabet14.drop_exact _ _]
    rfl
  · intro s eq
    have h : deadS = s := Option.some.inj eq
    rw [← h]
  · rw [projected,MirAlphabet14.scalar_projection,singleValue]
    rfl

theorem exact_value (layout : Layout) (owner : Nat) (address : Usize) (mode : Alphabet) (matchesNewline : Bool)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh (owner+4) address)) = true) :
    (run layout owner address mode matchesNewline).map (fun result => result.value.map project) =
      some (dotIntervals mode matchesNewline) := by
  cases matchesNewline
  · obtain ⟨rec,ran,_,_,_,_,projected⟩ := run_false layout owner address mode admitted
    simp [ran,projected]
  · obtain ⟨rec,ran,_,_,_,projected⟩ := run_true layout owner address mode
    simp [ran,projected]

theorem membership (layout : Layout) (owner : Nat) (address : Usize) (mode : Alphabet) (matchesNewline : Bool)
    (admitted : MirBox14.admissible layout (MirBox14.pointer (MirBox14.fresh (owner+4) address)) = true)
    (ch : Scalar) :
    (run layout owner address mode matchesNewline).map (fun result => RustIntervals.test (result.value.map project) ch) =
      some ((RegexRel.dot matchesNewline).test mode ch) := by
  have proj := exact_value layout owner address mode matchesNewline admitted
  have e := congrArg (Option.map (fun ranges => RustIntervals.test ranges ch)) proj
  simpa [Option.map_map,Function.comp_def,(RustCharsetAlphabet.dot_contract mode matchesNewline).2.2] using e

end RegexRel.SourceMatch.Trust.MirDot14
