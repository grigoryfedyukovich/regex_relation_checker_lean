import RegexRel.OneReader.ClassParserRangeDispatch
import RegexRel.OneReader.ClassParserConcrete
import RegexRel.OneReader.ClassParserSetModel

/-! Full class-body trace relation. Each constructor records a real cursor
branch and (where called) a precisely checked child invocation. There is
no assumed class result or externally imposed loop bound. The path theorem
composes every compiled branch by structural induction on a finite trace. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustCharsetPrimitives (u32Max)
open RustParserClass (canExtendRange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

structure ClassReady (img : Array String) : Prop where
  classBody : classCheck img = true
  cursor : LinkedBodies.check img = true
  lookahead : lookaheadCheck img = true
  span : Leaves.Id.spanNew.capture.check img = true
  expression : Leaves.Id.exprNew.capture.check img = true
  empty : CharSets.checkEmpty img = true
  union : Union.check img = true
  newError : FrontendErrors.newCheck img = true
  syntaxErr : FrontendErrors.syntaxCheck img = true
  unsupportedErr : FrontendErrors.unsupportedCheck img = true
  joinSpan : spanJoinCheck img = true

def atomAudit (img : Array String) (cfg : Val) (input : String) (pos start : Nat)
    (seen : Bool) (out owner : Val) : Prop :=
  ∃ log : List Val, runAtomAudit img (checkedAtomDeps img cfg) (ownerValue input pos) cfg start seen =
    some (out,owner,.node "DropLog" log)

def readBound (input : String) (p : Nat) : Prop :=
  p+1 < 2^64

inductive ClassTrace (img : Array String) (input : String) (start : Nat)
    (mode : Alphabet) (fields : List Val) (negated : Bool) (clipFuel : Nat) :
    Bool → Nat → List Interval → Val → Val → Prop where
  | eof {seen pos acc} (read : peek input pos = none) (fits : readBound input pos) :
    ClassTrace img input start mode fields negated clipFuel seen pos acc
      (err (FrontendErrors.error (.node "Syntax" []) unterminated start input.utf8ByteSize FrontendErrors.absent))
      (ownerValue input pos)
  | close {pos off acc result} (read : peek input pos = some ⟨off,']'⟩)
      (fits : readBound input pos) (offsetFits : off+1 < 2^64)
      (view : (if negated then invokeComplement img (CharSets.charset acc) (ScalarIntervals.tag mode)
        else invokeClipped img clipFuel (CharSets.charset acc) (ScalarIntervals.tag mode)) =
        some (CharSets.charset result)) :
    ClassTrace img input start mode fields negated clipFuel true pos acc
      (ok (expr (.node "CharSet" [CharSets.charset result]) start (off+1))) (ownerValue input (pos+1))
  | firstError {seen pos acc entry reason owner}
      (read : peek input pos = some entry) (openClass : entry.character ≠ ']' ∨ seen = false)
      (fits : readBound input pos)
      (atom : atomAudit img (.node "Config" (ScalarIntervals.tag mode :: fields)) input pos start seen (err reason) owner) :
    ClassTrace img input start mode fields negated clipFuel seen pos acc (err reason) owner
  | unit {seen pos after acc entry item literal itemSpan out owner}
      (read : peek input pos = some entry) (openClass : entry.character ≠ ']' ∨ seen = false)
      (fits : readBound input pos) (afterFits : readBound input after)
      (atom : atomAudit img (.node "Config" (ScalarIntervals.tag mode :: fields)) input pos start seen
        (ok (atomValue (CharSets.charset item) literal itemSpan)) (ownerValue input after))
      (select : canExtendRange input after = false)
      (bounded : AccOK acc) (itemOK : AccOK item)
      (tail : ClassTrace img input start mode fields negated clipFuel true after
        (RustCharsetUnion.union u32Max acc item) out owner) :
    ClassTrace img input start mode fields negated clipFuel seen pos acc out owner
  | secondError {seen pos after h acc entry lSet literal lSpan reason owner}
      (read : peek input pos = some entry) (openClass : entry.character ≠ ']' ∨ seen = false)
      (fits : readBound input pos) (afterFits : readBound input after)
      (atom : atomAudit img (.node "Config" (ScalarIntervals.tag mode :: fields)) input pos start seen
        (ok (atomValue lSet literal lSpan)) (ownerValue input after))
      (select : canExtendRange input after = true) (dash : peek input after = some ⟨h,'-'⟩)
      (second : atomAudit img (.node "Config" (ScalarIntervals.tag mode :: fields)) input (after+1) start true
        (err reason) owner) :
    ClassTrace img input start mode fields negated clipFuel seen pos acc (err reason) owner
  | nonLiteral {seen pos after h last acc entry lSet rSet lSpan lo hi left right}
      (read : peek input pos = some entry) (openClass : entry.character ≠ ']' ∨ seen = false)
      (fits : readBound input pos) (afterFits : readBound input after)
      (atom : atomAudit img (.node "Config" (ScalarIntervals.tag mode :: fields)) input pos start seen
        (ok (atomValue lSet (literalOption left) lSpan)) (ownerValue input after))
      (select : canExtendRange input after = true) (dash : peek input after = some ⟨h,'-'⟩)
      (second : atomAudit img (.node "Config" (ScalarIntervals.tag mode :: fields)) input (after+1) start true
        (ok (atomValue rSet (literalOption right) (span lo hi))) (ownerValue input last))
      (notLiteral : left = none ∨ right = none) :
    ClassTrace img input start mode fields negated clipFuel seen pos acc
      (err (FrontendErrors.error (.node "Unsupported" []) literalEndpointsMessage h hi FrontendErrors.absent))
      (ownerValue input last)
  | reversed {seen pos after h last acc entry lSet rSet a b c e left right}
      (read : peek input pos = some entry) (openClass : entry.character ≠ ']' ∨ seen = false)
      (fits : readBound input pos) (afterFits : readBound input after)
      (atom : atomAudit img (.node "Config" (ScalarIntervals.tag mode :: fields)) input pos start seen
        (ok (atomValue lSet (literalOption (some left)) (span a b))) (ownerValue input after))
      (select : canExtendRange input after = true) (dash : peek input after = some ⟨h,'-'⟩)
      (second : atomAudit img (.node "Config" (ScalarIntervals.tag mode :: fields)) input (after+1) start true
        (ok (atomValue rSet (literalOption (some right)) (span c e))) (ownerValue input last))
      (order : right.toNat < left.toNat) :
    ClassTrace img input start mode fields negated clipFuel seen pos acc
      (err (FrontendErrors.error (.node "Syntax" []) (MatchCLI.reversed left right) (min a c) (max b e) FrontendErrors.absent))
      (ownerValue input last)
  | range {seen pos after h last acc entry lSet rSet lSpan rSpan left right intervals out owner}
      (read : peek input pos = some entry) (openClass : entry.character ≠ ']' ∨ seen = false)
      (fits : readBound input pos) (afterFits : readBound input after)
      (atom : atomAudit img (.node "Config" (ScalarIntervals.tag mode :: fields)) input pos start seen
        (ok (atomValue lSet (literalOption (some left)) lSpan)) (ownerValue input after))
      (select : canExtendRange input after = true) (dash : peek input after = some ⟨h,'-'⟩)
      (second : atomAudit img (.node "Config" (ScalarIntervals.tag mode :: fields)) input (after+1) start true
        (ok (atomValue rSet (literalOption (some right)) rSpan)) (ownerValue input last))
      (order : left.toNat ≤ right.toNat)
      (constructed : EscapeLiteral.ConstructorWorld.runFromInterval img left right = some (CharSets.charset intervals))
      (bounded : AccOK acc) (itemOK : AccOK intervals)
      (tail : ClassTrace img input start mode fields negated clipFuel true last
        (RustCharsetUnion.union u32Max acc intervals) out owner) :
    ClassTrace img input start mode fields negated clipFuel seen pos acc out owner

theorem classTrace_returns {img input start mode fields negated clipFuel seen pos acc out owner}
    (g : ClassReady img) (len : (charIndices input).length < 2^64)
    (trace : ClassTrace img input start mode fields negated clipFuel seen pos acc out owner)
    (s : Store) (log : List Val)
    (held : LoopState s input pos start (.node "Config" (ScalarIntervals.tag mode :: fields)) negated seen acc log) :
    Returns (classWorld img (checkedAtomDeps img (.node "Config" (ScalarIntervals.tag mode :: fields))) clipFuel)
      classCode 11 s (classPost out owner) := by
  let cfg := Val.node "Config" (ScalarIntervals.tag mode :: fields)
  let d := checkedAtomDeps img cfg
  change LoopState s input pos start cfg negated seen acc log at held
  change Returns (classWorld img d clipFuel) classCode 11 s (classPost out owner)
  induction trace generalizing s log with
  | eof read fits =>
    exact loopEof d clipFuel g.cursor g.span g.newError g.syntaxErr s _ _ _ cfg _ _ _ log held read len (by unfold readBound at fits; omega)
  | close read fits offsetFits view =>
    exact loopClose d clipFuel g.cursor g.span g.expression s _ _ _ _ _ _ _ _ _ log held read len (by unfold readBound at fits; omega) offsetFits view
  | firstError read openClass fits atom =>
    obtain ⟨atomLog,ran⟩ := atom
    refine loopOpen d clipFuel g.cursor s _ _ start cfg negated _ _ log _ held read openClass len (by unfold readBound at fits; omega) _ ?_
    intro t held
    exact firstAtomErr img d clipFuel t _ _ start cfg negated _ _ log atomLog _ _ held ran
  | unit read openClass fits afterFits atom select bounded itemOK tail ih =>
    obtain ⟨atomLog,ran⟩ := atom
    refine loopOpen d clipFuel g.cursor s _ _ start cfg negated _ _ log _ held read openClass len (by unfold readBound at fits; omega) _ ?_
    intro t held
    refine firstAtomOk d clipFuel g.cursor t _ _ start _ cfg negated _ _ log atomLog _ held ran len (by unfold readBound at afterFits; omega) _ ?_
    intro t held first look
    refine selectItem d clipFuel g.lookahead t _ _ start cfg negated _ _ _ held first look afterFits _ ?_ ?_
    · intro t held first _
      exact unitUnion d clipFuel g.union t _ _ start cfg negated _ _ _ _ _ held first (unionFits _ _ bounded itemOK) _ (fun u inv => ih u _ inv)
    · intro t held first range
      simp [select] at range
  | secondError read openClass fits afterFits atom select dash second =>
    obtain ⟨atomLog,ran⟩ := atom
    obtain ⟨secondLog,ran2⟩ := second
    refine loopOpen d clipFuel g.cursor s _ _ start cfg negated _ _ log _ held read openClass len (by unfold readBound at fits; omega) _ ?_
    intro t held
    refine firstAtomOk d clipFuel g.cursor t _ _ start _ cfg negated _ _ log atomLog _ held ran len (by unfold readBound at afterFits; omega) _ ?_
    intro t held first look
    refine selectItem d clipFuel g.lookahead t _ _ start cfg negated _ _ _ held first look afterFits _ ?_ ?_
    · intro t held first unit; simp [select] at unit
    · intro t held first _
      exact secondAtomErr d clipFuel g.cursor t _ _ start _ cfg negated _ _ secondLog _ _ _ _ _ held first dash ran2 len (by unfold readBound at afterFits; omega)
  | nonLiteral read openClass fits afterFits atom select dash second notLiteral =>
    obtain ⟨atomLog,ran⟩ := atom
    obtain ⟨secondLog,ran2⟩ := second
    refine loopOpen d clipFuel g.cursor s _ _ start cfg negated _ _ log _ held read openClass len (by unfold readBound at fits; omega) _ ?_
    intro t held
    refine firstAtomOk d clipFuel g.cursor t _ _ start _ cfg negated _ _ log atomLog _ held ran len (by unfold readBound at afterFits; omega) _ ?_
    intro t held first look
    refine selectItem d clipFuel g.lookahead t _ _ start cfg negated _ _ _ held first look afterFits _ ?_ ?_
    · intro t held first unit; simp [select] at unit
    · intro t held first _
      refine secondAtomOk d clipFuel g.cursor t _ _ start _ _ cfg negated _ _ secondLog _ _ held first dash ran2 len (by unfold readBound at afterFits; omega) _ ?_
      intro t held first dash second
      refine selectRange img d clipFuel t _ _ start _ cfg negated _ _ _ _ _ _ _ _ held first second dash _ ?_ ?_ ?_
      · intro t held first second dash _
        exact nonLiteralTail d clipFuel g.span g.newError g.unsupportedErr t _ _ start _ _ _ cfg negated _ _ _ _ _ _ _ held first second dash
      · intro t a b held first second lo hi l r ord
        rcases notLiteral with x|x <;> simp [x] at *
      · intro t a b held first second lo hi l r ord
        rcases notLiteral with x|x <;> simp [x] at *
  | reversed read openClass fits afterFits atom select dash second order =>
    obtain ⟨atomLog,ran⟩ := atom
    obtain ⟨secondLog,ran2⟩ := second
    refine loopOpen d clipFuel g.cursor s _ _ start cfg negated _ _ log _ held read openClass len (by unfold readBound at fits; omega) _ ?_
    intro t held
    refine firstAtomOk d clipFuel g.cursor t _ _ start _ cfg negated _ _ log atomLog _ held ran len (by unfold readBound at afterFits; omega) _ ?_
    intro t held first look
    refine selectItem d clipFuel g.lookahead t _ _ start cfg negated _ _ _ held first look afterFits _ ?_ ?_
    · intro t held first unit; simp [select] at unit
    · intro t held first _
      refine secondAtomOk d clipFuel g.cursor t _ _ start _ _ cfg negated _ _ secondLog _ _ held first dash ran2 len (by unfold readBound at afterFits; omega) _ ?_
      intro t held first dash second
      refine selectRange img d clipFuel t _ _ start _ cfg negated _ _ _ _ _ _ _ _ held first second dash _ ?_ ?_ ?_
      · intro t held first second dash missing; simp at missing
      · intro t a b held first second lo hi l r ord
        simp only [Option.some.injEq] at l r
        subst a; subst b
        exact reversedTail d clipFuel g.joinSpan g.newError g.syntaxErr t _ _ start _ _ _ _ cfg negated _ _ _ _ _ _ held first second lo hi
      · intro t a b held first second lo hi l r ord
        simp only [Option.some.injEq] at l r
        subst a; subst b; omega
  | range read openClass fits afterFits atom select dash second order constructed bounded itemOK tail ih =>
    obtain ⟨atomLog,ran⟩ := atom
    obtain ⟨secondLog,ran2⟩ := second
    refine loopOpen d clipFuel g.cursor s _ _ start cfg negated _ _ log _ held read openClass len (by unfold readBound at fits; omega) _ ?_
    intro t held
    refine firstAtomOk d clipFuel g.cursor t _ _ start _ cfg negated _ _ log atomLog _ held ran len (by unfold readBound at afterFits; omega) _ ?_
    intro t held first look
    refine selectItem d clipFuel g.lookahead t _ _ start cfg negated _ _ _ held first look afterFits _ ?_ ?_
    · intro t held first unit; simp [select] at unit
    · intro t held first _
      refine secondAtomOk d clipFuel g.cursor t _ _ start _ _ cfg negated _ _ secondLog _ _ held first dash ran2 len (by unfold readBound at afterFits; omega) _ ?_
      intro t held first dash second
      refine selectRange img d clipFuel t _ _ start _ cfg negated _ _ _ _ _ _ _ _ held first second dash _ ?_ ?_ ?_
      · intro t held first second dash missing; simp at missing
      · intro t a b held first second lo hi l r ord
        simp only [Option.some.injEq] at l r
        subst a; subst b; omega
      · intro t a b held first second lo hi l r ord
        simp only [Option.some.injEq] at l r
        subst a; subst b
        exact rangeUnion d clipFuel g.union t _ _ start cfg negated _ _ _ _ _ _ _ _ _ held first second lo hi constructed
          (unionFits _ _ bounded itemOK) _ (fun u inv => ih u _ inv)

theorem classTrace_run {img : Array String} (g : ClassReady img)
    (input : String) (pos start : Nat) (mode : Alphabet) (fields : List Val) (clipFuel : Nat)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64)
    (out owner : Val)
    (trace : ClassTrace img input start mode fields (hasCaret input pos) clipFuel false
      (if hasCaret input pos then pos+1 else pos) [] out owner) :
    ∃ n, ∀ extra, checkedClass img clipFuel (n+extra) (ownerValue input pos)
      (.node "Config" (ScalarIntervals.tag mode :: fields)) start = some (out,owner) := by
  let cfg := Val.node "Config" (ScalarIntervals.tag mode :: fields)
  let d := checkedAtomDeps img cfg
  have ran := classEntry d clipFuel g.cursor g.empty input pos start cfg len fits
    (classPost out owner) (fun t held => classTrace_returns g len trace t [] held)
  obtain ⟨n,t,post,all⟩ := ran
  exact ⟨n,fun extra => by
    simp [checkedClass,runClass,runClassAudit,g.classBody,all extra,d,cfg,classPost] at post ⊢
    exact ⟨post.1,post.2.1⟩⟩

end RegexRel.OneReader.ClassParser
