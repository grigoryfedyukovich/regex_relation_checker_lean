import RegexRel.OneReader.EscapeLiteralAdjacentCode
import RegexRel.OneReader.EscapeLiteralEscapeCalls
import RegexRel.OneReader.EscapeLiteralConstructorBasicFacts

namespace RegexRel.OneReader.EscapeLiteral.Adjacent
open EscapeLiteralAdjacentCode
open EscapeLiteralCode
open RustCharsetPrimitives (alphabetIntervals singleton u32Max)
open RustCharsetNormalize (Bounded)
open Decimal (blank readRef)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

def intervalClone (img : Array String) (v : Val) : Option Val :=
  Leaves.runChecked Leaves.Id.intervalClone.capture img Leaves.world (Leaves.refFrame blank 1 v)

def cloneIntervals (img : Array String) (xs : List Val) : Option Val :=
  (xs.mapM (intervalClone img)).map (Val.node "slice")

theorem intervalClone_exact {img} (gate : Leaves.Id.intervalClone.capture.check img = true) (v : Interval) :
    intervalClone img (CharSets.interval v) = some (CharSets.interval v) := by
  simp only [intervalClone,Leaves.runChecked_eq _ _ _ _ gate,CharSets.interval,Leaves.intervalClone_exact]

theorem cloneIntervals_exact {img} (gate : Leaves.Id.intervalClone.capture.check img = true) (xs : List Interval) :
    cloneIntervals img (xs.map CharSets.interval) = some (CharSets.vector xs) := by
  have each : (xs.map CharSets.interval).mapM (intervalClone img) = some (xs.map CharSets.interval) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [List.mapM_cons,intervalClone_exact gate,ih]
  simp [cloneIntervals,each,CharSets.vector]

def subtractService (img : Array String) (s : Store) (left right : Val) : Option Val := do
  let xs ← decodeCharset (← readRef s left)
  let ys ← decodeCharset (← readRef s right)
  Subtraction.runChecked img blank xs ys

def world (img : Array String) : World := { inert with call := fun n args s => do
    match n,args with
    | "Alphabet::scalar_intervals",[mode] =>
      ScalarIntervals.invoke img s (← decodeMode mode)
    | "std::slice::<impl [Interval]>::to_vec",[r] =>
      let .node "[]" xs ← readRef s r | none
      return (← cloneIntervals img xs,s)
    | "<Vec<Interval> as Clone>::clone",[r] =>
      let .node "slice" xs ← readRef s r | none
      return (← cloneIntervals img xs,s)
    | "CharSet::from_u32_intervals",[v] =>
      let (out,.released) ← AlphabetUniverse.normalize img blank v | none
      return (out,s)
    | "CharSet::singleton",[.char c] => return (← ConstructorWorld.runSingleton img c,s)
    | "CharSet::subtract",[l,r] => return (← subtractService img s l r,s)
    | "@drop",[.ref ..,.node "CharSet" [.node "slice" _]] => return (.node "()" [],s)
    | _,_ => none }

def anyGate (img : Array String) :=
  anyCheck img && ScalarIntervals.check img && Leaves.Id.intervalClone.capture.check img &&
  AlphabetUniverse.check img && singletonCheck img && intervalNewCheck img && Subtraction.check img

def charsetCloneGate (img : Array String) := cloneCheck img && Leaves.Id.intervalClone.capture.check img

def runAny (img : Array String) (mode : Alphabet) (newlines : Bool) : Option (Val × Val) := do
  guard (anyGate img)
  let g ← anyRead
  let t ← run (world img) g 9 0 ((blank.set 1 (ScalarIntervals.tag mode)).set 2 (.bool newlines))
  return (t 0,t 9)

def runClone (img : Array String) (v : Val) : Option (Val × Val) := do
  guard (charsetCloneGate img)
  let g ← cloneRead
  let t ← run (world img) g 2 0 ((blank.set 10 v).set 1 (.ref 10 []))
  return (t 0,t 10)

theorem scalarCall {img} (gate : ScalarIntervals.check img = true) (s : Store) (mode : Alphabet) :
    (world img).call "Alphabet::scalar_intervals" [ScalarIntervals.tag mode] s =
      some (.ref (ScalarIntervals.root mode) [],s.set (ScalarIntervals.root mode) (ScalarIntervals.staticValue mode)) := by
  change (do let m ← decodeMode (ScalarIntervals.tag mode); ScalarIntervals.invoke img s m) = _
  simp [decodeMode_exact,ScalarIntervals.exact img s mode gate]

theorem vecCall {img} (gate : Leaves.Id.intervalClone.capture.check img = true) (s : Store)
    (r : Val) (xs : List Interval) (held : readRef s r = some (.node "[]" (xs.map CharSets.interval))) :
    (world img).call "std::slice::<impl [Interval]>::to_vec" [r] s = some (CharSets.vector xs,s) := by
  change (do
    let .node "[]" ys ← readRef s r | none
    let out ← cloneIntervals img ys
    return (out,s)) = _
  simp [held,cloneIntervals_exact gate]

theorem cloneCall {img} (gate : Leaves.Id.intervalClone.capture.check img = true) (s : Store)
    (r : Val) (xs : List Interval) (held : readRef s r = some (CharSets.vector xs)) :
    (world img).call "<Vec<Interval> as Clone>::clone" [r] s = some (CharSets.vector xs,s) := by
  change (do
    let .node "slice" ys ← readRef s r | none
    let out ← cloneIntervals img ys
    return (out,s)) = _
  simp [held,CharSets.vector,cloneIntervals_exact gate]

theorem normCall {img} (gate : AlphabetUniverse.check img = true) (s : Store) (mode : Alphabet) :
    (world img).call "CharSet::from_u32_intervals" [CharSets.vector (alphabetIntervals mode)] s =
      some (CharSets.charset (alphabetIntervals mode),s) := by
  change ((AlphabetUniverse.normalize img blank (CharSets.vector (alphabetIntervals mode))).bind
    fun pair => match pair with | (out,.released) => some (out,s) | _ => none) = _
  rw [AlphabetUniverse.normalize_exact img blank mode gate]; rfl

theorem singletonCall {img} (cap : singletonCheck img = true) (intr : intervalNewCheck img = true)
    (s : Store) (c : Char) : (world img).call "CharSet::singleton" [.char c] s =
      some (CharSets.charset (singleton (RustDebugChar.ofChar c)),s) := by
  change (do let v ← ConstructorWorld.runSingleton img c; some (v,s)) = _
  simp [ConstructorWorld.singleton_exact cap intr]

theorem subtractCall {img} (cap : Subtraction.check img = true) (s : Store)
    (l r : Val) (xs ys : List Interval)
    (heldL : readRef s l = some (CharSets.charset xs))
    (heldR : readRef s r = some (CharSets.charset ys)) (bounded : Bounded u32Max ys) :
    (world img).call "CharSet::subtract" [l,r] s =
      some (CharSets.charset (RustCharsetSubtract.subtract u32Max xs ys),s) := by
  change (do let v ← subtractService img s l r; return (v,s)) = _
  simp [subtractService,heldL,heldR,decodeCharset_exact,Subtraction.exact img blank xs ys cap bounded]

theorem dropCall (img : Array String) (s : Store) (base : Nat) (path : List Nat) (xs : List Val) :
    (world img).call "@drop" [.ref base path,.node "CharSet" [.node "slice" xs]] s = some (.node "()" [],s) := rfl

theorem clone_exact {img} (gate : charsetCloneGate img = true) (xs : List Interval) :
    runClone img (CharSets.charset xs) = some (CharSets.charset xs,CharSets.charset xs) := by
  obtain ⟨cap,dep⟩ := Bool.and_eq_true_iff.mp gate
  let f := (blank.set 10 (CharSets.charset xs)).set 1 (.ref 10 [])
  let g := f.set 3 (.ref 10 [0])
  have copied := cloneCall dep g (.ref 10 [0]) xs (by
    simp [g,f,readRef,sub,Store.set,CharSets.charset])
  have ran : Within (world img) cloneCode 2 0 f
      (fun t => t 0 = CharSets.charset xs ∧ t 10 = CharSets.charset xs) := by
    refine Within.back (next := 1) (t := g.set 2 (CharSets.vector xs)) rfl (by decide) ?_ ?_
    · change ((world img).call "<Vec<Interval> as Clone>::clone" [.ref 10 [0]] g).bind
        (fun (v,t) => some (1,t.set 2 v)) = some (1,g.set 2 (CharSets.vector xs))
      rw [copied]; rfl
    · exact Within.done rfl rfl rfl (by simp [f,g,Store.set,CharSets.charset])
  obtain ⟨t,⟨out,owner⟩,ran⟩ := ran
  unfold runClone
  rw [gate,cloneLowered cap]
  simp [guard,ran,f,out,owner]

def anyOut (mode : Alphabet) (newlines : Bool) : Val :=
  CharSets.charset (RustCharsetAlphabet.dotIntervals mode newlines)

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,dropArgs,finishDrop,dropCall,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem newlineBound : Bounded u32Max (singleton (RustDebugChar.ofChar '\n')) := by
  simp [Bounded,u32Max,RustCharsetPrimitives.singleton,RustDebugChar.ofChar]

theorem any_exact {img} (gate : anyGate img = true) (mode : Alphabet) (newlines : Bool) :
    runAny img mode newlines = some (anyOut mode newlines,.released) := by
  simp only [anyGate,Bool.and_eq_true] at gate
  obtain ⟨⟨⟨⟨⟨⟨cap,scalar⟩,clone⟩,norm⟩,sing⟩,intr⟩,subtract⟩ := gate
  let f := (blank.set 1 (ScalarIntervals.tag mode)).set 2 (.bool newlines)
  let g := (f.set (ScalarIntervals.root mode) (ScalarIntervals.staticValue mode)).set 5 (.ref (ScalarIntervals.root mode) [])
  let h := g.set 4 (CharSets.vector (alphabetIntervals mode))
  let before := h.set 3 (CharSets.charset (alphabetIntervals mode))
  have vec := vecCall clone g (.ref (ScalarIntervals.root mode) []) (alphabetIntervals mode) (by
    cases mode <;> simp [g,readRef,sub,Store.set,ScalarIntervals.root,ScalarIntervals.staticValue])
  have ran : Within (world img) anyCode 9 0 f (fun t => t 0 = anyOut mode newlines ∧ t 9 = .released) := by
    go [scalarCall scalar,f]
    change Within _ _ _ _ g _
    refine Within.back rfl (by decide) (by
      simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,Store.set,g,vec]
      <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_
    change Within _ _ _ _ h _
    go [normCall norm,h]
    change Within _ _ _ _ before _
    have root2 : 2 ≠ ScalarIntervals.root mode := by cases mode <;> decide
    have root9 : 9 ≠ ScalarIntervals.root mode := by cases mode <;> decide
    cases newlines
    · go [before,h,g,f,root2]
      go [singletonCall sing intr]
      let v := (before.set 7 (.ref 3 [])).set 9 (CharSets.charset (singleton (RustDebugChar.ofChar '\n')))
      let u := v.set 8 (.ref 9 [])
      have called := subtractCall subtract u (.ref 3 []) (.ref 9 []) (alphabetIntervals mode)
        (singleton (RustDebugChar.ofChar '\n'))
        (by simp [u,v,before,readRef,sub,Store.set]) (by simp [u,v,readRef,sub,Store.set]) newlineBound
      let result := CharSets.charset (RustCharsetSubtract.subtract u32Max (alphabetIntervals mode)
        (singleton (RustDebugChar.ofChar '\n')))
      change Within _ _ _ _ v _
      refine Within.back (next := 6) (t := u.set 6 result) rfl (by decide) ?_ ?_
      · change ((world img).call "CharSet::subtract" [.ref 3 [],.ref 9 []] u).bind
          (fun (v,t) => some (6,t.set 6 v)) = some (6,u.set 6 result)
        rw [called]; rfl
      go [CharSets.charset,CharSets.vector]
      go [CharSets.charset,CharSets.vector]
      refine Within.done rfl rfl rfl ?_
      simp [anyOut,RustCharsetAlphabet.dotIntervals,RustCharsetAlphabet.complement,
        RustCharsetAlphabet.newline,RustDebugChar.ofChar,Store.set,result]
    · go [before,h,g,f,root2]
      refine Within.done rfl rfl rfl ?_
      simp [anyOut,RustCharsetAlphabet.dotIntervals,before,h,g,f,Store.set,root9,blank]
  obtain ⟨t,⟨out,dropped⟩,ran⟩ := ran
  have admitted : anyGate img = true := by simp [anyGate,cap,scalar,clone,norm,sing,intr,subtract]
  unfold runAny
  rw [admitted,anyLowered cap]
  simp [guard,ran,f,out,dropped]

end RegexRel.OneReader.EscapeLiteral.Adjacent
