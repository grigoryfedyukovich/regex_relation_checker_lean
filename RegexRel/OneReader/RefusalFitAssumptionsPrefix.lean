import RegexRel.OneReader.RefusalFitConfig
import RegexRel.OneReader.ReportAssumptionsFacts

/-! Assumptions formatter on its live Config borrow. The allocation model
owns a single private Box root and the formatter's checked child supplies
the alphabet's Debug spelling. -/
namespace RegexRel.OneReader.RefusalFit

open ReportAssumptions ReportAssumptionsCapture
open MatchJSON (Settings)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

def assumptionBox (c : Settings) : Val :=
  .node "MaybeUninit" [.released,.node "ManuallyDrop" [.node "[]" (texts c)]]

def dropAssumption (s : Store) (journal : Bool) (c : Settings) : Store :=
  if journal then s.set 91 (.node "Drop" [.ref 8 [],.str (alphabetText c)]) else s

/-- Actual E3 operations plus the two established formatter wrapper laws.
The address is arbitrary at the library interface and must satisfy the
captured Box alignment and nonnull assertions. -/
structure AssumptionOps (w : World) (c : Settings) (owner : Nat) (rest : List Val)
    (address : Nat) (journal : Bool) : Prop where
  align : w.const (layoutName boxType "ALIGN") = some (.nat 8)
  size : w.const (layoutName boxType "SIZE") = some (.nat 144)
  alloc : ∀ s, s slot = .released →
    w.call "Box::<[std::string::String; 6]>::new_uninit" [] s = some (boxVal address,s.set slot backing)
  own : ∀ s, w.call "<str as ToOwned>::to_owned" [.str fixedText] s = some (.str fixedText,s)
  debugArg : ∀ s, s owner = reportConfig c rest →
    w.call "core::fmt::rt::Argument::<'_>::new_debug::<Alphabet>" [.ref owner [0]] s =
      some (argumentVal "DebugAlphabet" (.ref owner [0]),s)
  capArg : ∀ s, s owner = reportConfig c rest →
    w.call "core::fmt::rt::Argument::<'_>::new_display::<usize>" [.ref owner [1]] s =
      some (argumentVal "DisplayUsize" (.ref owner [1]),s)
  timeoutArg : ∀ s, s owner = reportConfig c rest →
    w.call "core::fmt::rt::Argument::<'_>::new_display::<u64>" [.ref owner [2]] s =
      some (argumentVal "DisplayU64" (.ref owner [2]),s)
  repeatArg : ∀ s, s owner = reportConfig c rest →
    w.call "core::fmt::rt::Argument::<'_>::new_display::<usize>" [.ref owner [3]] s =
      some (argumentVal "DisplayUsize" (.ref owner [3]),s)
  dotsArg : ∀ s, s owner = reportConfig c rest →
    w.call "core::fmt::rt::Argument::<'_>::new_display::<bool>" [.ref owner [4]] s =
      some (argumentVal "DisplayBool" (.ref owner [4]),s)
  templateCall : ∀ name bytes root kind ref pre post s,
    template name bytes = some (pre,post,kind) →
    s root = .node "[]" [argumentVal kind ref] →
    w.call name [.str bytes,.ref root []] s = some (formatArgs pre post kind ref,s)
  formatAlphabet : ∀ s, s owner = reportConfig c rest →
    w.call "format" [formatArgs "alphabet mode is " "" "DebugAlphabet" (.ref owner [0])] s =
      some (.str (alphabetText c),s)
  formatCap : ∀ s, s owner = reportConfig c rest →
    w.call "format" [formatArgs "NFA and product-state limit is " "" "DisplayUsize" (.ref owner [1])] s =
      some ((texts c)[2]'(by simp [texts]),s)
  formatTimeout : ∀ s, s owner = reportConfig c rest →
    w.call "format" [formatArgs "timeout is " " ms" "DisplayU64" (.ref owner [2])] s =
      some ((texts c)[3]'(by simp [texts]),s)
  formatRepeat : ∀ s, s owner = reportConfig c rest →
    w.call "format" [formatArgs "max_repeat is " "" "DisplayUsize" (.ref owner [3])] s =
      some ((texts c)[4]'(by simp [texts]),s)
  formatDots : ∀ s, s owner = reportConfig c rest →
    w.call "format" [formatArgs "dot_matches_newline is " "" "DisplayBool" (.ref owner [4])] s =
      some ((texts c)[5]'(by simp [texts]),s)
  used : ∀ s t, w.call "must_use::<std::string::String>" [.str t] s = some (.str t,s)
  asStr : ∀ s, s 8 = .str (alphabetText c) →
    w.call "<std::string::String as Deref>::deref" [.ref 8 []] s = some (.str (alphabetText c),s)
  lower : ∀ s, w.call "std::str::<impl str>::to_lowercase" [.str (alphabetText c)] s =
    some (.str ((alphabetText c).toLower),s)
  finish : ∀ s, s slot = assumptionBox c →
    w.call "std::boxed::box_assume_init_into_vec_unsafe::<std::string::String, 6>" [boxVal address] s =
      some (.node "slice" (texts c),s.set slot .released)
  drop : ∀ s, s 8 = .str (alphabetText c) →
    w.call "@drop" [.ref 8 [],.str (alphabetText c)] s =
      some (.node "()" [],dropAssumption s journal c)

def putFields (s : Store) (entries : List (Nat × Val)) :=
  entries.foldl (fun t (i,v) => t.set i v) s

def placedGroup (s : Store) (refSlot tuple extra arg array bytes link fmt res must : Nat)
    (raw : Val) (kind pre post template : String) (answer : Val) : Store :=
  let argVal := argumentVal kind raw
  putFields s [(refSlot,raw),(tuple,.node "," [raw]),(extra,raw),(arg,argVal),
    (array,.node "[]" [argVal]),(bytes,.str template),(link,.ref array []),
    (fmt,formatArgs pre post kind raw),(res,answer),(must,answer)]

def beforeAssumptionCast (s : Store) (c : Settings) (owner address : Nat) : Store :=
  let t := putFields s [(slot,backing),(2,boxVal address),(4,.str fixedText),(3,.str fixedText)]
  let u := placedGroup t 12 11 53 14 13 15 16 10 9 8 (.ref owner [0]) "DebugAlphabet"
    "alphabet mode is " "" "b\"\\x11alphabet mode is \\xc0\\x00" (.str (alphabetText c))
  let v := putFields u [(7,.ref 8 []),(6,.str (alphabetText c)),(5,.str ((alphabetText c).toLower))]
  let w := placedGroup v 21 20 54 23 22 24 25 19 18 17 (.ref owner [1]) "DisplayUsize"
    "NFA and product-state limit is " "" "b\"\\x1fNFA and product-state limit is \\xc0\\x00" ((texts c)[2]'(by simp [texts]))
  let x := placedGroup w 30 29 55 32 31 33 34 28 27 26 (.ref owner [2]) "DisplayU64"
    "timeout is " " ms" "b\"\\x0btimeout is \\xc0\\x03 ms\\x00" ((texts c)[3]'(by simp [texts]))
  let y := placedGroup x 39 38 56 41 40 42 43 37 36 35 (.ref owner [3]) "DisplayUsize"
    "max_repeat is " "" "b\"\\x0emax_repeat is \\xc0\\x00" ((texts c)[4]'(by simp [texts]))
  let z := placedGroup y 48 47 57 50 49 51 52 46 45 44 (.ref owner [4]) "DisplayBool"
    "dot_matches_newline is " "" "b\"\\x17dot_matches_newline is \\xc0\\x00" ((texts c)[5]'(by simp [texts]))
  z

theorem assumption_prefix {w : World} {c : Settings} {owner address : Nat}
    {rest : List Val} {journal : Bool} (ops : AssumptionOps w c owner rest address journal)
    (s : Store) (extra : Nat) (arg : s 1 = .ref owner [])
    (held : s owner = reportConfig c rest) (unset : s slot = .released) (outside : 91 < owner)
    : run w assumptionsCode (extra+24) 0 s =
        run w assumptionsCode extra 24 (beforeAssumptionCast s c owner address) := by
  obtain ⟨al,si,alloc,copy,dbg,cap,time,reps,dots,tmpl,fmt1,fmt2,fmt3,fmt4,fmt5,use,deref,lower,finish,drop⟩ := ops
  have allocateThis := alloc s unset
  have locs (i : Nat) (low : i ≤ 91) : owner ≠ i := by omega
  have readOwner (t : Store) (i : Nat) (v : Val) (bound : i ≤ 91) :
      t.set i v owner = t owner := store_other t (locs i bound) v
  have tm1 : template "Arguments::<'_>::new::<20, 1>" "b\"\\x11alphabet mode is \\xc0\\x00" =
    some ("alphabet mode is ","","DebugAlphabet") := rfl
  have tm2 : template "Arguments::<'_>::new::<34, 1>" "b\"\\x1fNFA and product-state limit is \\xc0\\x00" =
    some ("NFA and product-state limit is ","","DisplayUsize") := rfl
  have tm3 : template "Arguments::<'_>::new::<18, 1>" "b\"\\x0btimeout is \\xc0\\x03 ms\\x00" =
    some ("timeout is "," ms","DisplayU64") := rfl
  have tm4 : template "Arguments::<'_>::new::<17, 1>" "b\"\\x0emax_repeat is \\xc0\\x00" =
    some ("max_repeat is ","","DisplayUsize") := rfl
  have tm5 : template "Arguments::<'_>::new::<26, 1>" "b\"\\x17dot_matches_newline is \\xc0\\x00" =
    some ("dot_matches_newline is ","","DisplayBool") := rfl
  have template1 := fun t => tmpl _ _ 13 _ (.ref owner [0]) _ _ t tm1
  have template2 := fun t => tmpl _ _ 22 _ (.ref owner [1]) _ _ t tm2
  have template3 := fun t => tmpl _ _ 31 _ (.ref owner [2]) _ _ t tm3
  have template4 := fun t => tmpl _ _ 40 _ (.ref owner [3]) _ _ t tm4
  have template5 := fun t => tmpl _ _ 49 _ (.ref owner [4]) _ _ t tm5
  have a2 : (texts c)[2]'(by simp [texts]) = .str (String.ofList ("NFA and product-state limit is ".toList ++
      (String.ofList (MatchJSON.dec c.cap)).toList ++ "".toList)) := rfl
  have a3 : (texts c)[3]'(by simp [texts]) = .str (String.ofList ("timeout is ".toList ++
      (String.ofList (MatchJSON.dec c.timeout)).toList ++ " ms".toList)) := rfl
  have a4 : (texts c)[4]'(by simp [texts]) = .str (String.ofList ("max_repeat is ".toList ++
      (String.ofList (MatchJSON.dec c.repeatBound)).toList ++ "".toList)) := rfl
  have a5 : (texts c)[5]'(by simp [texts]) = .str (String.ofList ("dot_matches_newline is ".toList ++
      (toString c.dotNewline).toList ++ "".toList)) := rfl
  rw [a2] at fmt2
  rw [a3] at fmt3
  rw [a4] at fmt4
  rw [a5] at fmt5
  simp only [fixedText,boxVal,slot,backing,boxType] at allocateThis copy
  simp only [formatArgs,argumentVal] at template1 template2 template3 template4 template5 fmt1 fmt2 fmt3 fmt4 fmt5
  iterate 24
    refusalStep [assumptionsCode,Cast.eval,layoutAlignment,layoutSize,boxVal,wordBinary,
      binaryValue,binary,compareUnsigned,unaryValue,locs,readOwner,held,arg,unset,
      allocateThis,copy,dbg,cap,time,reps,dots,template1,template2,template3,template4,template5,
      fmt1,fmt2,fmt3,fmt4,fmt5,use,deref,lower,slot,backing,boxType,argumentVal,formatArgs,assumptionBox,
      fixedText,
      a2,a3,a4,a5,texts]
    try
      first
      | rw [dbg]
      | rw [cap]
      | rw [time]
      | rw [reps]
      | rw [dots]
      | rw [template1]
      | rw [template2]
      | rw [template3]
      | rw [template4]
      | rw [template5]
      | rw [fmt1]
      | rw [fmt2]
      | rw [fmt3]
      | rw [fmt4]
      | rw [fmt5]
      | rw [deref]
      · simp only [Option.bind_some]
      · simp [Store.set,locs,readOwner,held,argumentVal,formatArgs,slot,assumptionBox,texts,fixedText]
  simp [beforeAssumptionCast,placedGroup,putFields,boxVal,slot,backing,boxType,argumentVal,formatArgs,
    fixedText,a2,a3,a4,a5]

end RegexRel.OneReader.RefusalFit
