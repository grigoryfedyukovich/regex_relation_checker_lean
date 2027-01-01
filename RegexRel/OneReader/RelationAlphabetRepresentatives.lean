import RegexRel.OneReader.RelationAlphabetCallbackExact

/-! Execute the actual six-block representative_chars wrapper. Iterator
adapters preserve the live boundary vector and closure until collect runs the
checked first-party filter. Rust char::from_u32 supplies scalar conversion only. -/
namespace RegexRel.OneReader.RelationAlphabet
open RelationAlphabetCapture RustIntervals
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def fromU32Name := "char::methods::<impl char>::from_u32"
def fromU32Token : Val := .node "Fn" [.str fromU32Name]
def charVector (xs : List Char) : Val := .node "Vec" (xs.map .char)

def collectChecked (img : Array String) (labels : List (List Interval)) : List Nat → Option (List Char)
  | [] => some []
  | n::rest => do
    if scalar : IsScalar n then
      let c := RustDebugChar.toChar ⟨n,scalar⟩
      let .bool keep ← invokeOuter img labels c | none
      let tail ← collectChecked img labels rest
      return if keep then c::tail else tail
    else collectChecked img labels rest

def representativeWorld (img : Array String) (address : Nat) : World :=
  let base := world img address
  { base with
    const := fun name => if name = fromU32Name then some fromU32Token else base.const name
    call := fun name args s => do
      match name,args with
      | "alphabet_boundaries::<T>",[a] =>
        let labels ← readLabels (← readPlain s a)
        let (v,.released) ← invokeBoundaries img address labels | none
        return (v,s)
      | "<Vec<u32> as IntoIterator>::into_iter",[.node "Vec" xs] =>
        return (.node "IterU32" xs,s)
      | "<std::vec::IntoIter<u32> as Iterator>::filter_map::<char, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>",
          [.node "IterU32" xs,.node "Fn" [.str token]] =>
        guard (token == fromU32Name)
        return (.node "FilterMapChar" xs,s)
      | "<FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}> as Iterator>::filter::<{closure@src/charset.rs:316:17: 316:21}>",
          [.node "FilterMapChar" xs,.node tag [p]] =>
        guard (tag == setsClosure)
        return (.node "FilterChar" [.node "FilterMapChar" xs,p],s)
      | "<Filter<FilterMap<std::vec::IntoIter<u32>, fn(u32) -> std::option::Option<char> {char::methods::<impl char>::from_u32}>, {closure@src/charset.rs:316:17: 316:21}> as Iterator>::collect::<Vec<char>>",
          [.node "FilterChar" [.node "FilterMapChar" xs,p]] =>
        let labels ← readLabels (← readPlain s p)
        let ns ← readNats xs
        let cs ← collectChecked img labels ns
        return (charVector cs,s)
      | _,_ => none }

def representativeGate (img : Array String) : Bool :=
  representativesBody.check img && boundaryGate img && callbackGate img

def invokeRepresentatives (img : Array String) (address : Nat) (labels : List (List Interval)) : Option Val :=
  if representativeGate img then representativesBody.invoke img (representativeWorld img address) (entry labels)
  else none

def modelChars (labels : List (List Interval)) : List Nat → List Char
  | [] => []
  | n::rest => if scalar : IsScalar n then
      if labels.any (fun xs => containsRaw xs n) then RustDebugChar.toChar ⟨n,scalar⟩ :: modelChars labels rest
      else modelChars labels rest
    else modelChars labels rest

theorem collect_exact {img : Array String} (filterOk : filterBody.check img = true)
    (innerOk : containsBody.check img = true) (containsOk : CharSets.checkContains img = true)
    (labels : List (List Interval)) (fit : ∀ xs ∈ labels, xs.length < 2^64) (ns : List Nat) :
    collectChecked img labels ns = some (modelChars labels ns) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    by_cases scalar : IsScalar n
    · have checked := outer_exact filterOk innerOk containsOk labels (RustDebugChar.toChar ⟨n,scalar⟩) fit
      simp only [RustDebugChar.toChar_toNat] at checked
      by_cases keep : labels.any (fun xs => containsRaw xs n) <;>
        simp [collectChecked,modelChars,scalar,checked,ih,keep]
    · simpa [collectChecked,modelChars,scalar] using ih

theorem modelChars_values (labels : List (List Interval)) (ns : List Nat) :
    (modelChars labels ns).map Char.toNat = ns.filter fun n =>
      decide (IsScalar n) && labels.any (fun xs => containsRaw xs n) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    by_cases scalar : IsScalar n
    · by_cases keep : labels.any (fun xs => containsRaw xs n) <;> simp [modelChars,scalar,keep,ih]
    · simpa [modelChars,scalar] using ih

end RegexRel.OneReader.RelationAlphabet
