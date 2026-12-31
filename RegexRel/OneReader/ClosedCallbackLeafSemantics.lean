import RegexRel.OneReader.ClosedCallbackSchedules
import RegexRel.OneReader.EscapeLiteralConstructors

namespace RegexRel.OneReader.ClosedCallbacks
open EscapeLiteral.ConstructorWorld (sortKey sortKey_exact sortValues normalizeCalls)
open RustCharsetNormalize (lexOrder)
set_option maxRecDepth 18000

theorem Protocol.answer_request (invoke : Nat → Invoke) (context : Nat) (name : String)
    (args : List Val) (s : Store) (resume : Val → Store → Protocol) :
    (Protocol.request context name args s resume).answer invoke =
      (invoke context name args s).bind (fun (v,t) => (resume v t).answer invoke) := by
  cases h : invoke context name args s with
  | none => simp [Protocol.answer, Protocol.run, h]
  | some pair =>
    rcases pair with ⟨v,t⟩
    cases h' : (resume v t).run invoke <;> simp [Protocol.answer, Protocol.run, h, h']

theorem sortKeys_answer (invoke : Nat → Invoke) (id root : Nat) (path : List Nat) (closure : Val)
    (s : Store) (index : Nat) (xs : List Interval) (acc : List ((Nat × Nat) × Val))
    (child : ∀ i v, xs[i]? = some v →
      invoke id intervalKeyName [closure,.ref root (path ++ [index+i])] s =
        some (.node "" [.nat v.lo,.nat v.hi],s)) :
    (sortKeys id root path closure index (xs.map CharSets.interval) acc s).answer invoke =
      let keyed := acc.reverse ++ xs.map (fun v => ((v.lo,v.hi),CharSets.interval v))
      let sorted := (keyed.mergeSort (fun a b => keyLE a.1 b.1)).map Prod.snd
      (writeRef s (.ref root path) (.node "slice" sorted)).map (unitVal,·) := by
  induction xs generalizing index acc with
  | nil =>
    simp only [List.map_nil, List.append_nil, sortKeys]
    generalize h : writeRef s (.ref root path)
      (.node "slice" ((acc.reverse.mergeSort fun a b => keyLE a.1 b.1).map Prod.snd)) = updated
    cases updated <;> rfl
  | cons value xs ih =>
    have first := child 0 value rfl
    simp only [Nat.add_zero] at first
    have later (j : Nat) (v : Interval) (inside : xs[j]? = some v) :
        invoke id intervalKeyName [closure,.ref root (path ++ [index+1+j])] s =
          some (.node "" [.nat v.lo,.nat v.hi],s) := by
      have step := child (j+1) v (by simpa using inside)
      simpa only [Nat.add_assoc, Nat.add_comm j 1] using step
    simp [List.map_cons, sortKeys, Protocol.answer_request, first,
      ih (index+1) (((value.lo,value.hi),CharSets.interval value)::acc) later,
      List.reverse_cons, List.append_assoc]

theorem oldSort_values (s : Store) (xs : List Interval) :
    sortValues s (xs.map CharSets.interval) =
      some (((xs.map (fun i => ((i.lo,i.hi),CharSets.interval i))).mergeSort
        (fun a b => keyLE a.1 b.1)).map Prod.snd) := by
  have keys : (xs.map CharSets.interval).mapM (fun value => (sortKey s value).map (·,value)) =
      some (xs.map (fun i => (i,CharSets.interval i))) := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [List.mapM_cons,sortKey_exact,ih]
  unfold sortValues
  rw [keys]
  let f (p : Interval × Val) := ((p.1.lo,p.1.hi),p.2)
  have commutes := List.map_mergeSort (f := f) (r := fun a b => lexOrder a.1 b.1)
    (s := fun a b => keyLE a.1 b.1) (l := xs.map (fun i => (i,CharSets.interval i)))
    (fun _ _ _ _ => rfl)
  change some (List.map Prod.snd ((List.map (fun i => (i, CharSets.interval i)) xs).mergeSort
    fun a b => lexOrder a.1 b.1)) = _
  rw [← show List.map f (List.map (fun i => (i, CharSets.interval i)) xs) =
      List.map (fun v => ((v.lo,v.hi), CharSets.interval v)) xs by simp [f, List.map_map],
    ← commutes, List.map_map]
  rfl

theorem sortProgram_world (invoke : Nat → Invoke) (id root : Nat) (s : Store) (xs : List Interval)
    (held : s root = CharSets.vector xs)
    (child : ∀ i v, xs[i]? = some v →
      invoke id intervalKeyName [.node "SortKey" [],.ref root [i]] s =
        some (.node "" [.nat v.lo,.nat v.hi],s)) :
    (sortProgram id [.ref root [],.node "SortKey" []] s).answer invoke =
      normalizeCalls sortName [.ref root [],.node "SortKey" []] s := by
  have readable : readRef s (.ref root []) = some (CharSets.vector xs) := by
    simp [readRef,sub,held]
  simp only [sortProgram,readable,CharSets.vector]
  have results := sortKeys_answer invoke id root [] (.node "SortKey" []) s 0 xs [] (by simpa using child)
  rw [results]
  simp [normalizeCalls,sortName,held,CharSets.vector,oldSort_values, writeRef,put,
    unitVal,EscapeLiteral.ConstructorWorld.unit,Bind.bind]

theorem cloneWalk_value (invoke : Nat → Invoke) (id root : Nat) (path : List Nat) (s : Store)
    (index : Nat) (xs : List Val) (acc : List Val)
    (child : ∀ i v, xs[i]? = some v →
      invoke id intervalCloneName [.ref root (path ++ [index+i])] s = some (v,s)) :
    (cloneWalk id root path index xs.length acc s).answer invoke =
      some (.node "slice" (acc.reverse ++ xs),s) := by
  induction xs generalizing index acc with
  | nil => simp [cloneWalk, Protocol.answer, Protocol.run]
  | cons value xs ih =>
    have first := child 0 value rfl
    simp only [Nat.add_zero] at first
    have later (j : Nat) (v : Val) (inside : xs[j]? = some v) :
        invoke id intervalCloneName [.ref root (path ++ [index+1+j])] s = some (v,s) := by
      have step := child (j+1) v (by simpa using inside)
      simpa only [Nat.add_assoc, Nat.add_comm j 1] using step
    simp [cloneWalk, Protocol.answer_request, first, ih (index+1) (value::acc) later,
      List.reverse_cons, List.append_assoc]

theorem cloneProgram_value (invoke : Nat → Invoke) (id root : Nat) (path : List Nat) (s : Store)
    (xs : List Val) (held : readRef s (.ref root path) = some (.node "slice" xs))
    (child : ∀ i v, xs[i]? = some v → invoke id intervalCloneName [.ref root (path ++ [i])] s = some (v,s)) :
    (cloneProgram id [.ref root path] s).answer invoke = some (.node "slice" xs,s) := by
  simp only [cloneProgram, held]
  simpa using cloneWalk_value invoke id root path s 0 xs [] (by simpa using child)

end RegexRel.OneReader.ClosedCallbacks
