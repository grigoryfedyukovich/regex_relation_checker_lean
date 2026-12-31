import RegexRel.OneReader.ClosedCallbacks

namespace RegexRel.OneReader.ClosedCallbacks
open ValueMemory (CallbackRequest)
set_option linter.unusedSimpArgs false

theorem cloneWalk_exact (invoke : Nat → Invoke) (id root : Nat) (path : List Nat) (s : Store)
    (copied : Nat → Val)
    (child : ∀ i, invoke id intervalCloneName [.ref root (path ++ [i])] s = some (copied i,s))
    (index count : Nat) (acc : List Val) :
    (cloneWalk id root path index count acc s).run invoke =
      some (.node "slice" (acc.reverse ++ (List.range' index count).map copied),s,
        (List.range' index count).map (fun i => ⟨id,intervalCloneName,[.ref root (path ++ [i])],s,copied i,s⟩)) := by
  induction count generalizing index acc with
  | zero => simp [cloneWalk, Protocol.run]
  | succ n ih =>
    simp [cloneWalk, Protocol.run, child, ih, List.range'_succ, List.reverse_cons, List.append_assoc]

/-- The exact key returned by each checked callback determines the stable
sort of the original entries. No callback runs on the already sorted result. -/
theorem sortKeys_exact (invoke : Nat → Invoke) (id root : Nat) (path : List Nat) (closure : Val)
    (s : Store) (key : Nat → Nat × Nat)
    (child : ∀ i, invoke id intervalKeyName [closure,.ref root (path ++ [i])] s =
      some (.node "" [.nat (key i).1,.nat (key i).2],s))
    (index : Nat) (values : List Val) (acc : List ((Nat × Nat) × Val)) :
    (sortKeys id root path closure index values acc s).run invoke =
      let keyed := acc.reverse ++ (values.zipIdx index).map (fun (v,i) => (key i,v))
      let sorted := (keyed.mergeSort (fun a b => keyLE a.1 b.1)).map Prod.snd
      (writeRef s (.ref root path) (.node "slice" sorted)).map (fun t => (unitVal,t,
        (List.range' index values.length).map (fun i => ⟨id,intervalKeyName,
          [closure,.ref root (path ++ [i])],s,.node "" [.nat (key i).1,.nat (key i).2],s⟩))) := by
  induction values generalizing index acc with
  | nil =>
    simp only [sortKeys, List.zipIdx_nil, List.map_nil, List.append_nil, List.length_nil, List.range'_zero]
    cases updated : writeRef s (.ref root path)
        (.node "slice" ((acc.reverse.mergeSort (fun a b => keyLE a.1 b.1)).map Prod.snd)) <;>
      simp [updated, Protocol.ofResult, Protocol.run]
  | cons value values ih =>
    simp only [sortKeys, Protocol.run, child, Bind.bind, Option.bind_some, Prod.eta, ih, List.zipIdx_cons, List.map_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, List.range'_succ]
    cases updated : writeRef s (.ref root path)
        (.node "slice" (((acc.reverse ++
          (key index,value) :: (values.zipIdx (index+1)).map (fun (v,i) => (key i,v))).mergeSort
            (fun a b => keyLE a.1 b.1)).map Prod.snd)) <;>
      simp [updated, Bind.bind]

def markAnswer (i : Nat) (b : Bool) : Val := if b then someVal (.nat i) else noneVal

theorem closureMarks_exact (invoke : Nat → Invoke) (id : Nat) (s : Store)
    (child : ∀ i b, invoke id markClosureName [.nat i,.bool b] s = some (markAnswer i b,s))
    (index : Nat) (marks : List Bool) (acc : List Val) :
    (closureMarks id index (marks.map Val.bool) acc s).run invoke =
      some (.node "slice" (acc.reverse ++ ((marks.zipIdx index).filterMap
        (fun (b,i) => if b then some (.nat i) else none))),s,
        (marks.zipIdx index).map (fun (b,i) => ⟨id,markClosureName,[.nat i,.bool b],s,markAnswer i b,s⟩)) := by
  induction marks generalizing index acc with
  | nil => simp [closureMarks, Protocol.run]
  | cons b tail ih =>
    cases b <;> simp [closureMarks, Protocol.run, child, markAnswer, someVal, noneVal, ih,
      List.reverse_cons, List.append_assoc, List.zipIdx_cons]

/-- The normalized HashSet lookup invokes each comparator on the live
key and the candidate in table order. Insertion happens at the end of an
unsuccessful pass. A successful comparator avoids later requests. -/
theorem hashCompare_answer (invoke : Nat → Invoke) (id : Nat) (equal : String)
    (ref key : Val) (table : List Val) (s : Store) (hasKey : Val → Bool)
    (child : ∀ v, invoke id equal [key,v] s = some (.bool (hasKey v),s)) (candidates : List Val) :
    (hashCompare id equal ref key table candidates s).answer invoke =
      if candidates.any hasKey then some (.bool false,s)
      else (writeRef s ref (.node "HashSet" (table ++ [key]))).map (.bool true,·) := by
  induction candidates with
  | nil =>
    cases kept : writeRef s ref (.node "HashSet" (table ++ [key])) <;>
      simp [hashCompare, Protocol.ofResult, Protocol.run, Protocol.answer, kept]
  | cons v rest ih =>
    cases h : hasKey v with
    | false =>
      simp [hashCompare, Protocol.answer, Protocol.run, child, h, List.any_cons, Bind.bind] at ih ⊢
      cases pulled : (hashCompare id equal ref key table rest s).run invoke <;> simpa [pulled] using ih
    | true => simp [hashCompare, Protocol.answer, Protocol.run, child, h]

end RegexRel.OneReader.ClosedCallbacks
