import RegexRel.OneReader.BuilderRecWorld
namespace RegexRel.OneReader.BuilderRec

open BuilderBuildCapture BuilderBuildLeaf BuilderLeaves
open Decimal (readRef)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem listRead (s : Store) (tag : String) (values : List Val) (sp : Val)
    (held : s exprOwner = listKind tag values sp) :
    readRef s listRef = some (vec values) := by
  simp [readRef,listRef,held,listKind,expr,vec,sub]

theorem itemRead (s : Store) (tag : String) (values : List Val) (sp : Val)
    (held : s exprOwner = listKind tag values sp) (i : Nat) (v : Val)
    (item : values[i]? = some v) :
    readRef s (.ref exprOwner ([0,0]++[i])) = some v := by
  simp [readRef,held,listKind,expr,vec,sub,item]

theorem callDeref {img child} (s : Store) (values : List Val) (r : Val)
    (read : readRef s r = some (vec values)) :
    (recWorld img child).call "<Vec<Expr> as Deref>::deref" [r] s = some (r,s) := by
  simp [recWorld,read,vec]

theorem callIter {img child} (s : Store) (values : List Val) (r : Val)
    (read : readRef s r = some (vec values))
    (name : String) (which : name = "core::slice::<impl [Expr]>::iter" ∨
      name = "<&Vec<Expr> as IntoIterator>::into_iter") :
    (recWorld img child).call name [r] s = some (iterVal r 0,s) := by
  rcases which with rfl|rfl <;> simp [recWorld,read,vec]

theorem callIntoIter {img child} (s : Store) (r : Val) (i : Nat) :
    (recWorld img child).call "<std::slice::Iter<'_, Expr> as IntoIterator>::into_iter"
      [iterVal r i] s = some (iterVal r i,s) := rfl

theorem callNextSome {img child} (s : Store) (tag : String) (values : List Val) (sp : Val)
    (held : s exprOwner = listKind tag values sp) (slot i : Nat)
    (iter : s slot = iterVal listRef i) (before : i < values.length) :
    (recWorld img child).call "<std::slice::Iter<'_, Expr> as Iterator>::next"
      [.ref slot []] s = some (.node "Some" [.ref exprOwner ([0,0]++[i])],s.set slot (iterVal listRef (i+1))) := by
  simp [recWorld,readRef,iter,listRef,iterVal,held,listKind,expr,vec,sub,put,before]

theorem callNextNone {img child} (s : Store) (tag : String) (values : List Val) (sp : Val)
    (held : s exprOwner = listKind tag values sp) (slot i : Nat)
    (iter : s slot = iterVal listRef i) (after : values.length ≤ i) :
    (recWorld img child).call "<std::slice::Iter<'_, Expr> as Iterator>::next"
      [.ref slot []] s = some (.node "None" [],s) := by
  simp [recWorld,readRef,iter,listRef,iterVal,held,listKind,expr,vec,sub,put,not_lt.mpr after]

theorem callBuild {img child} (s : Store) (owner expr result final : Val)
    (r : Val) (held : s builderOwner = owner) (read : readRef s r = some expr)
    (run : child owner expr = some (result,final)) :
    (recWorld img child).call "nfa::Builder::build" [builderRef,r] s =
      some (result,s.set builderOwner final) := by
  simp [recWorld,builderRef,guard,read,held,run]

theorem callState {img child} (s : Store) (owner final : Val) (n : Nat)
    (held : s builderOwner = owner) (run : runState img owner = some (.nat n,final)) :
    (recWorld img child).call "nfa::Builder::state" [builderRef] s =
      some (.nat n,s.set builderOwner final) := by
  change (do guard (builderOwner = builderOwner)
             let (out,next) ← runState img (s builderOwner)
             return (out,s.set builderOwner next)) = _
  simp [guard,held,run]

theorem callEpsilon {img child} (s : Store) (owner final : Val) (src dst : Nat)
    (held : s builderOwner = owner) (run : runEpsilon img owner src dst = some final) :
    (recWorld img child).call "nfa::Builder::epsilon" [builderRef,.nat src,.nat dst] s =
      some (unit,s.set builderOwner final) := by
  change (do guard (builderOwner = builderOwner)
             let next ← runEpsilon img (s builderOwner) src dst
             return (unit,s.set builderOwner next)) = _
  simp [guard,held,run]

theorem callEmpty {img child} (s : Store) (owner result final : Val)
    (held : s builderOwner = owner) (run : runEmpty img owner = some (result,final)) :
    (recWorld img child).call "nfa::Builder::empty" [builderRef] s =
      some (result,s.set builderOwner final) := by
  change (do guard (builderOwner = builderOwner)
             let (out,next) ← runEmpty img (s builderOwner)
             return (out,s.set builderOwner next)) = _
  simp [guard,held,run]

/-- Successful local fold decomposition: the selected child and the two
epsilon writes, not a supplied overall interpreter result. -/
theorem altTail_split {img child entry exit owner x xs final}
    (h : altTail img child entry exit owner (x::xs) = some final) :
    ∃ begin last after enter leave,
      child owner x = some (fragVal begin last,after) ∧
      runEpsilon img after entry begin = some enter ∧
      runEpsilon img enter last exit = some leave ∧
      altTail img child entry exit leave xs = some final := by
  unfold altTail at h
  cases hc : child owner x with
  | none => simp [hc] at h
  | some p =>
    rw [hc] at h
    simp only [Bind.bind,Option.bind] at h
    split at h
    next p begin last after =>
      cases he : runEpsilon img after entry begin with
      | none => simp [he] at h
      | some enter =>
        cases hl : runEpsilon img enter last exit with
        | none => simp [he,hl] at h
        | some leave =>
          exact ⟨begin,last,after,enter,leave,rfl,he,hl,by simpa [he,hl] using h⟩
    next => contradiction

theorem altSpec_split {img child owner values result final}
    (h : altSpec img child owner values = some (result,final)) :
    ∃ entry exit one two,
      runState img owner = some (.nat entry,one) ∧
      runState img one = some (.nat exit,two) ∧
      altTail img child entry exit two values = some final ∧
      result = fragVal entry exit := by
  unfold altSpec at h
  cases h1 : runState img owner with
  | none => simp [h1] at h
  | some p =>
    rw [h1] at h
    simp only [Bind.bind,Option.bind] at h
    split at h
    next p entry one =>
      cases h2 : runState img one with
      | none => simp [h2] at h
      | some q =>
        rw [h2] at h
        simp only [Bind.bind,Option.bind] at h
        split at h
        next q exit two =>
          cases ht : altTail img child entry exit two values with
          | none => simp [ht] at h
          | some f =>
            simp [ht] at h
            exact ⟨entry,exit,one,two,rfl,h2,
              by simpa [h.2] using ht,h.1.symm⟩
        next => contradiction
    next => contradiction

end RegexRel.OneReader.BuilderRec
