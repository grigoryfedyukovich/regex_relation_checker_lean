import RegexRel.OneReader.RelocateBuilderFrame
import RegexRel.OneReader.BuilderRecRepeatWorld

/-! The construction libraries act on resolved places. A vector update and
each iterator cursor change commute with relocating the referenced cell and
field path. These lemmas use the operation's actual read and write. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory
open BuilderLeaves (unit vec)
open BuilderRec (iterVal)
open BuilderRecRepeat (range)
open Decimal (readRef bound)
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {ρ : Map} {s S t : Store}

theorem read_builder_ref {v V x : Val} (related : Rel ρ s S) (same : Same ρ v V)
    (got : readRef s v = some x) :
    ∃ X, readRef S V = some X ∧ Same ρ x X := by
  cases same <;> try contradiction
  case ref p pair => exact related.sub pair got

theorem Same.slice {xs : List Val} {V : Val} (same : Same ρ (.node "slice" xs) V) :
    ∃ ys, V = .node "slice" ys ∧ SameL ρ xs ys := by
  cases same with
  | node _ relation => exact ⟨_,rfl,relation⟩

theorem SameL.append {xs ys as bs : List Val} (first : SameL ρ xs ys) (last : SameL ρ as bs) :
    SameL ρ (xs++as) (ys++bs) := by
  induction xs generalizing ys with
  | nil => cases first; exact last
  | cons x xs ih =>
    cases first with
    | cons h t => exact .cons h (ih t)

theorem builder_push_moves {a A x X v : Val} (fit : ρ.Fit)
    (related : Rel ρ s S) (receiver : Same ρ a A) (item : Same ρ x X)
    (ran : BuilderLeaves.pushVec s a x = some (v,t)) :
    ∃ V T, BuilderLeaves.pushVec S A X = some (V,T) ∧
      Same ρ v V ∧ Rel ρ t T ∧ Kept ρ S T := by
  cases receiver <;> try contradiction
  case ref p old new b pair =>
    simp only [BuilderLeaves.pushVec,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨seen,read,done⟩ := ran
    split at done
    · rename_i xs
      simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at done
      obtain ⟨_,cnt,out,storeEq,rfl,rfl⟩ := done
      have count : xs.length+1 < bound := by by_contra bad; simp [guard,bad] at cnt
      obtain ⟨Y,there,holds⟩ := related.sub pair read
      obtain ⟨ys,rfl,parts⟩ := holds.slice
      have data : Same ρ (vec (xs++[x])) (vec (ys++[X])) :=
        .node _ (parts.append (.cons item .nil))
      obtain ⟨modified,write',rel,kept⟩ := related.put fit pair data storeEq
      exact ⟨unit,S.set new modified,by simp [BuilderLeaves.pushVec,there,← parts.length,write',guard,count],
        .node _ .nil,rel,kept⟩
    · contradiction

theorem builder_index_moves {a A v : Val} {i : Nat}
    (related : Rel ρ s S) (receiver : Same ρ a A)
    (ran : BuilderLeaves.indexMut s a i = some (v,t)) :
    ∃ V T, BuilderLeaves.indexMut S A i = some (V,T) ∧
      Same ρ v V ∧ Rel ρ t T ∧ Kept ρ S T := by
  cases receiver <;> try contradiction
  case ref p old new b pair =>
    simp only [BuilderLeaves.indexMut,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨seen,read,done⟩ := ran
    split at done
    · rename_i xs
      simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at done
      obtain ⟨_,cnt,_,at_,rfl,rfl⟩ := done
      have count : i < bound := by by_contra bad; simp [guard,bad] at cnt
      obtain ⟨Y,there,holds⟩ := related.sub pair read
      obtain ⟨ys,rfl,parts⟩ := holds.slice
      obtain ⟨y,at',_⟩ := parts.get at_
      exact ⟨.ref new ((b++p)++[i]),S,by simp [BuilderLeaves.indexMut,there,guard,count,at'],
        by simpa [List.append_assoc] using Same.ref (p++[i]) pair,related,Kept.refl related⟩
    · contradiction

def builderLen (v : Val) (s : Store) : Option (Val × Store) := do
  let .node "slice" xs ← readRef s v | none
  guard (xs.length < bound)
  return (.nat xs.length,s)

theorem builder_len_moves {a A v : Val} (related : Rel ρ s S) (receiver : Same ρ a A)
    (ran : builderLen a s = some (v,t)) :
    ∃ V T, builderLen A S = some (V,T) ∧ Same ρ v V ∧ Rel ρ t T ∧ Kept ρ S T := by
  simp only [builderLen,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
  obtain ⟨seen,read,done⟩ := ran
  split at done
  · rename_i xs
    simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at done
    obtain ⟨_,cnt,rfl,rfl⟩ := done
    have count : xs.length < bound := by by_contra bad; simp [guard,bad] at cnt
    obtain ⟨Y,there,holds⟩ := read_builder_ref related receiver read
    obtain ⟨ys,rfl,parts⟩ := holds.slice
    exact ⟨.nat xs.length,S,by simp [builderLen,there,← parts.length,guard,count],
      .nat _,related,Kept.refl related⟩
  · contradiction

def sliceReceiver (isIter : Bool) (v : Val) (s : Store) : Option (Val × Store) := do
  let .node "slice" _ ← readRef s v | none
  return (if isIter then iterVal v 0 else v,s)

theorem builder_slice_receiver_moves {a A v : Val} {isIter : Bool}
    (related : Rel ρ s S) (receiver : Same ρ a A)
    (ran : sliceReceiver isIter a s = some (v,t)) :
    ∃ V T, sliceReceiver isIter A S = some (V,T) ∧ Same ρ v V ∧ Rel ρ t T ∧ Kept ρ S T := by
  simp only [sliceReceiver,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
  obtain ⟨seen,read,done⟩ := ran
  split at done
  · obtain ⟨rfl,rfl⟩ := done
    obtain ⟨Y,there,holds⟩ := read_builder_ref related receiver read
    obtain ⟨ys,rfl,parts⟩ := holds.slice
    cases isIter
    · exact ⟨A,S,by simp [sliceReceiver,there],receiver,related,Kept.refl related⟩
    · exact ⟨iterVal A 0,S,by simp [sliceReceiver,there],.node _ (.cons receiver (.cons (.nat _) .nil)),
        related,Kept.refl related⟩
  · contradiction


def exprNext (a : Val) (s : Store) : Option (Val × Store) := do
  let .ref root path := a | none
  let .node "Iter" [.ref r p,.nat j] ← readRef s a | none
  let .node "slice" values ← sub (s r) p | none
  if j < values.length then
    let updated ← put (iterVal (.ref r p) (j+1)) (s root) path
    return (.node "Some" [.ref r (p++[j])],s.set root updated)
  else return (.node "None" [],s)

theorem expr_next_moves {a A out : Val} (fit : ρ.Fit) (rel : Rel ρ s S) (same : Same ρ a A)
    (ran : exprNext a s = some (out,t)) :
    ∃ V T, exprNext A S = some (V,T) ∧ Same ρ out V ∧ Rel ρ t T ∧ Kept ρ S T := by
  cases same <;> try contradiction
  case ref aPath old new base owner =>
    simp only [exprNext,readRef,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨v,found,ran⟩ := ran
    split at ran
    · rename_i r p j
      simp only [Option.bind_eq_some_iff] at ran
      obtain ⟨xs,read,ran⟩ := ran
      split at ran
      · rename_i values
        obtain ⟨iter,iterSeen,iterSame⟩ := rel.sub owner found
        cases iterSame with
        | node label fields =>
          obtain _ | ⟨source,_ | ⟨cursor,tail⟩⟩ := fields
          cases cursor
          cases tail
          cases source with
          | ref p paired =>
            rename_i rootLive pref
            obtain ⟨live,readLive,shape⟩ := rel.sub paired read
            obtain ⟨list,rfl,fields⟩ := shape.slice
            by_cases more : j < values.length
            · simp only [more,↓reduceIte,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
              obtain ⟨next,written,rfl,rfl⟩ := ran
              have moveIter : Same ρ (iterVal (.ref r p) (j+1)) (iterVal (.ref rootLive (pref++p)) (j+1)) :=
                .node _ (.cons (.ref p paired) (.cons (.nat _) .nil))
              obtain ⟨updated,writeOk,post,keep⟩ := rel.put fit owner moveIter written
              have result : Same ρ (.node "Some" [.ref r (p++[j])])
                  (.node "Some" [.ref rootLive ((pref++p)++[j])]) :=
                .node _ (.cons (by simpa [List.append_assoc] using Same.ref (p++[j]) paired) .nil)
              exact ⟨_,_,by simp [exprNext,readRef,iterSeen,readLive,← fields.length,more,writeOk],result,post,keep⟩
            · simp only [more,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at ran
              obtain ⟨rfl,rfl⟩ := ran
              exact ⟨_,S,by simp [exprNext,readRef,iterSeen,readLive,← fields.length,more],.node _ .nil,rel,Kept.refl rel⟩
      · contradiction
    · contradiction

def rangeNext (a : Val) (s : Store) : Option (Val × Store) := do
  let .ref root path := a | none
  let .node "Range" [.nat a,.nat b] ← sub (s root) path | none
  guard (a < bound ∧ b < bound)
  if a < b then
    let next ← put (range (a+1) b) (s root) path
    return (.node "Some" [.nat a],s.set root next)
  else return (.node "None" [],s)

theorem range_next_moves {a A out : Val} (fit : ρ.Fit) (rel : Rel ρ s S) (same : Same ρ a A)
    (ran : rangeNext a s = some (out,t)) :
    ∃ V T, rangeNext A S = some (V,T) ∧ Same ρ out V ∧ Rel ρ t T ∧ Kept ρ S T := by
  cases same <;> try contradiction
  case ref path old new base owner =>
    simp only [rangeNext,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨v,found,ran⟩ := ran
    split at ran
    · rename_i a b
      simp only [Option.bind_eq_some_iff] at ran
      obtain ⟨_,valid,ran⟩ := ran
      have small : a < bound ∧ b < bound := by by_contra bad; simp [guard,bad] at valid
      obtain ⟨live,there,relation⟩ := rel.sub owner found
      cases relation with
      | node label fields =>
        obtain _ | ⟨begin,_ | ⟨ending,tail⟩⟩ := fields
        cases begin
        cases ending
        cases tail
        by_cases more : a < b
        · simp only [more,↓reduceIte,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ran
          obtain ⟨next,wrote,rfl,rfl⟩ := ran
          have val : Plain (range (a+1) b) := fun _ => .node _ (.cons (.nat _) (.cons (.nat _) .nil))
          obtain ⟨updated,writeOk,post,keep⟩ := rel.put fit owner (val ρ) wrote
          exact ⟨_,_,by simp [rangeNext,there,guard,small,more,writeOk],.node _ (.cons (.nat _) .nil),post,keep⟩
        · simp only [more,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at ran
          obtain ⟨rfl,rfl⟩ := ran
          exact ⟨_,S,by simp [rangeNext,there,guard,small,more],.node _ .nil,rel,Kept.refl rel⟩
    · contradiction

end RegexRel.OneReader.Relocate
