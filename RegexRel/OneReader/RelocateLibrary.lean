import RegexRel.OneReader.RelocateParser

/-! The parser's own library table answers the same way after renaming, so the
`Library` premise holds for every evaluator that uses this table. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedStack
open ParserGroup (service fixed executeLeaf executeReadLeaf readRef putRef option optionRead allocation ty)
set_option maxRecDepth 30000

/-! ### The six leaf functions -/
theorem span_leaf (a b : Val) : executeLeaf fixed.span [a,b] = some (.node "Span" [a,b]) := rfl
theorem expr_leaf (a b : Val) : executeLeaf fixed.expr [a,b] = some (.node "Expr" [a,b]) := rfl
theorem offset_leaf (a b : Val) : executeLeaf fixed.offsetEnd [a,b] = sub b [0] := by
  cases h : sub b [0] <;> simp [executeLeaf,fixed,ParserGroup.code54090,run,assignAll,Rhs.eval,Arg.eval,
    load,locate,walk,store,put,Store.set,h,ParserGroup.fresh]
theorem alt_leaf (s : Store) (v : Val) :
    executeReadLeaf fixed.altEnd s v = (readRef s v).bind (sub · [1,1]) := by
  cases h : readRef s v with
  | none => simp [executeReadLeaf,h]
  | some x => cases g : sub x [1,1] <;> simp [executeReadLeaf,h,fixed,ParserGroup.code54401,run,assignAll,
      Rhs.eval,Arg.eval,load,locate,walk,store,put,Store.set,sub,g]
theorem concat_leaf (s : Store) (v : Val) :
    executeReadLeaf fixed.concatEnd s v = (readRef s v).bind (sub · [1,1]) := by
  cases h : readRef s v with
  | none => simp [executeReadLeaf,h]
  | some x => cases g : sub x [1,1] <;> simp [executeReadLeaf,h,fixed,ParserGroup.code54647,run,assignAll,
      Rhs.eval,Arg.eval,load,locate,walk,store,put,Store.set,sub,g]

variable {ρ : Map} {s S t : Store}

theorem read_moves (h : Rel ρ s S) {v V x : Val} (same : Same ρ v V) (got : readRef s v = some x) :
    ∃ X, readRef S V = some X ∧ Same ρ x X := by
  cases same <;> simp only [readRef,reduceCtorEq] at got ⊢
  exact h.sub ‹_› got

theorem write_moves (fit : ρ.Fit) (h : Rel ρ s S) {r R v V : Val} (at_ : Same ρ r R) (new : Same ρ v V)
    (got : putRef s r v = some t) : ∃ T, putRef S R V = some T ∧ Rel ρ t T ∧ Kept ρ S T := by
  cases at_ <;> simp only [putRef,Bind.bind,reduceCtorEq] at got
  simp only [Option.bind_eq_some_iff,pure,Option.some.injEq] at got
  obtain ⟨y,wrote,rfl⟩ := got
  obtain ⟨Y,done,good,kept⟩ := h.put fit ‹_› new wrote
  exact ⟨_,by simp [putRef,done],good,kept⟩

theorem SameL.append {a A b B : List Val} (x : SameL ρ a A) (y : SameL ρ b B) : SameL ρ (a++b) (A++B) := by
  induction a generalizing A with
  | nil => cases x; exact y
  | cons v vs ih => cases x with | cons head tail => exact .cons head (ih tail)
theorem SameL.take {a A : List Val} (x : SameL ρ a A) (n : Nat) : SameL ρ (a.take n) (A.take n) := by
  induction a generalizing A n with
  | nil => cases x; simpa using SameL.nil
  | cons v vs ih =>
    cases x with
    | cons head tail =>
      cases n with
      | zero => exact .nil
      | succ n => exact .cons head (ih tail n)
theorem SameL.none {a A : List Val} (x : SameL ρ a A) {i : Nat} (got : a[i]? = none) : A[i]? = none := by
  rw [List.getElem?_eq_none_iff] at got ⊢; rw [← x.length]; exact got
theorem option_moves {v V : Option Val} (h : (v = none ∧ V = none) ∨ ∃ x X, v = some x ∧ V = some X ∧ Same ρ x X) :
    Same ρ (option v) (option V) := by
  rcases h with ⟨rfl,rfl⟩|⟨x,X,rfl,rfl,h⟩
  · exact .node _ .nil
  · exact .node _ (.cons h .nil)

theorem slice_moves (h : Rel ρ s S) {r R : Val} (at_ : Same ρ r R) {xs : List Val}
    (got : readRef s r = some (.node "slice" xs)) :
    ∃ XS, readRef S R = some (.node "slice" XS) ∧ SameL ρ xs XS := by
  obtain ⟨X,seen,same⟩ := read_moves h at_ got
  cases same with
  | node _ fields => exact ⟨_,seen,fields⟩

theorem last_moves {xs XS : List Val} (same : SameL ρ xs XS) :
    (xs.getLast? = none ∧ XS.getLast? = none) ∨ ∃ x X, xs.getLast? = some x ∧ XS.getLast? = some X ∧ Same ρ x X := by
  simp only [List.getLast?_eq_getElem?]
  rw [← same.length]
  cases got : xs[xs.length-1]? with
  | none => exact Or.inl ⟨rfl,same.none got⟩
  | some x => obtain ⟨X,seen,good⟩ := same.get got; exact Or.inr ⟨x,X,rfl,seen,good⟩

theorem map_moves (h : Rel ρ s S) {code : List Code} {v V x : Val}
    (leaf : ∀ s v, executeReadLeaf code s v = (readRef s v).bind (sub · [1,1]))
    (same : Same ρ v V) (got : optionRead code s v = some x) :
    ∃ X, optionRead code S V = some X ∧ Same ρ x X := by
  unfold optionRead at got
  split at got
  · cases got; cases same with | node _ fields => cases fields; exact ⟨_,rfl,.node _ .nil⟩
  · rename_i y
    cases same with
    | node _ fields =>
      cases fields with
      | cons head tail =>
        cases tail
        simp only [leaf,Option.map_eq_some_iff,Option.bind_eq_some_iff] at got
        obtain ⟨z,⟨w,read,at_⟩,rfl⟩ := got
        obtain ⟨W,seen,good⟩ := read_moves h head read
        obtain ⟨Z,found,last⟩ := good.sub at_
        exact ⟨_,by simp [optionRead,leaf,seen,found]; rfl,.node _ (.cons last .nil)⟩
  · cases got

/-- Every entry of the parser's library table is stable under renaming. -/
theorem service_moves {name : String} {args VS : List Val} {v : Val} (fit : ρ.Fit) (h : Rel ρ s S)
    (scratch : ρ allocation allocation [])
    (same : SameL ρ args VS) (got : service fixed {} name args s = some (v,t)) :
    ∃ V T, service fixed {} name VS S = some (V,T) ∧ Same ρ v V ∧ Rel ρ t T ∧ Kept ρ S T := by
  have stay := Kept.refl h
  have unit_ : Same ρ ParserGroup.unit ParserGroup.unit := .node _ .nil
  have own : ∀ {q b}, ρ allocation q b → q = allocation ∧ b = [] := fun pair => by
    obtain ⟨x,y⟩ := fit.one pair scratch; exact ⟨x,y⟩
  unfold service at got
  split at got <;> try simp only [Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at got
  case h_1 =>
    obtain ⟨x,ran,rfl,rfl⟩ := got
    rw [span_leaf] at ran; cases ran
    obtain _ | ⟨a,_ | ⟨b,_⟩⟩ := same; rename_i last; cases last
    exact ⟨_,S,rfl,.node _ (.cons a (.cons b .nil)),h,stay⟩
  case h_2 =>
    obtain ⟨x,ran,rfl,rfl⟩ := got
    rw [expr_leaf] at ran; cases ran
    obtain _ | ⟨a,_ | ⟨b,_⟩⟩ := same; rename_i last; cases last
    exact ⟨_,S,rfl,.node _ (.cons a (.cons b .nil)),h,stay⟩
  case h_3 | h_4 =>
    obtain ⟨x,read,got⟩ := got
    split at got
    · simp only [Option.some.injEq,Prod.mk.injEq] at got; obtain ⟨rfl,rfl⟩ := got
      obtain _ | ⟨a,_⟩ := same; rename_i last; cases last
      obtain ⟨XS,seen,_⟩ := slice_moves h a read
      cases a with
      | ref _ pair => exact ⟨_,S,by simp [service,seen],.ref _ pair,h,stay⟩
    · cases got
  case h_5 =>
    obtain ⟨x,read,got⟩ := got
    split at got
    · simp only [Option.some.injEq,Prod.mk.injEq] at got; obtain ⟨rfl,rfl⟩ := got
      rename_i i _ xs
      obtain _ | ⟨a,_ | ⟨n,_⟩⟩ := same; rename_i last; cases last; cases n
      obtain ⟨XS,seen,fields⟩ := slice_moves h a read
      cases a with
      | ref _ pair =>
        refine ⟨_,S,by simp only [service,seen,Bind.bind,Option.bind_some,pure]; rfl,?_,h,stay⟩
        apply option_moves
        cases at_ : xs[i]? with
        | none => exact Or.inl ⟨rfl,by rw [fields.none at_]; rfl⟩
        | some x =>
          obtain ⟨X,found,_⟩ := fields.get at_
          exact Or.inr ⟨_,_,rfl,by rw [found]; rfl,by rw [List.append_assoc]; exact .ref _ pair⟩
    · cases got
  case h_6 =>
    obtain ⟨rfl,rfl⟩ := got
    obtain _ | ⟨a,_⟩ := same; rename_i last; cases last
    cases a with | node _ f => cases f; exact ⟨_,S,rfl,.node _ .nil,h,stay⟩
  case h_7 =>
    obtain ⟨x,read,rfl,rfl⟩ := got
    obtain _ | ⟨a,_⟩ := same; rename_i last; cases last
    cases a with
    | node _ f =>
      obtain _ | ⟨b,_⟩ := f; rename_i last; cases last
      obtain ⟨X,seen,good⟩ := read_moves h b read
      exact ⟨_,S,by simp [service,seen]; rfl,.node _ (.cons good .nil),h,stay⟩
  case h_8 =>
    obtain ⟨x,read,got⟩ := got
    obtain _ | ⟨a,_⟩ := same; rename_i last; cases last
    obtain ⟨X,seen,good⟩ := read_moves h a read
    split at got
    · simp only [Option.some.injEq,Prod.mk.injEq] at got; obtain ⟨rfl,rfl⟩ := got
      cases good with
      | node _ f => obtain _ | ⟨b,_⟩ := f; rename_i last; cases last; exact ⟨_,S,by simp [service,seen],.bool _,h,stay⟩
    · simp only [Option.some.injEq,Prod.mk.injEq] at got; obtain ⟨rfl,rfl⟩ := got
      cases good with
      | node _ f => cases f; exact ⟨_,S,by simp [service,seen],.bool _,h,stay⟩
    · cases got
  case h_9 =>
    obtain _ | ⟨a,_ | ⟨z,_⟩⟩ := same; rename_i last; cases last
    cases z with
    | node _ f =>
      cases f
      split at got
      · simp only [Option.some.injEq,Prod.mk.injEq] at got; obtain ⟨rfl,rfl⟩ := got
        cases a with | node _ f => cases f; exact ⟨_,S,rfl,.node _ .nil,h,stay⟩
      · simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,offset_leaf] at got
        obtain ⟨x,at_,rfl,rfl⟩ := got
        cases a with
        | node _ f =>
          obtain _ | ⟨b,_⟩ := f; rename_i last; cases last
          obtain ⟨X,seen,good⟩ := b.sub at_
          exact ⟨_,S,by simp [service,offset_leaf,seen]; rfl,.node _ (.cons good .nil),h,stay⟩
      · cases got
  case h_10 =>
    obtain ⟨rfl,rfl⟩ := got
    obtain _ | ⟨a,_⟩ := same; rename_i last; cases last; cases a
    exact ⟨_,S,rfl,.nat _,h,stay⟩
  case h_11 =>
    obtain ⟨rfl,rfl⟩ := got
    obtain _ | ⟨a,_ | ⟨b,_⟩⟩ := same; rename_i last; cases last
    cases a with | node _ f => cases f; exact ⟨_,S,rfl,b,h,stay⟩
  case h_12 | h_29 | h_30 =>
    obtain ⟨rfl,rfl⟩ := got
    obtain _ | ⟨a,_ | ⟨b,_⟩⟩ := same; rename_i last; cases last
    cases a with
    | node _ f => obtain _ | ⟨c,_⟩ := f; rename_i last; cases last; exact ⟨_,S,rfl,c,h,stay⟩
  case h_13 =>
    obtain ⟨rfl,rfl⟩ := got
    obtain _ | ⟨a,_ | ⟨b,_⟩⟩ := same; rename_i last; cases last
    cases b
    cases a with
    | node _ f => obtain _ | ⟨c,_⟩ := f; rename_i last; cases last; exact ⟨_,S,rfl,.node _ (.cons c .nil),h,stay⟩
  case h_14 | h_15 | h_18 =>
    obtain ⟨rfl,rfl⟩ := got
    obtain _ | ⟨a,_⟩ := same; rename_i last; cases last
    cases a with
    | node _ f => obtain _ | ⟨c,_⟩ := f; rename_i last; cases last; exact ⟨_,S,rfl,.node _ (.cons c .nil),h,stay⟩
  case h_16 | h_17 =>
    obtain ⟨rfl,rfl⟩ := got
    obtain _ | ⟨a,_⟩ := same; rename_i last; cases last
    cases a with
    | node _ f =>
      obtain _ | ⟨c,_⟩ := f; rename_i last; cases last
      exact ⟨_,S,rfl,.node _ (.cons (.node _ (.cons c .nil)) .nil),h,stay⟩
  case h_19 =>
    obtain ⟨rfl,rfl⟩ := got
    obtain _ | ⟨a,_⟩ := same; rename_i last; cases last; cases a
    exact ⟨_,S,rfl,.nat _,h,stay⟩
  case h_20 =>
    cases same
    split at got
    · rename_i empty
      simp only [Option.some.injEq,Prod.mk.injEq] at got; obtain ⟨rfl,rfl⟩ := got
      obtain ⟨V,seen,good⟩ := h _ _ _ scratch
      rw [empty] at good; cases good
      simp only [sub,Option.some.injEq] at seen
      have fill : ∀ x : Val, x = .node "MaybeUninit" [.released,.node "ManuallyDrop" [.node "[]" [.released]]] → Same ρ x x := by
        rintro _ rfl
        exact .node _ (.cons .released (.cons (.node _ (.cons (.node _ (.cons .released .nil)) .nil)) .nil))
      obtain ⟨Y,done,rel,kept⟩ := h.put fit scratch (p := []) (fill _ rfl) rfl
      simp only [List.append_nil,put,Option.some.injEq] at done
      subst done
      exact ⟨_,_,by simp only [service,seen]; rfl,.node _ (.cons (by simpa using Same.box ty 8 [] scratch) .nil),rel,kept⟩
    · cases got
  case h_21 =>
    obtain ⟨_,ok,x,read,got⟩ := got
    simp only [guard] at ok
    split at ok
    · rename_i shape
      split at got
      · simp only [Option.some.injEq,Prod.mk.injEq] at got; obtain ⟨rfl,rfl⟩ := got
        obtain _ | ⟨a,_⟩ := same; rename_i last; cases last
        cases a with
        | node _ f =>
          obtain _ | ⟨c,_⟩ := f; rename_i last; cases last
          cases c with
          | box _ _ _ pair =>
            have shape' := shape
            simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at shape'
            obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := shape'
            obtain ⟨rfl,rfl⟩ := own pair
            obtain ⟨X,seen,good⟩ := h.sub pair read
            obtain ⟨Y,done,rel,kept⟩ := h.put fit scratch (p := []) (.released) rfl
            simp only [List.append_nil,put,Option.some.injEq] at done
            subst done
            cases good with
            | node _ f =>
              obtain _ | ⟨c,_⟩ := f; rename_i last; cases last
              cases c with
              | node _ f =>
                obtain _ | ⟨a,_ | ⟨b,_⟩⟩ := f; rename_i last; cases last
                simp only [List.nil_append] at seen
                exact ⟨_,_,by simp [service,seen],.node _ (.cons (.node _ (.cons a (.cons b .nil))) .nil),rel,kept⟩
      · cases got
    · cases ok
  case h_22 =>
    obtain ⟨rfl,rfl⟩ := got; cases same
    exact ⟨_,S,rfl,.node _ .nil,h,stay⟩
  case h_23 =>
    obtain ⟨x,read,got⟩ := got
    split at got
    · simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at got
      obtain ⟨u,wrote,rfl,rfl⟩ := got
      obtain _ | ⟨a,_ | ⟨b,_⟩⟩ := same; rename_i last; cases last
      obtain ⟨XS,seen,fields⟩ := slice_moves h a read
      obtain ⟨T,done,rel,kept⟩ := write_moves fit h a (.node "slice" (fields.append (.cons b .nil))) wrote
      cases b with
      | node _ f =>
        obtain _ | ⟨c,_ | ⟨d,_⟩⟩ := f; rename_i last; cases last
        exact ⟨_,T,by simp [service,seen,done],unit_,rel,kept⟩
    · cases got
  case h_24 =>
    obtain ⟨x,read,got⟩ := got
    split at got
    · simp only [Option.some.injEq,Prod.mk.injEq] at got; obtain ⟨rfl,rfl⟩ := got
      obtain _ | ⟨a,_⟩ := same; rename_i last; cases last
      obtain ⟨XS,seen,fields⟩ := slice_moves h a read
      exact ⟨_,S,by simp only [service,seen,Bind.bind,Option.bind_some,pure]; rfl,by rw [fields.length]; exact .nat _,h,stay⟩
    · cases got
  case h_25 =>
    obtain ⟨x,read,got⟩ := got
    split at got
    · simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at got
      obtain ⟨u,wrote,rfl,rfl⟩ := got
      obtain _ | ⟨a,_⟩ := same; rename_i last; cases last
      obtain ⟨XS,seen,fields⟩ := slice_moves h a read
      obtain ⟨T,done,rel,kept⟩ := write_moves fit h a (.node "slice" (fields.take _)) wrote
      rw [fields.length] at done
      exact ⟨_,T,by simp only [service,seen,done,Bind.bind,Option.bind_some,pure],option_moves (last_moves fields),rel,kept⟩
    · cases got
  case h_26 =>
    obtain ⟨x,read,got⟩ := got
    split at got
    · simp only [Option.some.injEq,Prod.mk.injEq] at got; obtain ⟨rfl,rfl⟩ := got
      obtain _ | ⟨a,_⟩ := same; rename_i last; cases last
      obtain ⟨XS,seen,fields⟩ := slice_moves h a read
      cases a with
      | ref _ pair =>
        refine ⟨_,S,by simp only [service,seen,Bind.bind,Option.bind_some,pure]; rfl,?_,h,stay⟩
        apply option_moves
        rcases last_moves fields with ⟨a,b⟩|⟨_,_,a,b,_⟩
        · exact Or.inl ⟨by rw [a]; rfl,by rw [b]; rfl⟩
        · exact Or.inr ⟨_,_,by rw [a]; rfl,by rw [b]; rfl,by rw [fields.length,List.append_assoc]; exact .ref _ pair⟩
    · cases got
  case h_27 =>
    obtain ⟨x,read,rfl,rfl⟩ := got
    obtain _ | ⟨a,_ | ⟨z,_⟩⟩ := same; rename_i last; cases last
    cases z with
    | node _ f =>
      cases f
      obtain ⟨X,seen,good⟩ := map_moves h alt_leaf a read
      exact ⟨X,S,by simp only [service,seen,Bind.bind,Option.bind_some,pure],good,h,stay⟩
  case h_28 =>
    obtain ⟨x,read,rfl,rfl⟩ := got
    obtain _ | ⟨a,_ | ⟨z,_⟩⟩ := same; rename_i last; cases last
    cases z with
    | node _ f =>
      cases f
      obtain ⟨X,seen,good⟩ := map_moves h concat_leaf a read
      exact ⟨X,S,by simp only [service,seen,Bind.bind,Option.bind_some,pure],good,h,stay⟩
  case h_31 =>
    obtain ⟨x,read,got⟩ := got
    obtain _ | ⟨a,_ | ⟨b,_⟩⟩ := same; rename_i last; cases last
    obtain ⟨X,seen,good⟩ := read_moves h a read
    split at got
    · simp only [Option.some.injEq,Prod.mk.injEq] at got; obtain ⟨rfl,rfl⟩ := got
      cases good with | node _ f => exact ⟨_,S,by simp [service,seen],unit_,h,stay⟩
    · simp only [Option.some.injEq,Prod.mk.injEq] at got; obtain ⟨rfl,rfl⟩ := got
      cases good with
      | node _ f =>
        obtain _ | ⟨c,_ | ⟨d,_⟩⟩ := f; rename_i last; cases last
        exact ⟨_,S,by simp [service,seen],unit_,h,stay⟩
    · simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at got
      obtain ⟨_,ok,rfl,rfl⟩ := got
      simp only [guard] at ok
      split at ok
      · rename_i shape
        cases good with
        | node _ f =>
          obtain _ | ⟨c,_⟩ := f; rename_i last; cases last
          cases c with
          | box _ _ _ pair =>
            have shape' := shape
            simp only [Bool.and_eq_true,beq_iff_eq] at shape'
            obtain ⟨rfl,rfl⟩ := shape'
            obtain ⟨rfl,rfl⟩ := own pair
            obtain ⟨Y,done,rel,kept⟩ := h.put fit scratch (p := []) (.released) rfl
            simp only [List.append_nil,put,Option.some.injEq] at done
            subst done
            exact ⟨_,_,by simp [service,seen],unit_,rel,kept⟩
      · cases ok
    · cases got
  case h_32 => cases got

/-- The parser's library table meets the `Library` premise in every world that
uses it, at every frame position. -/
theorem service_library {invoke : Invoke} {W : World} {k : Nat} (room : 200 < k)
    (same : ∀ name args s, ParserGroup.identify name = none → W.call name args s = service fixed {} name args s) :
    Library k (ParserGroup.world fixed {} invoke) W := by
  intro c at_ d way r named old VS S args rel
  have old : service fixed {} r.name r.args r.caller = some (r.result,r.returned) := by
    simpa [CallRecord.Exact,ParserGroup.world,named] using old
  rw [same _ _ _ named]
  exact service_moves (ownerMap_fit room) rel (Or.inl ⟨Or.inr rfl,rfl,rfl⟩) args old

/-- The alternation body in an evaluator that uses the parser's library table.
Only its children and its constants are left as premises. -/
theorem alt_from_children {img : Array String} {invoke : Invoke} {W : World} {k : Nat} {input : String}
    {pos stop blocks : Nat} {v : Val} (child : Carries invoke W.call) (room : 200 < k)
    (table : ∀ name args s, ParserGroup.identify name = none → W.call name args s = service fixed {} name args s)
    (ops : ∀ c at_ d way, Ops (ownerMap k c at_ d way) (ParserGroup.world fixed {} invoke) W)
    (value : solid v = true)
    (old : ParserGroup.checkedAltWithInvoke img invoke blocks (ParserGroup.Owner input pos token) =
      some (v,ParserGroup.Owner input stop token)) :
    Installed W k (fixed.main .alt) blocks input pos stop v :=
  alt_installed child room (service_library room table) ops value old

theorem concat_from_children {img : Array String} {invoke : Invoke} {W : World} {k : Nat} {input : String}
    {pos stop blocks : Nat} {v : Val} (child : Carries invoke W.call) (room : 200 < k)
    (table : ∀ name args s, ParserGroup.identify name = none → W.call name args s = service fixed {} name args s)
    (ops : ∀ c at_ d way, Ops (ownerMap k c at_ d way) (ParserGroup.world fixed {} invoke) W)
    (value : solid v = true)
    (old : ParserGroup.checkedConcatWithInvoke img invoke blocks (ParserGroup.Owner input pos token) =
      some (v,ParserGroup.Owner input stop token)) :
    Installed W k (fixed.main .concat) blocks input pos stop v :=
  concat_installed child room (service_library room table) ops value old

/-- The constants premise is met by a world with the same tags and constants. -/
theorem group_ops {invoke : Invoke} {W : World} {k : Nat} (tags : W.tagNumber = ParserGroup.tags)
    (const : W.const = ParserGroup.constants {}) :
    ∀ c at_ d way, Ops (ownerMap k c at_ d way) (ParserGroup.world fixed {} invoke) W := by
  intro c at_ d way
  refine ⟨fun n => congrFun tags n,fun name v got => ⟨v,by rw [const]; exact got,?_⟩⟩
  change ParserGroup.constants {} name = some v at got
  unfold ParserGroup.constants at got
  split at got
  · cases got; exact .nat _
  · split at got
    · cases got; exact .nat _
    · split at got
      · cases got; exact .node _ .nil
      · cases got

#print axioms service_library
#print axioms alt_from_children
#print axioms concat_from_children
#print axioms group_ops
end RegexRel.OneReader.Relocate
