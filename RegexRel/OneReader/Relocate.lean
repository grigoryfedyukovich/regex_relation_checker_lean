import RegexRel.OneReader.ValueCallAudit

/-! A run does not depend on where its caller's cells sit in the store.

`Map` pairs each old cell with a location of the new store, that is a cell and
a field path in it. If a body runs from store `s`, and `S` holds the paired
contents, then the same body runs from `S` with the paired result, and it
leaves everything else in `S` unchanged. Only the numbered locals of the body
must stay in place. Calls are needed only where the old run made them. One
proof covers every body, so a checked body does not have to be proved again
when an evaluator places its frame elsewhere. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory

/-- `cell` pairs cells. `tok` lets a labelled `dynRef` in the old run stand for
a new value that the body only passes along, such as the borrow of a
configuration that the old frame kept by value. No instruction can look inside
a `dynRef`, so an old run that succeeds never needed the value. -/
structure Map where
  cell : Nat → Nat → List Nat → Prop
  tok : String → Val → Prop := fun _ _ => False
instance : CoeFun Map (fun _ => Nat → Nat → List Nat → Prop) := ⟨Map.cell⟩
structure Map.Fit (ρ : Map) : Prop where
  one : ∀ {a b c p q}, ρ a b p → ρ a c q → b = c ∧ p = q
  inj : ∀ {a b c p q}, ρ a c p → ρ b c q → a = b

mutual
inductive Same (ρ : Map) : Val → Val → Prop
  | nat (n) : Same ρ (.nat n) (.nat n)
  | bool (b) : Same ρ (.bool b) (.bool b)
  | str (t) : Same ρ (.str t) (.str t)
  | int (n) : Same ρ (.int n) (.int n)
  | char (c) : Same ρ (.char c) (.char c)
  | erased (a) : Same ρ (.erasedPointer a) (.erasedPointer a)
  | released : Same ρ .released .released
  | node (t) {xs ys} : SameL ρ xs ys → Same ρ (.node t xs) (.node t ys)
  | ref (p) {r q b} : ρ r q b → Same ρ (.ref r p) (.ref q (b++p))
  | dyn (t p) {r q b} : (∀ V, ¬ ρ.tok t V) → ρ r q b → Same ρ (.dynRef t r p) (.dynRef t q (b++p))
  | token (t r p) {V} : ρ.tok t V → Same ρ (.dynRef t r p) V
  | box (t a p) {r q b} : ρ r q b → Same ρ (.boxPointer t a r p) (.boxPointer t a q (b++p))
  | raw (k a p) {r q b} : ρ r q b → Same ρ (.rawPointer k a r p) (.rawPointer k a q (b++p))
inductive SameL (ρ : Map) : List Val → List Val → Prop
  | nil : SameL ρ [] []
  | cons {x y xs ys} : Same ρ x y → SameL ρ xs ys → SameL ρ (x::xs) (y::ys)
end

/-- Paired cells hold the same value up to the renaming of references. -/
def Rel (ρ : Map) (s S : Store) : Prop := ∀ r q b, ρ r q b → ∃ V, sub (S q) b = some V ∧ Same ρ (s r) V
/-- Cells that no old cell is paired with are untouched. A paired cell changes
only at its paired field. -/
def Kept (ρ : Map) (S T : Store) : Prop :=
  ∀ q, ((∀ r b, ¬ ρ r q b) → T q = S q) ∧ ∀ r b, ρ r q b → ∃ X, put X (S q) b = some (T q)

/-! ### Field paths -/
theorem sub_append (v : Val) (a p : List Nat) : sub v (a++p) = (sub v a).bind (sub · p) := by
  induction a generalizing v with
  | nil => rfl
  | cons i a ih =>
    cases v <;> try rfl
    simp only [List.cons_append,sub]
    rename_i t xs
    cases h : xs[i]? with
    | none => simp
    | some x => simpa using ih x

theorem put_append {x v u y : Val} {a p : List Nat} (at_ : sub v a = some u) (new : put x u p = some y) :
    put x v (a++p) = put y v a := by
  induction a generalizing v with
  | nil => simp only [sub,Option.some.injEq] at at_; subst at_; simpa [put] using new
  | cons i a ih =>
    cases v <;> first | (simp [sub] at at_; done) | skip
    rename_i t xs
    simp only [sub,Option.bind_eq_some_iff] at at_
    obtain ⟨z,found,at_⟩ := at_
    simp only [List.cons_append,put,found,Bind.bind,Option.bind_some,ih at_]

theorem put_some {v u : Val} {a : List Nat} (at_ : sub v a = some u) (x : Val) :
    ∃ y, put x v a = some y ∧ sub y a = some x := by
  induction a generalizing v with
  | nil => exact ⟨x,rfl,rfl⟩
  | cons i a ih =>
    cases v <;> first | (simp [sub] at at_; done) | skip
    rename_i t xs
    simp only [sub,Option.bind_eq_some_iff] at at_
    obtain ⟨z,found,at_⟩ := at_
    obtain ⟨y,done,there⟩ := ih at_
    have inside : i < xs.length := (List.getElem?_eq_some_iff.mp found).1
    exact ⟨.node t (xs.set i y),by simp [put,found,done],by simp [sub,inside,there]⟩

theorem put_same {v u : Val} {a : List Nat} (at_ : sub v a = some u) : put u v a = some v := by
  induction a generalizing v with
  | nil => simpa [sub,put,eq_comm] using at_
  | cons i a ih =>
    cases v <;> first | (simp [sub] at at_; done) | skip
    rename_i t xs
    simp only [sub,Option.bind_eq_some_iff] at at_
    obtain ⟨z,found,at_⟩ := at_
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp found
    subst eq
    simp only [put,found,Bind.bind,Option.bind_some,ih at_,pure,List.set_getElem_self]

theorem put_put {v x y V W : Val} {a : List Nat} (one : put x v a = some V) (two : put y V a = some W) :
    put y v a = some W := by
  induction a generalizing v V W with
  | nil => simpa [put] using two
  | cons i a ih =>
    cases v <;> first | (simp [put] at one; done) | skip
    rename_i t xs
    simp only [put,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at one
    obtain ⟨z,found,Z,first_,rfl⟩ := one
    have inside : i < xs.length := (List.getElem?_eq_some_iff.mp found).1
    simp only [put,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,List.getElem?_set_self inside,
      exists_eq_left',List.set_set] at two
    obtain ⟨Y,second_,rfl⟩ := two
    simp only [put,found,Bind.bind,Option.bind_some,ih first_ second_,pure]

theorem Kept.refl {ρ : Map} {s S : Store} (h : Rel ρ s S) : Kept ρ S S := fun q =>
  ⟨fun _ => rfl,fun r b pair => by obtain ⟨V,seen,_⟩ := h r q b pair; exact ⟨V,put_same seen⟩⟩
theorem Kept.trans {ρ : Map} {S T U : Store} (a : Kept ρ S T) (b : Kept ρ T U) : Kept ρ S U := fun q =>
  ⟨fun free => ((b q).1 free).trans ((a q).1 free),fun r p pair => by
    obtain ⟨X,one⟩ := (a q).2 r p pair
    obtain ⟨Y,two⟩ := (b q).2 r p pair
    exact ⟨Y,put_put one two⟩⟩

variable {ρ : Map} {s S t : Store} {w W : World}

/-! ### Values -/
theorem SameL.get {xs ys : List Val} (h : SameL ρ xs ys) {i : Nat} {x : Val} (at_ : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ Same ρ x y := by
  induction xs generalizing ys i with
  | nil => simp at at_
  | cons a as ih =>
    cases h with
    | cons head tail =>
      cases i with
      | zero => simp at at_; subst at_; exact ⟨_,by simp,head⟩
      | succ i => simpa using ih tail (by simpa using at_)

theorem SameL.length {xs ys : List Val} (h : SameL ρ xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a as ih => cases h with | cons _ tail => simp [ih tail]

theorem SameL.set {xs ys : List Val} (h : SameL ρ xs ys) (i : Nat) {x y : Val} (v : Same ρ x y) :
    SameL ρ (xs.set i x) (ys.set i y) := by
  induction xs generalizing ys i with
  | nil => cases h; exact .nil
  | cons a as ih =>
    cases h with
    | cons head tail =>
      cases i with
      | zero => exact .cons v tail
      | succ i => exact .cons head (ih tail i)

theorem Same.sub {v V : Val} (h : Same ρ v V) {p : List Nat} {x : Val} (got : OneReader.sub v p = some x) :
    ∃ X, OneReader.sub V p = some X ∧ Same ρ x X := by
  induction p generalizing v V with
  | nil => simp [OneReader.sub] at got; subst got; exact ⟨V,by simp [OneReader.sub],h⟩
  | cons i p ih =>
    cases h with
    | node t fields =>
      simp only [OneReader.sub,Option.bind_eq_some_iff] at got ⊢
      obtain ⟨y,at_,got⟩ := got
      obtain ⟨Y,found,same⟩ := fields.get at_
      obtain ⟨X,done,good⟩ := ih same got
      exact ⟨X,⟨Y,found,done⟩,good⟩
    | _ => simp [OneReader.sub] at got

theorem Same.put {v V x X : Val} (h : Same ρ v V) (new : Same ρ x X) {p : List Nat} {y : Val}
    (got : OneReader.put x v p = some y) : ∃ Y, OneReader.put X V p = some Y ∧ Same ρ y Y := by
  induction p generalizing v V y with
  | nil => simp [OneReader.put] at got; subst got; exact ⟨X,by simp [OneReader.put],new⟩
  | cons i p ih =>
    cases h with
    | node t fields =>
      simp only [OneReader.put,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at got ⊢
      obtain ⟨old,at_,z,inner,rfl⟩ := got
      obtain ⟨Old,found,same⟩ := fields.get at_
      obtain ⟨Z,done,good⟩ := ih same inner
      exact ⟨_,⟨Old,found,Z,done,rfl⟩,.node t (fields.set i good)⟩
    | _ => simp [OneReader.put] at got

theorem Rel.sub (h : Rel ρ s S) {r q : Nat} {b p : List Nat} (pair : ρ r q b) {x : Val}
    (got : OneReader.sub (s r) p = some x) : ∃ X, OneReader.sub (S q) (b++p) = some X ∧ Same ρ x X := by
  obtain ⟨V,seen,same⟩ := h r q b pair
  obtain ⟨X,found,good⟩ := same.sub got
  exact ⟨X,by rw [sub_append,seen]; exact found,good⟩

/-- A write through a paired reference. -/
theorem Rel.put (fit : ρ.Fit) (h : Rel ρ s S) {r q : Nat} {b p : List Nat} (pair : ρ r q b) {v V y : Val}
    (new : Same ρ v V) (wrote : OneReader.put v (s r) p = some y) :
    ∃ Y, OneReader.put V (S q) (b++p) = some Y ∧ Rel ρ (s.set r y) (S.set q Y) ∧ Kept ρ S (S.set q Y) := by
  obtain ⟨Z,seen,same⟩ := h r q b pair
  obtain ⟨X,done,good⟩ := same.put new wrote
  obtain ⟨Y,whole,back⟩ := put_some seen X
  refine ⟨Y,(put_append seen done).trans whole,?_,?_⟩
  · intro a c d other
    by_cases eq : a = r
    · subst eq
      obtain ⟨rfl,rfl⟩ := fit.one pair other
      exact ⟨X,by simpa [Store.set] using back,by simpa [Store.set] using good⟩
    · have away : c ≠ q := fun e => eq (fit.inj (e ▸ other) pair)
      simpa [Store.set,eq,away] using h a c d other
  · intro c
    by_cases eq : c = q
    · subst eq
      refine ⟨fun free => absurd pair (free r b),fun a d other => ?_⟩
      have := fit.inj pair other
      subst this
      obtain ⟨_,rfl⟩ := fit.one pair other
      exact ⟨X,by simpa [Store.set] using whole⟩
    · refine ⟨fun _ => by simp [Store.set,eq],fun a d other => ?_⟩
      obtain ⟨V,found,_⟩ := h a c d other
      exact ⟨V,by simpa [Store.set,eq] using put_same found⟩

/-! ### Places -/
/-- The locals that an instruction names directly. -/
def stepFixed (ρ : Map) : Step → Prop
  | .index l => ρ l l []
  | _ => True
def Loc.Fixed (ρ : Map) (p : Loc) : Prop := ρ p.base p.base [] ∧ ∀ q ∈ p.path, stepFixed ρ q

theorem walk_moves (h : Rel ρ s S) {r q : Nat} {b : List Nat} (pair : ρ r q b) {path : List Nat} {st : Step}
    (fixed : stepFixed ρ st) {o : Nat × List Nat} (got : walk s (r,path) st = some o) :
    ∃ u c, walk S (q,b++path) st = some (u,c++o.2) ∧ ρ o.1 u c := by
  cases st with
  | field n => simp only [walk,Option.some.injEq] at got ⊢; subst got; exact ⟨q,b,by simp,pair⟩
  | deref =>
    simp only [walk] at got ⊢
    cases found : sub (s r) path with
    | none => simp [found] at got
    | some v =>
      obtain ⟨V,there,same⟩ := h.sub pair found
      rw [found] at got
      rw [there]
      cases same with
      | ref p to => simp only [Option.some.injEq] at got ⊢; subst got; exact ⟨_,_,rfl,to⟩
      | raw k a p to =>
        simp only at got ⊢
        split at got
        · rename_i ok
          simp only [Bool.and_eq_true,Option.isSome_iff_exists] at ok
          obtain ⟨good,x,target⟩ := ok
          obtain ⟨X,seen,_⟩ := h.sub to target
          simp only [Option.some.injEq] at got
          subst got
          refine ⟨_,_,?_,to⟩
          rw [ite_eq_left (by simpa [seen] using good)]
        · cases got
      | _ => cases got
  | variant tag =>
    simp only [walk] at got ⊢
    cases found : sub (s r) path with
    | none => simp [found] at got
    | some v =>
      obtain ⟨V,there,same⟩ := h.sub pair found
      rw [found] at got
      rw [there]
      cases same with
      | node t fields =>
        simp only at got ⊢
        split at got
        · simp only [Option.some.injEq] at got; subst got; rename_i eq; exact ⟨q,b,by simp [eq],pair⟩
        · cases got
      | _ => cases got
  | index l =>
    obtain ⟨word_,local_,word⟩ := h l l [] fixed
    simp only [sub,Option.some.injEq] at local_
    subst local_
    simp only [walk,Bind.bind] at got ⊢
    cases read : s l with
    | nat i =>
      rw [read] at got word
      cases there : S l with
      | nat j =>
        rw [there] at word
        cases word
        simp only [Option.bind_eq_some_iff] at got ⊢
        obtain ⟨v,found,got⟩ := got
        obtain ⟨V,seen,same⟩ := h.sub pair found
        cases same with
        | node t fields =>
          simp only at got
          split at got
          · rename_i ok
            simp only [Option.some.injEq] at got
            subst got
            exact ⟨q,b,⟨_,seen,by simp only [← fields.length]; rw [ite_eq_left ok]; simp⟩,pair⟩
          · cases got
        | _ => cases got
      | _ => rw [there] at word; cases word
    | _ => rw [read] at got; simp at got

theorem locate_moves (h : Rel ρ s S) {p : Loc} (fixed : Loc.Fixed ρ p) {o : Nat × List Nat}
    (got : locate s p = some o) : ∃ u b, locate S p = some (u,b++o.2) ∧ ρ o.1 u b := by
  obtain ⟨base,path⟩ := p
  obtain ⟨start,steps⟩ := fixed
  simp only [locate] at got ⊢
  suffices ∀ (path : List Step) (r q : Nat) (b at_ : List Nat), ρ r q b → (∀ st ∈ path, stepFixed ρ st) →
      path.foldlM (walk s) (r,at_) = some o →
      ∃ u c, path.foldlM (walk S) (q,b++at_) = some (u,c++o.2) ∧ ρ o.1 u c from
    this path base base [] [] start steps got
  intro path
  induction path with
  | nil =>
    intro r q b at_ pair _ got
    simp only [List.foldlM_nil,pure,Option.some.injEq] at got ⊢
    subst got
    exact ⟨q,b,rfl,pair⟩
  | cons st rest ih =>
    intro r q b at_ pair steps got
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at got ⊢
    obtain ⟨⟨x,y⟩,one,got⟩ := got
    obtain ⟨u,c,moved,next⟩ := walk_moves h pair (steps st (by simp)) one
    obtain ⟨z,e,done,good⟩ := ih x u c y next (fun x m => steps x (by simp [m])) got
    exact ⟨z,e,⟨(u,c++y),moved,done⟩,good⟩

theorem load_moves (h : Rel ρ s S) {p : Loc} (fixed : Loc.Fixed ρ p) {v : Val} (got : load s p = some v) :
    ∃ V, load S p = some V ∧ Same ρ v V := by
  simp only [load,Option.bind_eq_some_iff] at got ⊢
  obtain ⟨⟨r,q⟩,at_,got⟩ := got
  obtain ⟨u,b,moved,pair⟩ := locate_moves h fixed at_
  obtain ⟨V,seen,same⟩ := h.sub pair got
  exact ⟨V,⟨(u,b++q),moved,seen⟩,same⟩

theorem store_moves (fit : ρ.Fit) (h : Rel ρ s S) {p : Loc} (fixed : Loc.Fixed ρ p) {v V : Val}
    (new : Same ρ v V) (got : store s p v = some t) :
    ∃ T, store S p V = some T ∧ Rel ρ t T ∧ Kept ρ S T := by
  simp only [store,Option.bind_eq_some_iff,Option.map_eq_some_iff] at got ⊢
  obtain ⟨⟨r,q⟩,at_,y,wrote,rfl⟩ := got
  obtain ⟨u,b,moved,pair⟩ := locate_moves h fixed at_
  obtain ⟨Y,done,rel,kept⟩ := h.put fit pair new wrote
  exact ⟨_,⟨(u,b++q),moved,Y,done,rfl⟩,rel,kept⟩

/-! ### Operands and values -/
/-- The two worlds agree on tags and on paired constants. -/
structure Ops (ρ : Map) (w W : World) : Prop where
  tag : ∀ n, W.tagNumber n = w.tagNumber n
  const : ∀ c v, w.const c = some v → ∃ V, W.const c = some V ∧ Same ρ v V

theorem Ops.alignment (ops : Ops ρ w W) {ty : String} {n : Nat} (got : layoutAlignment w ty = some n) :
    layoutAlignment W ty = some n := by
  simp only [layoutAlignment,Bind.bind,Option.bind_eq_some_iff] at got ⊢
  obtain ⟨v,read,got⟩ := got
  obtain ⟨V,there,same⟩ := ops.const _ _ read
  refine ⟨V,there,?_⟩
  cases same <;> first | exact got | cases got

theorem Ops.size (ops : Ops ρ w W) {ty : String} {n : Nat} (got : layoutSize w ty = some n) :
    layoutSize W ty = some n := by
  simp only [layoutSize,Bind.bind,Option.bind_eq_some_iff] at got ⊢
  obtain ⟨v,read,got⟩ := got
  obtain ⟨V,there,same⟩ := ops.const _ _ read
  refine ⟨V,there,?_⟩
  cases same <;> first | exact got | cases got

def Arg.Fixed (ρ : Map) : Arg → Prop
  | .at p => Loc.Fixed ρ p
  | _ => True

theorem arg_moves (ops : Ops ρ w W) (h : Rel ρ s S) {a : Arg} (fixed : Arg.Fixed ρ a) {v : Val}
    (got : a.eval w s = some v) : ∃ V, a.eval W S = some V ∧ Same ρ v V := by
  cases a with
  | «at» p => exact load_moves h fixed got
  | named c => exact ops.const c v got
  | alignment ty =>
    simp only [Arg.eval,Option.map_eq_some_iff] at got ⊢
    obtain ⟨n,read,rfl⟩ := got
    exact ⟨_,⟨n,ops.alignment read,rfl⟩,.nat n⟩
  | size ty =>
    simp only [Arg.eval,Option.map_eq_some_iff] at got ⊢
    obtain ⟨n,read,rfl⟩ := got
    exact ⟨_,⟨n,ops.size read,rfl⟩,.nat n⟩
  | nat n => simp only [Arg.eval,Option.some.injEq] at got; subst got; exact ⟨_,rfl,.nat n⟩
  | bool b => simp only [Arg.eval,Option.some.injEq] at got; subst got; exact ⟨_,rfl,.bool b⟩
  | str b => simp only [Arg.eval,Option.some.injEq] at got; subst got; exact ⟨_,rfl,.str b⟩
  | unit => simp only [Arg.eval,Option.some.injEq] at got; subst got; exact ⟨_,rfl,.node _ .nil⟩
  | int n => simp only [Arg.eval,Option.some.injEq] at got; subst got; exact ⟨_,rfl,.int n⟩
  | char c => simp only [Arg.eval,Option.some.injEq] at got; subst got; exact ⟨_,rfl,.char c⟩

theorem args_move (ops : Ops ρ w W) (h : Rel ρ s S) : ∀ {xs : List Arg} {vs : List Val},
    (∀ a ∈ xs, Arg.Fixed ρ a) → xs.mapM (·.eval w s) = some vs →
    ∃ VS, xs.mapM (·.eval W S) = some VS ∧ SameL ρ vs VS
  | [], vs, _, got => by simp at got; subst got; exact ⟨[],by simp,.nil⟩
  | a :: rest, vs, fixed, got => by
    simp only [List.mapM_cons,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at got ⊢
    obtain ⟨v,one,us,more,rfl⟩ := got
    obtain ⟨V,first,same⟩ := arg_moves ops h (fixed a (by simp)) one
    obtain ⟨US,others,all⟩ := args_move ops h (fun x m => fixed x (by simp [m])) more
    exact ⟨_,⟨V,first,US,others,rfl⟩,.cons same all⟩

theorem truth_moves {v V : Val} {k : Nat} (h : Same ρ v V) (got : truth v = some k) : truth V = some k := by
  cases h <;> first | exact got | cases got

/-- Results of word operations contain no references. -/
def Plain (v : Val) : Prop := ∀ ρ : Map, Same ρ v v
theorem plain_nat (n) : Plain (.nat n) := fun _ => .nat n
theorem plain_bool (n) : Plain (.bool n) := fun _ => .bool n
theorem plain_int (n) : Plain (.int n) := fun _ => .int n
theorem plain_pair (t n b) : Plain (.node t [.nat n,.bool b]) := fun _ => .node t (.cons (.nat n) (.cons (.bool b) .nil))

theorem wordBinary_plain {n k a b v} (got : wordBinary n k a b = some v) : Plain v := by
  simp only [wordBinary] at got
  split at got
  · split at got <;> simp only [Option.some.injEq,reduceCtorEq] at got <;> subst got <;>
      first | exact plain_nat _ | exact plain_pair _ _ _
  · cases got

theorem binary_plain {n a b v} (got : binary n a b = some v) : Plain v := by
  simp only [binary] at got
  split at got <;> first
    | (simp only [Option.some.injEq] at got; subst got; first | exact plain_bool _ | exact plain_nat _)
    | exact wordBinary_plain got

theorem compareInt_plain {n a b v} (got : compareInt n a b = some v) : Plain v := by
  simp only [compareInt] at got
  split at got <;> simp only [Option.some.injEq,reduceCtorEq] at got <;> subst got <;> exact plain_bool _

theorem compareUnsigned_plain {n a b v} (got : compareUnsigned n a b = some v) : Plain v := by
  simp only [compareUnsigned] at got
  split at got
  · exact binary_plain got
  · cases got

theorem binaryValue_moves {n : String} {a b A B v : Val} (x : Same ρ a A) (y : Same ρ b B)
    (got : binaryValue n a b = some v) : ∃ V, binaryValue n A B = some V ∧ Same ρ v V := by
  cases x <;> cases y <;> simp only [binaryValue,reduceCtorEq] at got ⊢
  · exact ⟨v,got,binary_plain got ρ⟩
  · refine ⟨v,got,?_⟩
    split at got
    · simp only [Option.some.injEq] at got; subst got; exact .bool _
    · exact compareUnsigned_plain got ρ
  · exact ⟨v,got,compareInt_plain got ρ⟩
  · exact ⟨v,got,compareUnsigned_plain got ρ⟩

theorem unaryValue_moves (h : Rel ρ s S) {n : String} {a A v : Val} (x : Same ρ a A)
    (got : unaryValue s n a = some v) : ∃ V, unaryValue S n A = some V ∧ Same ρ v V := by
  cases x with
  | bool b =>
    simp only [unaryValue] at got ⊢
    split at got
    · simp only [Option.some.injEq] at got; subst got; rename_i eq; exact ⟨_,by simp [eq],.bool _⟩
    · cases got
  | ref p to =>
    simp only [unaryValue,Bind.bind] at got ⊢
    split at got
    · rename_i eq
      obtain ⟨z,found,got⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨Z,seen,same⟩ := h.sub to found
      rw [ite_eq_left eq,seen]
      cases same with
      | node t fields =>
        simp only [Option.bind_some] at got ⊢
        split at got
        · rename_i shape
          simp only [Val.node.injEq] at shape
          obtain ⟨rfl,rfl⟩ := shape
          simp only [pure,Option.some.injEq] at got
          subst got
          exact ⟨_,rfl,by rw [fields.length]; exact .nat _⟩
        · cases got
      | _ => simp at got
    · cases got
  | _ => simp [unaryValue] at got

def castFixed (ρ : Map) : Cast → Prop
  | .unsize t => ∀ V, ¬ ρ.tok t V
  | _ => True

theorem cast_moves (ops : Ops ρ w W) (h : Rel ρ s S) {k : Cast} (fixed : castFixed ρ k) {a A v : Val} (x : Same ρ a A)
    (got : k.eval w s a = some v) : ∃ V, k.eval W S A = some V ∧ Same ρ v V := by
  cases k with
  | integer width signed =>
    have same : Cast.eval W S (.integer width signed) A = some v := by
      cases x <;> first | exact got | (simp [Cast.eval] at got)
    refine ⟨v,same,?_⟩
    clear same
    cases x <;> simp only [Cast.eval,Bind.bind,Option.bind_some,Option.bind_none] at got <;>
      split at got <;> try (cases got; done)
    all_goals
      split at got <;> simp only [Option.some.injEq] at got <;> subst got <;>
        first | exact .int _ | exact .nat _
  | unsize trait =>
    cases x with
    | ref p to =>
      simp only [Cast.eval,Bind.bind,Option.bind_eq_some_iff] at got ⊢
      obtain ⟨z,found,got⟩ := got
      obtain ⟨Z,seen,same⟩ := h.sub to found
      cases same with
      | node t fields =>
        simp only [pure,Option.some.injEq] at got
        subst got
        exact ⟨_,⟨_,seen,rfl⟩,.dyn _ _ fixed to⟩
      | _ => simp at got
    | _ => simp [Cast.eval] at got
  | boxDeref ty =>
    cases x with
    | box t address p to =>
      simp only [Cast.eval,Bind.bind] at got ⊢
      split at got
      · rename_i ok
        simp only [Bool.and_eq_true,Option.isSome_iff_exists] at ok
        obtain ⟨good,z,found⟩ := ok
        obtain ⟨Z,seen,_⟩ := h.sub to found
        obtain ⟨n,aligned,got⟩ := Option.bind_eq_some_iff.mp got
        simp only [pure,Option.some.injEq] at got
        subst got
        refine ⟨_,?_,.raw n address p to⟩
        rw [ite_eq_left (by simpa [seen] using good),ops.alignment aligned]
        rfl
      · cases got
    | _ => simp [Cast.eval] at got
  | erasePointer =>
    cases x with
    | raw k a p to =>
      simp only [Cast.eval,Option.some.injEq] at got ⊢
      subst got
      exact ⟨_,rfl,.erased _⟩
    | _ => simp [Cast.eval] at got
  | pointerAddress =>
    cases x with
    | erased a =>
      simp only [Cast.eval] at got ⊢
      split at got
      · simp only [Option.some.injEq] at got; subst got; rename_i ok; exact ⟨_,by simp [ok],.nat _⟩
      · cases got
    | _ => simp [Cast.eval] at got

def Rhs.Fixed (ρ : Map) : Rhs → Prop
  | .use a => Arg.Fixed ρ a
  | .cast k a => castFixed ρ k ∧ Arg.Fixed ρ a
  | .ref p | .disc p => Loc.Fixed ρ p
  | .op _ xs | .make _ xs => ∀ a ∈ xs, Arg.Fixed ρ a
  | .wordOp _ _ a b => Arg.Fixed ρ a ∧ Arg.Fixed ρ b

theorem rhs_moves (ops : Ops ρ w W) (h : Rel ρ s S) {r : Rhs} (fixed : Rhs.Fixed ρ r) {v : Val}
    (got : r.eval w s = some v) : ∃ V, r.eval W S = some V ∧ Same ρ v V := by
  cases r with
  | use a => exact arg_moves ops h fixed got
  | ref p =>
    simp only [Rhs.eval,Option.map_eq_some_iff] at got ⊢
    obtain ⟨⟨r,q⟩,at_,rfl⟩ := got
    obtain ⟨u,b,moved,pair⟩ := locate_moves h fixed at_
    exact ⟨_,⟨(u,b++q),moved,rfl⟩,.ref q pair⟩
  | disc p =>
    simp only [Rhs.eval] at got ⊢
    split at got
    · rename_i t fields read
      obtain ⟨V,seen,same⟩ := load_moves h fixed read
      simp only [Option.some.injEq] at got
      subst got
      cases same with
      | node _ _ => rw [seen]; exact ⟨_,by simp only [ops.tag],.nat _⟩
    · cases got
  | cast k a =>
    simp only [Rhs.eval,Option.bind_eq_some_iff] at got ⊢
    obtain ⟨z,arg,got⟩ := got
    obtain ⟨Z,seen,same⟩ := arg_moves ops h fixed.2 arg
    obtain ⟨V,done,good⟩ := cast_moves ops h fixed.1 same got
    exact ⟨V,⟨Z,seen,done⟩,good⟩
  | wordOp n k a b =>
    simp only [Rhs.eval,Bind.bind,Option.bind_eq_some_iff] at got ⊢
    obtain ⟨x,left,got⟩ := got
    obtain ⟨X,seenX,sameX⟩ := arg_moves ops h fixed.1 left
    cases sameX with
    | nat i =>
      obtain ⟨y,right,got⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨Y,seenY,sameY⟩ := arg_moves ops h fixed.2 right
      cases sameY with
      | nat j =>
        exact ⟨v,⟨_,seenX,Option.bind_eq_some_iff.mpr ⟨_,seenY,got⟩⟩,wordBinary_plain got ρ⟩
      | _ => cases got
    | _ => cases got
  | op n xs =>
    match xs, fixed, got with
    | [], _, got => simp [Rhs.eval] at got
    | [a], fixed, got =>
      simp only [Rhs.eval,Option.bind_eq_some_iff] at got ⊢
      obtain ⟨z,arg,got⟩ := got
      obtain ⟨Z,seen,same⟩ := arg_moves ops h (fixed a (by simp)) arg
      obtain ⟨V,done,good⟩ := unaryValue_moves h same got
      exact ⟨V,⟨Z,seen,done⟩,good⟩
    | [a,b], fixed, got =>
      simp only [Rhs.eval,Bind.bind,Option.bind_eq_some_iff] at got ⊢
      obtain ⟨x,left,y,right,got⟩ := got
      obtain ⟨X,seenX,sameX⟩ := arg_moves ops h (fixed a (by simp)) left
      obtain ⟨Y,seenY,sameY⟩ := arg_moves ops h (fixed b (by simp)) right
      obtain ⟨V,done,good⟩ := binaryValue_moves sameX sameY got
      exact ⟨V,⟨X,seenX,Y,seenY,done⟩,good⟩
    | _ :: _ :: _ :: _, _, got => simp [Rhs.eval] at got
  | make t xs =>
    simp only [Rhs.eval,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at got ⊢
    obtain ⟨vs,all,rfl⟩ := got
    obtain ⟨VS,seen,same⟩ := args_move ops h fixed all
    exact ⟨_,⟨VS,seen,rfl⟩,.node t same⟩

theorem assign_moves (fit : ρ.Fit) (ops : Ops ρ w W) : ∀ {b : List (Loc × Rhs)} {s S t : Store},
    (∀ x ∈ b, Loc.Fixed ρ x.1 ∧ Rhs.Fixed ρ x.2) → Rel ρ s S → assignAll w s b = some t →
    ∃ T, assignAll W S b = some T ∧ Rel ρ t T ∧ Kept ρ S T
  | [], s, S, t, _, h, got => by
    simp [assignAll] at got; subst got
    exact ⟨S,by simp [assignAll],h,Kept.refl h⟩
  | (p,r) :: rest, s, S, t, fixed, h, got => by
    simp only [assignAll,List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at got ⊢
    obtain ⟨u,⟨v,value,stored⟩,tail⟩ := got
    have here := fixed (p,r) (by simp)
    obtain ⟨V,seen,same⟩ := rhs_moves ops h here.2 value
    obtain ⟨U,put,rel,kept⟩ := store_moves fit h here.1 same stored
    obtain ⟨T,done,good,more⟩ := assign_moves fit ops (fun x m => fixed x (by simp [m])) rel tail
    exact ⟨T,⟨U,⟨V,seen,put⟩,done⟩,good,kept.trans more⟩

/-! ### Calls and complete runs -/
/-- The new world answers this recorded call, wherever its cells now sit. -/
def Answers (ρ : Map) (W : World) (c : CallRecord) : Prop :=
  ∀ VS S, SameL ρ c.args VS → Rel ρ c.caller S →
    ∃ V T, W.call c.name VS S = some (V,T) ∧ Same ρ c.result V ∧ Rel ρ c.returned T ∧ Kept ρ S T

def End.Fixed (ρ : Map) : End → Prop
  | .goto _ | .ret | .stop => True
  | .drop p _ => Loc.Fixed ρ p
  | .switch a _ _ | .check _ a _ => Arg.Fixed ρ a
  | .call p _ xs _ => Loc.Fixed ρ p ∧ ∀ a ∈ xs, Arg.Fixed ρ a
def Code.Fixed (ρ : Map) (c : Code) : Prop :=
  (∀ x ∈ c.body, Loc.Fixed ρ x.1 ∧ Rhs.Fixed ρ x.2) ∧ End.Fixed ρ c.last

/-- Child calls may rely on the initial caller's untouched cells.
The prefix of the run preserves them by Kept. -/
def AnswersFrom (ρ : Map) (W : World) (initial : Store) (r : CallRecord) : Prop :=
  ∀ VS S, Kept ρ initial S → SameL ρ r.args VS → Rel ρ r.caller S →
    ∃ V T, W.call r.name VS S = some (V,T) ∧ Same ρ r.result V ∧ Rel ρ r.returned T ∧ Kept ρ S T

theorem Answers.from_start {initial : Store} {r : CallRecord} (a : Answers ρ W r) :
    AnswersFrom ρ W initial r := fun vs s _ => a vs s

theorem next_moves_from {initial : Store} (prefixKept : Kept ρ initial S) (fit : ρ.Fit) (ops : Ops ρ w W) (h : Rel ρ s S) {pc n : Nat} {e : End}
    {cs : List CallRecord} (fixed : End.Fixed ρ e) (got : recordedNext w pc s e = some ((n,t),cs))
    (answers : ∀ c ∈ cs, AnswersFrom ρ W initial c) : ∃ T, e.next W S = some (n,T) ∧ Rel ρ t T ∧ Kept ρ S T := by
  cases e with
  | goto d =>
    simp only [recordedNext,End.next,Option.map_some,Option.some.injEq,Prod.mk.injEq] at got ⊢
    obtain ⟨⟨rfl,rfl⟩,_⟩ := got
    exact ⟨S,⟨rfl,rfl⟩,h,Kept.refl h⟩
  | ret => simp [recordedNext,End.next] at got
  | stop => simp [recordedNext,End.next] at got
  | switch a arms other =>
    simp only [recordedNext,Option.map_eq_some_iff,Prod.mk.injEq] at got
    obtain ⟨_,got,rfl,_⟩ := got
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at got ⊢
    obtain ⟨k,⟨v,arg,num⟩,got⟩ := got
    obtain ⟨V,seen,same⟩ := arg_moves ops h fixed arg
    have key : ∃ k, (∃ a_1, a.eval W S = some a_1 ∧ truth a_1 = some k) ∧
        (match arms.find? (·.1 == k) with | some x => some (x.2,S) | none => other.map (·,S)) = some (n,S) ∧ t = s := by
      refine ⟨k,⟨V,seen,truth_moves same num⟩,?_⟩
      split at got
      · rename_i x found
        simp only [Option.some.injEq,Prod.mk.injEq] at got
        simp [found,got.1,got.2.symm]
      · rename_i found
        obtain ⟨d,rfl,eq⟩ := Option.map_eq_some_iff.mp got
        simp only [Prod.mk.injEq] at eq
        simp [found,eq.1,eq.2.symm]
    obtain ⟨k,num,step,rfl⟩ := key
    exact ⟨S,⟨k,num,step⟩,h,Kept.refl h⟩
  | check want a d =>
    simp only [recordedNext,Option.map_eq_some_iff,Prod.mk.injEq] at got
    obtain ⟨_,got,rfl,_⟩ := got
    simp only [End.next,Bind.bind,Option.bind_eq_some_iff] at got ⊢
    obtain ⟨k,⟨v,arg,num⟩,got⟩ := got
    obtain ⟨V,seen,same⟩ := arg_moves ops h fixed arg
    split at got
    · rename_i eq
      simp only [Option.some.injEq,Prod.mk.injEq] at got
      obtain ⟨rfl,rfl⟩ := got
      exact ⟨S,⟨k,⟨V,seen,truth_moves same num⟩,by simp [eq]⟩,h,Kept.refl h⟩
    · cases got
  | call d name args next =>
    simp only [recordedNext,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at got
    obtain ⟨vs,all,⟨v,u⟩,called,z,stored,⟨rfl,rfl⟩,rfl⟩ := got
    obtain ⟨VS,seen,same⟩ := args_move ops h fixed.2 all
    obtain ⟨V,U,made,result,rel,kept⟩ := answers ⟨pc,name,vs,s,v,u,false⟩ (by simp) VS S prefixKept same h
    obtain ⟨T,put,good,more⟩ := store_moves fit rel fixed.1 result stored
    refine ⟨T,?_,good,kept.trans more⟩
    simp [End.next,seen,made,put]
  | drop d next =>
    simp only [recordedNext,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at got
    obtain ⟨vs,read,⟨v,u⟩,called,z,ended,zeq,rfl⟩ := got
    subst zeq
    simp only [dropArgs,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at read
    obtain ⟨⟨r,q⟩,at_,x,old,rfl⟩ := read
    obtain ⟨r',b,moved,pair⟩ := locate_moves h fixed at_
    obtain ⟨X,seen,same⟩ := h.sub pair old
    obtain ⟨V,U,made,result,rel,kept⟩ := answers ⟨pc,"@drop",[.ref r q,x],s,v,u,true⟩ (by simp) [.ref r' (b++q),X] S prefixKept
      (.cons (.ref q pair) (.cons same .nil)) h
    unfold finishDrop at ended
    split at ended
    · rename_i eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      simp only [Bind.bind,at_,Option.bind_some,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at ended
      obtain ⟨y,wrote,rfl,rfl⟩ := ended
      obtain ⟨Y,done,good,more⟩ := rel.put fit pair .released wrote
      cases result with
      | node _ fields =>
        cases fields
        refine ⟨U.set r' Y,?_,good,kept.trans more⟩
        simp only [End.next,dropArgs,Bind.bind,moved,Option.bind_some,seen,pure,made,finishDrop,done]
    · cases ended

theorem next_moves (fit : ρ.Fit) (ops : Ops ρ w W) (h : Rel ρ s S) {pc n : Nat} {e : End}
    {cs : List CallRecord} (fixed : End.Fixed ρ e) (got : recordedNext w pc s e = some ((n,t),cs))
    (answers : ∀ c ∈ cs, Answers ρ W c) : ∃ T, e.next W S = some (n,T) ∧ Rel ρ t T ∧ Kept ρ S T :=
  next_moves_from (Kept.refl h) fit ops h fixed got (fun r mem => (answers r mem).from_start)

/-- Relocation with access to untouched cells of the initial caller. -/
theorem run_moves_from {initial : Store} (fit : ρ.Fit) (ops : Ops ρ w W) {g : List Code} (fixed : ∀ c ∈ g, Code.Fixed ρ c) :
    ∀ {fuel pc : Nat} {s S t : Store} {cs : List CallRecord}, Kept ρ initial S → Rel ρ s S →
      runCalls w g fuel pc s = some (t,cs) → (∀ c ∈ cs, AnswersFrom ρ W initial c) →
      ∃ T, run W g fuel pc S = some T ∧ Rel ρ t T ∧ Kept ρ S T
  | 0, _, _, _, _, _, _, _, got, _ => by simp [runCalls] at got
  | fuel + 1, pc, s, S, t, cs, pre, h, got, answers => by
    simp only [runCalls,Bind.bind,Option.bind_eq_some_iff] at got
    obtain ⟨c,found,u,body,got⟩ := got
    have here := fixed c (List.mem_of_getElem? found)
    obtain ⟨U,done,rel,kept⟩ := assign_moves fit ops here.1 h body
    split at got
    · rename_i last
      simp only [Option.some.injEq,Prod.mk.injEq] at got
      obtain ⟨rfl,rfl⟩ := got
      exact ⟨U,by simp [run,found,done,last],rel,kept⟩
    · rename_i live
      simp only [Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at got
      obtain ⟨⟨⟨n,z⟩,first⟩,step,⟨out,rest⟩,tail,rfl,rfl⟩ := got
      obtain ⟨Z,moved,relZ,keptZ⟩ := next_moves_from (pre.trans kept) fit ops rel here.2 step
        (fun x m => answers x (by simp [m]))
      obtain ⟨T,ran,good,more⟩ := run_moves_from fit ops fixed ((pre.trans kept).trans keptZ) relZ tail (fun x m => answers x (by simp [m]))
      exact ⟨T,by simp [run,found,done,live,moved,ran],good,(kept.trans keptZ).trans more⟩

/-- The relocation theorem. `cs` are the calls that the old run made. -/
theorem run_moves (fit : ρ.Fit) (ops : Ops ρ w W) {g : List Code} (fixed : ∀ c ∈ g, Code.Fixed ρ c) :
    ∀ {fuel pc : Nat} {s S t : Store} {cs : List CallRecord}, Rel ρ s S →
      runCalls w g fuel pc s = some (t,cs) → (∀ c ∈ cs, Answers ρ W c) →
      ∃ T, run W g fuel pc S = some T ∧ Rel ρ t T ∧ Kept ρ S T :=
  fun h ran answers => run_moves_from fit ops fixed (Kept.refl h) h ran
    (fun r mem => (answers r mem).from_start)

theorem run_more {w : World} {g : List Code} : ∀ {n pc : Nat} {s t : Store},
    run w g n pc s = some t → ∀ k, run w g (n+k) pc s = some t
  | 0, _, _, _, h, _ => by simp [run] at h
  | n + 1, pc, s, t, h, k => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [run,Bind.bind,Option.bind_eq_some_iff] at h ⊢
    obtain ⟨c,found,u,body,h⟩ := h
    refine ⟨c,found,u,body,?_⟩
    split at h
    · rename_i last; rw [ite_eq_left last]; exact h
    · rename_i live
      rw [ite_eq_right live]
      obtain ⟨z,moved,rest⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨z,moved,run_more rest k⟩

/-- How one recorded call is carried over. The old evaluator ran `code` from
`start`. The new one runs the same code from `Start` in its own world. The
body itself needs no new proof. What remains per function is the pairing of the
two frames (`entry`) and of the two returns (`exit`). -/
structure Link (ρ : Map) (W : World) (c : CallRecord) (VS : List Val) (S : Store) where
  map : Map
  fit : map.Fit
  old : World
  new : World
  ops : Ops map old new
  code : List Code
  fixed : ∀ k ∈ code, Code.Fixed map k
  start : Store
  Start : Store
  entry : Rel map start Start
  fuel : Nat
  more : Nat
  stop : Store
  inner : List CallRecord
  ran : runCalls old code fuel 0 start = some (stop,inner)
  children : ∀ k ∈ inner, Answers map new k
  finish : Store → Option (Val × Store)
  called : W.call c.name VS S = (run new code (fuel+more) 0 Start).bind finish
  exit : ∀ T, Rel map stop T → Kept map Start T →
    ∃ V U, finish T = some (V,U) ∧ Same ρ c.result V ∧ Rel ρ c.returned U ∧ Kept ρ S U

/-- Children first: once the calls made inside a body are carried over, so is
the call to that body. Recursion is ordinary induction on the old call tree. -/
theorem answers_of_links {ρ : Map} {W : World} {c : CallRecord}
    (link : ∀ VS S, SameL ρ c.args VS → Rel ρ c.caller S → Nonempty (Link ρ W c VS S)) : Answers ρ W c := by
  intro VS S args caller
  obtain ⟨l⟩ := link VS S args caller
  obtain ⟨T,ran,rel,kept⟩ := run_moves l.fit l.ops l.fixed l.entry l.ran l.children
  obtain ⟨V,U,done,result,returned,untouched⟩ := l.exit T rel kept
  refine ⟨V,U,?_,result,returned,untouched⟩
  rw [l.called,run_more ran l.more,Option.bind_some]
  exact done

#print axioms run_moves
#print axioms answers_of_links
end RegexRel.OneReader.Relocate
