import RegexRel.OneReader.RelocateByValue

namespace RegexRel.OneReader.Relocate.ByValue
open ValueMemory ClosedStack FrontendErrors
open ClosedRegistry.ParseFit (push_node)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false


theorem mark (xs : List Val) : ∃ f, SameL (slotMap f) (holes 0 xs) xs :=
  ⟨fun i => xs[i]?.getD .released,map_holes xs 0 (by intro i x h; simp [h])⟩

theorem markBoth (xs ys : List Val) :
    ∃ f, SameL (slotMap f) (holes 0 xs) xs ∧ SameL (slotMap f) (holes xs.length ys) ys := by
  refine ⟨fun i => (xs ++ ys)[i]?.getD .released,map_holes xs 0 ?_,map_holes ys xs.length ?_⟩
  · intro i x h
    simp [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]
  · intro i y h
    simp [List.getElem?_append_right,h]

theorem fields {sp a b : Val} (first : sub sp [0] = some a) (second : sub sp [1] = some b) :
    ∃ t xs, sp = .node t (a :: b :: xs) := by
  cases sp <;> try contradiction
  rename_i t ls
  cases ls with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have hx : some x = some a := first
      have hy : some y = some b := second
      exact ⟨_,ys,by rw [Option.some.inj hx,Option.some.inj hy]⟩

theorem observed {w : World} {g : List Code} {n : Nat} {args : List Val} {v : Val}
    (got : (observe w g n args).map Prod.fst = some v) :
    ∃ t, run w g n 0 (frame args) = some t ∧ t 0 = v := by
  simpa only [observe,Option.map_map,Option.map_eq_some_iff,Function.comp_apply] using got

def Converts (call : Call) : Prop := ∀ a s,
  call "<impl Into<String> as Into<std::string::String>>::into" [.str a] s = some (.str a,s)

def Drops (call : Call) : Prop := ∀ x s,
  call "@drop" [.ref 1 [4],x] s = some (.node "()" [],s)

def Orders (call : Call) : Prop :=
  (∀ a b s, call "<usize as Ord>::min" [.nat a,.nat b] s = some (.nat (min a b),s)) ∧
  (∀ a b s, call "<usize as Ord>::max" [.nat a,.nat b] s = some (.nat (max a b),s))

def Creates (img : Array String) (call : Call) : Prop := ∀ kind msg sp v s,
    construct img kind msg sp = some v →
    call "FrontendError::new::<impl Into<String>>" [kind,.str msg,sp] s = some (v,s)

variable {W : World} {f : Nat → Val} {img : Array String}

theorem converts (h : Converts W.call) {r : CallRecord}
    (name : r.name = "<impl Into<String> as Into<std::string::String>>::into")
    (exact_ : r.Exact services) : Answers (slotMap f) W r := by
  rcases r with ⟨pc,n,vs,s,v,t,dr⟩
  change n = _ at name
  subst n
  simp only [CallRecord.Exact,services] at exact_
  split at exact_ <;> try contradiction
  cases exact_
  intro VS S args rel
  obtain _ | ⟨a,tail⟩ := args
  cases a; cases tail
  exact ⟨_,_,h _ S,.str _,rel,Kept.refl rel⟩

theorem drops (h : Drops W.call) {r : CallRecord}
    (name : r.name = "@drop") (exact_ : r.Exact services) : Answers (slotMap f) W r := by
  rcases r with ⟨pc,n,vs,s,v,t,dr⟩
  change n = _ at name
  subst n
  simp only [CallRecord.Exact,services] at exact_
  split at exact_ <;> try contradiction
  cases exact_
  intro VS S args rel
  obtain _ | ⟨a,_ | ⟨b,tail⟩⟩ := args
  cases tail
  cases a with | ref _ eq =>
  obtain ⟨_,eq,rfl⟩ := eq
  cases eq
  refine ⟨_,_,h _ S,.node _ .nil,?_,Kept.refl rel⟩
  rintro i j p ⟨loc,rfl,rfl⟩
  have ne : i ≠ dropLog := by intro he; rw [he] at loc; contradiction
  simpa [Store.set,ne,Ne.symm ne] using rel i i [] ⟨loc,rfl,rfl⟩

theorem orders (h : Orders W.call) {r : CallRecord}
    (exact_ : r.Exact ClassParser.spanJoinWorld) : Answers (slotMap f) W r := by
  rcases r with ⟨pc,n,vs,s,v,t,dr⟩
  simp only [CallRecord.Exact,ClassParser.spanJoinWorld] at exact_
  split at exact_ <;> try contradiction
  all_goals
    cases exact_
    intro VS S args rel
    obtain _ | ⟨a,_ | ⟨b,tail⟩⟩ := args
    cases a; cases b; cases tail
    first
    | exact ⟨_,_,h.1 _ _ S,.nat _,rel,Kept.refl rel⟩
    | exact ⟨_,_,h.2 _ _ S,.nat _,rel,Kept.refl rel⟩

theorem creates (h : Creates img W.call) {r : CallRecord}
    (name : r.name = "FrontendError::new::<impl Into<String>>")
    (exact_ : r.Exact (constructorWorld img)) : Answers (slotMap f) W r := by
  rcases r with ⟨pc,n,vs,s,v,t,dr⟩
  change n = _ at name
  subst n
  simp only [CallRecord.Exact,constructorWorld] at exact_
  split at exact_
  · obtain ⟨v',got,eq⟩ := Option.map_eq_some_iff.mp exact_
    cases eq
    intro VS S args rel
    obtain _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ := args
    cases b; cases tail
    obtain ⟨_,ran,same⟩ := construct_moves a c got
    exact ⟨_,_,h _ _ _ _ S ran,same,rel,Kept.refl rel⟩
  · simp only [services] at exact_
    split at exact_ <;> contradiction

end RegexRel.OneReader.Relocate.ByValue
