import RegexRel.OneReader.Relocate
import RegexRel.OneReader.ParseFitStack

/-! Relocation at the frames that the installed evaluator really builds.

The recursive parser was proved with a copied owner: each call starts in a
blank frame, holds the parser state in one cell and hands it back at the end.
The installed evaluator passes a borrow instead, and the state stays in a cell
of the caller. The older frames also keep the configuration by value where the
installed state holds a borrow. `Carries.step` turns the first form into the
second for every parser body at once. It never mentions what a body does. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedStack
open ClosedRegistry.ParseFit (push_node push_sub)
set_option maxRecDepth 12000

/-! ### Values without references -/
mutual
def solid : Val → Bool
  | .node _ xs => solidList xs
  | .ref .. | .dynRef .. | .boxPointer .. | .rawPointer .. | .released => false
  | _ => true
def solidList : List Val → Bool
  | [] => true
  | v::vs => solid v && solidList vs
end

mutual
theorem solid_same {ρ : Map} : ∀ {v V : Val}, solid v = true → Same ρ v V → V = v
  | .node t xs, _, ok, .node _ fields => by rw [solidList_same (by simpa [solid] using ok) fields]
  | .nat _, _, _, .nat _ => rfl
  | .bool _, _, _, .bool _ => rfl
  | .str _, _, _, .str _ => rfl
  | .int _, _, _, .int _ => rfl
  | .char _, _, _, .char _ => rfl
  | .erasedPointer _, _, _, .erased _ => rfl
theorem solidList_same {ρ : Map} : ∀ {vs VS : List Val}, solidList vs = true → SameL ρ vs VS → VS = vs
  | [], _, _, .nil => rfl
  | v::vs, _, ok, .cons head tail => by
    simp only [solidList,Bool.and_eq_true] at ok
    rw [solid_same ok.1 head,solidList_same ok.2 tail]
end

mutual
theorem same_solid (ρ : Map) : ∀ {v : Val}, solid v = true → Same ρ v v
  | .node t xs, ok => .node t (sameList_solid ρ (by simpa [solid] using ok))
  | .nat _, _ => .nat _
  | .bool _, _ => .bool _
  | .str _, _ => .str _
  | .int _, _ => .int _
  | .char _, _ => .char _
  | .erasedPointer _, _ => .erased _
theorem sameList_solid (ρ : Map) : ∀ {vs : List Val}, solidList vs = true → SameL ρ vs vs
  | [], _ => .nil
  | v::vs, ok => by
    simp only [solidList,Bool.and_eq_true] at ok
    exact .cons (same_solid ρ ok.1) (sameList_solid ρ ok.2)
end

mutual
theorem solid_roots (f : Nat → Option Nat) : ∀ {v : Val}, solid v = true → changeRoots f v = some v
  | .node t xs, ok => by simp [changeRoots,solidList_roots f (by simpa [solid] using ok)]
  | .nat _, _ => rfl
  | .bool _, _ => rfl
  | .str _, _ => rfl
  | .int _, _ => rfl
  | .char _, _ => rfl
  | .erasedPointer _, _ => rfl
theorem solidList_roots (f : Nat → Option Nat) : ∀ {vs : List Val}, solidList vs = true → changeList f vs = some vs
  | [], _ => rfl
  | v::vs, ok => by
    simp only [solidList,Bool.and_eq_true] at ok
    simp [changeList,solid_roots f ok.1,solidList_roots f ok.2]
end

/-! ### Checked code -/
/-- The numbered locals of a parser body, and the cell of its character cast. -/
def isLocal (n : Nat) : Bool := decide (n < 100) || n == 200
def lowLoc (p : Loc) : Bool :=
  isLocal p.base && p.path.all fun | .index l => isLocal l | _ => true
def lowArg : Arg → Bool | .at p => lowLoc p | _ => true
def lowRhs : Rhs → Bool
  | .use a => lowArg a
  | .cast k a => (match k with | .unsize _ => false | _ => true) && lowArg a
  | .ref p | .disc p => lowLoc p
  | .op _ xs | .make _ xs => xs.all (lowArg)
  | .wordOp _ _ a b => lowArg a && lowArg b
def lowEnd : End → Bool
  | .goto _ | .ret | .stop => true
  | .drop p _ => lowLoc p
  | .switch a _ _ | .check _ a _ => lowArg a
  | .call p _ xs _ => lowLoc p && xs.all (lowArg)
/-- The code names only its own locals, and it makes no trait object. -/
def low (g : List Code) : Bool :=
  g.all fun c => (c.body.all fun x => lowLoc x.1 && lowRhs x.2) && lowEnd c.last

section Low
variable {ρ : Map} (stay : ∀ r, isLocal r = true → ρ r r [])
include stay

theorem lowLoc_fixed {p : Loc} (ok : lowLoc p = true) : Loc.Fixed ρ p := by
  simp only [lowLoc,Bool.and_eq_true,List.all_eq_true] at ok
  refine ⟨stay _ ok.1,fun q mem => ?_⟩
  have := ok.2 q mem
  cases q <;> simp_all [stepFixed]

theorem lowArg_fixed {a : Arg} (ok : lowArg a = true) : Arg.Fixed ρ a := by
  cases a <;> first | exact lowLoc_fixed stay ok | trivial

theorem lowRhs_fixed {r : Rhs} (ok : lowRhs r = true) : Rhs.Fixed ρ r := by
  cases r <;> simp only [lowRhs,Bool.and_eq_true,List.all_eq_true] at ok
  case use => exact lowArg_fixed stay ok
  case cast k a => exact ⟨by cases k <;> simp_all [castFixed],lowArg_fixed stay ok.2⟩
  case ref => exact lowLoc_fixed stay ok
  case disc => exact lowLoc_fixed stay ok
  case op => exact fun a m => lowArg_fixed stay (ok a m)
  case make => exact fun a m => lowArg_fixed stay (ok a m)
  case wordOp => exact ⟨lowArg_fixed stay ok.1,lowArg_fixed stay ok.2⟩

theorem low_fixed {g : List Code} (ok : low g = true) : ∀ c ∈ g, Code.Fixed ρ c := by
  intro c mem
  simp only [low,List.all_eq_true,Bool.and_eq_true] at ok
  obtain ⟨body,last⟩ := ok c mem
  refine ⟨fun x m => ⟨lowLoc_fixed stay (body x m).1,lowRhs_fixed stay (body x m).2⟩,?_⟩
  cases h : c.last <;> rw [h] at last <;> simp only [lowEnd,Bool.and_eq_true,List.all_eq_true] at last
  case goto => trivial
  case ret => trivial
  case stop => trivial
  case drop => exact lowLoc_fixed stay last
  case switch => exact lowArg_fixed stay last
  case check => exact lowArg_fixed stay last
  case call => exact ⟨lowLoc_fixed stay last.1,fun a m => lowArg_fixed stay (last.2 a m)⟩
end Low

/-! ### One owner, held by value or by borrow -/
def owner (input chars : Val) (pos : Nat) (config : Val) : Val :=
  .node "Parser" [input,chars,.nat pos,config]
/-- The older frame carries this in place of the configuration. -/
def token : Val := .dynRef "config" 0 []

/-- Locals and the scratch cell stay. The old owner cell is a field, or the
whole, of a cell of the caller. -/
def ownerMap (k c : Nat) (at_ : List Nat) (d : Nat) (way : List Nat) : Map where
  cell r q b := ((isLocal r = true ∨ r = ParserGroup.allocation) ∧ q = r ∧ b = []) ∨
    (r = ParserGroup.parserOwner ∧ q = c + k ∧ b = at_)
  tok t V := t = "config" ∧ V = .ref (d+k) way

section Owner
variable {k c d : Nat} {at_ way : List Nat} {i cs : Val}

theorem ownerMap_fit (room : 200 < k) : (ownerMap k c at_ d way).Fit := by
  have other : ¬ (isLocal ParserGroup.parserOwner = true ∨ ParserGroup.parserOwner = ParserGroup.allocation) := by decide
  have small : ∀ r, isLocal r = true ∨ r = ParserGroup.allocation → r < k := by
    intro r inside
    simp only [isLocal,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,ParserGroup.allocation] at inside
    omega
  constructor
  · rintro x y z p q (⟨a,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) (⟨b,e,rfl⟩|⟨e,f,rfl⟩)
    · exact ⟨e.symm,rfl⟩
    · exact absurd (e ▸ a) other
    · exact absurd b other
    · exact ⟨f.symm,rfl⟩
  · rintro x y z p q (⟨a,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) (⟨b,e,rfl⟩|⟨e,f,rfl⟩)
    · exact e
    · have := small _ a; omega
    · have := small _ b; omega
    · exact e.symm

theorem owner_moves (pos : Nat) (text : solid i = true) (chars : solid cs = true) :
    Same (ownerMap k c at_ d way) (owner i cs pos token) (owner i cs pos (.ref (d+k) way)) :=
  .node _ (.cons (same_solid _ text) (.cons (same_solid _ chars)
    (.cons (.nat _) (.cons (.token "config" 0 [] ⟨rfl,rfl⟩) .nil))))

theorem owner_back {V : Val} {pos : Nat} (text : solid i = true) (chars : solid cs = true)
    (same : Same (ownerMap k c at_ d way) (owner i cs pos token) V) : V = owner i cs pos (.ref (d+k) way) := by
  cases same with
  | node _ fields =>
    obtain _ | ⟨a,_ | ⟨b,_ | ⟨n,_ | ⟨t,last⟩⟩⟩⟩ := fields
    cases n
    cases last
    rw [solid_same text a,solid_same chars b]
    cases t with
    | dyn _ _ free _ => exact absurd ⟨rfl,rfl⟩ (free (.ref (d+k) way))
    | token _ _ _ known => rw [known.2]; rfl

theorem push_owner (pos : Nat) (text : solid i = true) (chars : solid cs = true) :
    push k (owner i cs pos (.ref d way)) = owner i cs pos (.ref (d+k) way) := by
  simp [push,owner,changeRoots,changeList,solid_roots _ text,solid_roots _ chars,up]

theorem push_put {x v y : Val} {p : List Nat} (new : put x v p = some y) :
    put (push k x) (push k v) p = some (push k y) := by
  induction p generalizing v y with
  | nil => simp only [put,Option.some.injEq] at new ⊢; rw [new]
  | cons j p ih =>
    cases v <;> first | (simp [put] at new; done) | rename_i t xs
    simp only [put,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at new
    obtain ⟨z,found,Z,done,rfl⟩ := new
    simp only [push_node,put,List.getElem?_map,found,Option.map_some,Bind.bind,Option.bind_some,ih done,
      pure,List.map_set]

theorem sub_put {x v y : Val} {p : List Nat} (new : put x v p = some y) : sub y p = some x := by
  induction p generalizing v y with
  | nil => simpa [put,sub,eq_comm] using new
  | cons j p ih =>
    cases v <;> first | (simp [put] at new; done) | rename_i t xs
    simp only [put,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at new
    obtain ⟨z,found,Z,done,rfl⟩ := new
    have inside : j < xs.length := (List.getElem?_eq_some_iff.mp found).1
    simp [sub,inside,ih done]

/-- A parser body that ran on a copied owner runs in the installed frame on the
caller's own state. It returns the same value, writes the new owner back to the
borrowed place and leaves everything else of the caller alone. -/
theorem owner_call_from {w W : World} {g : List Code} (room : 200 < k)
    (ops : Ops (ownerMap k c at_ d way) w W) (checked : low g = true)
    {v : Val} {pos stop : Nat} (text : solid i = true) (chars : solid cs = true) (value : solid v = true)
    {S : Store} (held : sub (S c) at_ = some (owner i cs pos (.ref d way)))
    {n : Nat} {t : Store} {calls : List CallRecord}
    (ran : runCalls w g n 0 (ParserGroup.frame (owner i cs pos token)) = some (t,calls))
    (ret : t 0 = v) (next : t ParserGroup.parserOwner = owner i cs stop token)
    (answers : ∀ r ∈ calls, AnswersFrom (ownerMap k c at_ d way) W (enter k [.ref c at_] S) r) (more : Nat) :
    ∃ Y, put (owner i cs stop (.ref d way)) (S c) at_ = some Y ∧
      (run W g (n+more) 0 (enter k [.ref c at_] S)).bind (finish k) = some (v,S.set c Y) := by
  have start : Rel (ownerMap k c at_ d way) (ParserGroup.frame (owner i cs pos token)) (enter k [.ref c at_] S) := by
    intro r q b pair
    rcases pair with ⟨inside,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · refine ⟨_,rfl,?_⟩
      by_cases one : q = 1
      · subst one
        have local_ : enter k [.ref c at_] S 1 = push k (.ref c at_) := argument (i := 0) S (by omega) rfl
        rw [local_]
        have borrow := Same.ref (ρ := ownerMap k c at_ d way) [] (Or.inr ⟨rfl,rfl,rfl⟩)
        rw [List.append_nil] at borrow
        exact borrow
      · have away : q ≠ ParserGroup.parserOwner := by
          simp only [isLocal,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,ParserGroup.parserOwner,ParserGroup.allocation] at inside ⊢; omega
        have empty : enter k [.ref c at_] S q = .released := by
          have low_ : q < k := by
            simp only [isLocal,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,ParserGroup.allocation] at inside
            omega
          rcases q with _|_|q
          · simp [enter,low_]
          · contradiction
          · simp [enter,low_,push,changeRoots]
        simp only [ParserGroup.frame,Store.set,one,away,↓reduceIte,ParserGroup.fresh,empty]
        exact .released
    · have cell : enter k [.ref c b] S (c+k) = push k (S c) := by simp [enter]
      refine ⟨_,?_,owner_moves pos text chars⟩
      rw [cell,push_sub,held,Option.map_some,push_owner pos text chars]
  have stay : ∀ r, isLocal r = true → ownerMap k c at_ d way r r [] := fun r lt => Or.inl ⟨Or.inl lt,rfl,rfl⟩
  obtain ⟨T,done,rel,kept⟩ := run_moves_from (ownerMap_fit room) ops (low_fixed stay checked) (Kept.refl start) start ran answers
  have result : T 0 = v := by
    obtain ⟨V,seen,same⟩ := rel 0 0 [] (stay 0 (by decide))
    cases seen
    exact solid_same value (ret ▸ same)
  have here : ownerMap k c at_ d way ParserGroup.parserOwner (c+k) at_ := Or.inr ⟨rfl,rfl,rfl⟩
  obtain ⟨V,seen,same⟩ := rel _ _ _ here
  have cell := owner_back text chars (next ▸ same)
  subst cell
  obtain ⟨Y,wrote,_⟩ := put_some held (owner i cs stop (.ref d way))
  refine ⟨Y,wrote,?_⟩
  rw [run_more done more,Option.bind_some]
  have moved : T (c+k) = push k Y := by
    obtain ⟨X,put_⟩ := (kept (c+k)).2 _ _ here
    have old : enter k [.ref c at_] S (c+k) = push k (S c) := by simp [enter]
    have eq := Option.some.inj ((sub_put put_).symm.trans seen)
    subst eq
    rw [old,← push_owner stop text chars,push_put wrote] at put_
    exact (Option.some.inj put_).symm
  have caller : parent k T = S.set c Y := by
    funext b
    by_cases same : b = c
    · subst same
      simp [parent,moved,pop_push,Store.set]
    · have free : ∀ r p, ¬ ownerMap k c at_ d way r (b+k) p := by
        intro r p pair
        simp only [ownerMap,isLocal,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,ParserGroup.allocation,ParserGroup.parserOwner] at pair
        omega
      have old : enter k [.ref c at_] S (b+k) = push k (S b) := by simp [enter]
      simp [parent,(kept _).1 free,old,pop_push,Store.set,same]
  simp only [finish,result,pop,solid_roots _ value,Bind.bind,Option.bind_some,pure,caller]

theorem owner_call {w W : World} {g : List Code} (room : 200 < k)
    (ops : Ops (ownerMap k c at_ d way) w W) (checked : low g = true)
    {v : Val} {pos stop : Nat} (text : solid i = true) (chars : solid cs = true) (value : solid v = true)
    {S : Store} (held : sub (S c) at_ = some (owner i cs pos (.ref d way)))
    {n : Nat} {t : Store} {calls : List CallRecord}
    (ran : runCalls w g n 0 (ParserGroup.frame (owner i cs pos token)) = some (t,calls))
    (ret : t 0 = v) (next : t ParserGroup.parserOwner = owner i cs stop token)
    (answers : ∀ r ∈ calls, Answers (ownerMap k c at_ d way) W r) (more : Nat) :
    ∃ Y, put (owner i cs stop (.ref d way)) (S c) at_ = some Y ∧
      (run W g (n+more) 0 (enter k [.ref c at_] S)).bind (finish k) = some (v,S.set c Y) :=
  owner_call_from room ops checked text chars value held ran ret next
    (fun r mem => (answers r mem).from_start) more
end Owner

/-! ### The recursion -/
abbrev Invoke := ParserGroup.Id → Val → Option (Val × Val)

/-- An installed call does what the copied-owner parser did, wherever the
caller keeps its parser and its configuration. -/
def Carries (invoke : Invoke) (call : Call) : Prop :=
  ∀ name id, ParserGroup.identify name = some id → ∀ o v next, invoke id o = some (v,next) →
    ∃ i cs pos stop, o = owner i cs pos token ∧ next = owner i cs stop token ∧
      solid i = true ∧ solid cs = true ∧ solid v = true ∧
      ∀ S c at_ d way, sub (S c) at_ = some (owner i cs pos (.ref d way)) →
        ∃ Y, put (owner i cs stop (.ref d way)) (S c) at_ = some Y ∧
          call name [.ref c at_] S = some (v,S.set c Y)

/-- In the old world a parser name means the copied-owner parser. -/
def Nested (w : World) (invoke : Invoke) : Prop :=
  ∀ name id, ParserGroup.identify name = some id → ∀ args s, w.call name args s = ParserGroup.transfer invoke id args s
/-- The other operations of the body give the same answer after renaming. -/
def Library (k : Nat) (w W : World) : Prop :=
  ∀ c at_ d way (r : CallRecord), ParserGroup.identify r.name = none → r.Exact w → Answers (ownerMap k c at_ d way) W r

theorem Carries.answers {invoke : Invoke} {w W : World} {k : Nat} (child : Carries invoke W.call)
    (nested : Nested w invoke) (library : Library k w W) (room : 200 < k)
    (c : Nat) (at_ : List Nat) (d : Nat) (way : List Nat) {r : CallRecord} (old : r.Exact w) :
    Answers (ownerMap k c at_ d way) W r := by
  cases named : ParserGroup.identify r.name with
  | none => exact library c at_ d way r named old
  | some id =>
    have moved := old
    rw [CallRecord.Exact,nested _ _ named] at moved
    unfold ParserGroup.transfer at moved
    split at moved
    · rename_i root path shape
      simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq,ParserGroup.readRef,
        ParserGroup.putRef] at moved
      obtain ⟨o,read,⟨v,next⟩,called,z,⟨y,wrote,rfl⟩,rfl,back⟩ := moved
      obtain ⟨i,cs,pos,stop,rfl,rfl,text,chars,value,go⟩ := child _ _ named _ _ _ called
      intro VS S args rel
      rw [shape] at args
      cases args with
      | cons head tail =>
        cases tail
        cases head with
        | ref _ pair =>
          rename_i q b
          obtain ⟨X,seen,same⟩ := rel.sub pair read
          have eq := owner_back text chars same
          subst eq
          obtain ⟨Y,put_,ran⟩ := go S q (b++path) _ _ seen
          obtain ⟨Z,done,good,kept⟩ := rel.put (ownerMap_fit room) pair (owner_moves stop text chars) wrote
          have eq := Option.some.inj (put_.symm.trans done)
          subst eq
          exact ⟨_,_,ran,same_solid _ value,back ▸ good,kept⟩
    · cases moved

/-- One level of the installed recursion. The body `g` is arbitrary. A run on a
copied owner is all that is needed, over any child parser that has itself been
carried over. -/
theorem Carries.step {invoke : Invoke} {w W : World} {k : Nat} (child : Carries invoke W.call)
    (nested : Nested w invoke) (library : Library k w W) (room : 200 < k)
    (ops : ∀ c at_ d way, Ops (ownerMap k c at_ d way) w W)
    {g : List Code} (checked : low g = true) {i cs : Val} {pos stop n : Nat} {t : Store}
    (text : solid i = true) (chars : solid cs = true) (value : solid (t 0) = true)
    (ran : run w g n 0 (ParserGroup.frame (owner i cs pos token)) = some t)
    (next : t ParserGroup.parserOwner = owner i cs stop token) (more : Nat)
    (S : Store) (c : Nat) (at_ : List Nat) (d : Nat) (way : List Nat)
    (held : sub (S c) at_ = some (owner i cs pos (.ref d way))) :
    ∃ Y, put (owner i cs stop (.ref d way)) (S c) at_ = some Y ∧
      (run W g (n+more) 0 (enter k [.ref c at_] S)).bind (finish k) = some (t 0,S.set c Y) := by
  obtain ⟨calls,recorded,exact_⟩ := runCalls_exists ran
  exact owner_call room (ops c at_ d way) checked text chars value held recorded rfl next
    (fun r mem => child.answers nested library room c at_ d way (exact_ r mem)) more

#print axioms run_moves
#print axioms Carries.step
end RegexRel.OneReader.Relocate
