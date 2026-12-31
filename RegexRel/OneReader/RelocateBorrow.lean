import RegexRel.OneReader.RelocateParser

/-! Borrowed configuration across nested calls.

The generic owner pairing interprets the old token as an address. It does
not pair the contents at that address. A nested atom reads those contents.
The address lies outside the paired roots, so the untouched-cell part of
the prefix simulation supplies exactly the missing fact. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedStack
open ClosedRegistry.ParseFit (push_sub)
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def Borrow (cfg : Val) (S : Store) (c d : Nat) (way : List Nat) : Prop :=
  c ≠ d ∧ sub (S d) way = some cfg

def CarriesAt (cfg : Val) (invoke : Invoke) (call : Call) : Prop :=
  ∀ name id, ParserGroup.identify name = some id → ∀ o v next, invoke id o = some (v,next) →
    ∃ i cs pos stop, o = owner i cs pos token ∧ next = owner i cs stop token ∧
      solid i = true ∧ solid cs = true ∧ solid v = true ∧
      ∀ S c at_ d way, Borrow cfg S c d way →
        sub (S c) at_ = some (owner i cs pos (.ref d way)) →
        ∃ Y, put (owner i cs stop (.ref d way)) (S c) at_ = some Y ∧
          call name [.ref c at_] S = some (v,S.set c Y)

variable {k c d : Nat} {at_ way : List Nat} {cfg : Val} {S U : Store}

theorem mapped_away (room : 200 < k) (ne : c ≠ d)
    {r q : Nat} {b : List Nat} (pair : ownerMap k c at_ d way r q b) : q ≠ d + k := by
  simp only [ownerMap,isLocal,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    ParserGroup.allocation,ParserGroup.parserOwner] at pair
  omega

theorem Borrow.through (h : Borrow cfg S c d way) (room : 200 < k) (flat : solid cfg = true)
    (prefixKept : Kept (ownerMap k c at_ d way) (enter k [.ref c at_] S) U)
    {r q : Nat} {b : List Nat} (pair : ownerMap k c at_ d way r q b) :
    Borrow cfg U q (d+k) way := by
  have free : ∀ r p, ¬ ownerMap k c at_ d way r (d+k) p :=
    fun _ _ pr => mapped_away room h.1 pr rfl
  have cell : enter k [.ref c at_] S (d+k) = push k (S d) := by simp [enter]
  refine ⟨mapped_away room h.1 pair,?_⟩
  rw [(prefixKept _).1 free,cell,push_sub,h.2,Option.map_some]
  simp [push,solid_roots _ flat]

def LibraryAt (cfg : Val) (k : Nat) (w W : World) : Prop :=
  ∀ S c at_ d way, Borrow cfg S c d way → ∀ (r : CallRecord),
    ParserGroup.identify r.name = none → r.Exact w →
    AnswersFrom (ownerMap k c at_ d way) W (enter k [.ref c at_] S) r

theorem Library.borrowed {w W : World} (h : Library k w W) : LibraryAt cfg k w W :=
  fun _ c at_ d way _ r off old => (h c at_ d way r off old).from_start

theorem CarriesAt.answers {invoke : Invoke} {w W : World} {k : Nat} (child : CarriesAt cfg invoke W.call)
    (nested : Nested w invoke) (library : LibraryAt cfg k w W) (room : 200 < k)
    (flat : solid cfg = true) (borrow : Borrow cfg S c d way) {r : CallRecord} (old : r.Exact w) :
    AnswersFrom (ownerMap k c at_ d way) W (enter k [.ref c at_] S) r := by
  cases named : ParserGroup.identify r.name with
  | none => exact library S c at_ d way borrow r named old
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
      intro VS U prefixKept args rel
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
          obtain ⟨Y,put_,ran⟩ := go U q (b++path) _ _ (borrow.through room flat prefixKept pair) seen
          obtain ⟨Z,done,good,kept⟩ := rel.put (ownerMap_fit room) pair (owner_moves stop text chars) wrote
          have eq := Option.some.inj (put_.symm.trans done)
          subst eq
          exact ⟨_,_,ran,same_solid _ value,back ▸ good,kept⟩
    · cases moved

/-- One level of the installed recursion. The body `g` is arbitrary. A run on a
copied owner is all that is needed, over any child parser that has itself been
carried over. -/
theorem CarriesAt.step {invoke : Invoke} {w W : World} {k : Nat} (child : CarriesAt cfg invoke W.call)
    (nested : Nested w invoke) (library : LibraryAt cfg k w W) (room : 200 < k)
    (ops : ∀ c at_ d way, Ops (ownerMap k c at_ d way) w W)
    {g : List Code} (checked : low g = true) {i cs : Val} {pos stop n : Nat} {t : Store}
    (text : solid i = true) (chars : solid cs = true) (value : solid (t 0) = true)
    (ran : run w g n 0 (ParserGroup.frame (owner i cs pos token)) = some t)
    (next : t ParserGroup.parserOwner = owner i cs stop token) (more : Nat)
    (S : Store) (c : Nat) (at_ : List Nat) (d : Nat) (way : List Nat)
    (flat : solid cfg = true) (borrow : Borrow cfg S c d way)
    (held : sub (S c) at_ = some (owner i cs pos (.ref d way))) :
    ∃ Y, put (owner i cs stop (.ref d way)) (S c) at_ = some Y ∧
      (run W g (n+more) 0 (enter k [.ref c at_] S)).bind (finish k) = some (t 0,S.set c Y) := by
  obtain ⟨calls,recorded,exact_⟩ := runCalls_exists ran
  exact owner_call_from room (ops c at_ d way) checked text chars value held recorded rfl next
    (fun r mem => child.answers nested library room flat borrow (exact_ r mem)) more


end RegexRel.OneReader.Relocate
