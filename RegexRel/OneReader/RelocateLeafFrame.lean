import RegexRel.OneReader.RelocateParser
import RegexRel.OneReader.RelocateAtomMap

namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedStack
open ClosedRegistry.ParseFit (push_sub)
open ParserGroup (Owner)
open ClassParser (ownerSlot configSlot ownerValue parserRef)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem solid_field {xs : List Val} (all : solidList xs = true) {i : Nat} {v : Val}
    (at_ : xs[i]? = some v) : solid v = true := by
  induction xs generalizing i with
  | nil => simp at at_
  | cons x xs ih =>
    simp only [solidList, Bool.and_eq_true] at all
    cases i with
    | zero => simpa using (show x = v by simpa using at_) ▸ all.1
    | succ i => exact ih all.2 (by simpa using at_)

theorem solid_sub {v x : Val} {path : List Nat} (good : solid v = true)
    (read : sub v path = some x) : solid x = true := by
  induction path generalizing v with
  | nil => simp only [sub, Option.some.injEq] at read; exact read ▸ good
  | cons i path ih =>
    cases v <;> try cases read
    rename_i tag xs
    simp only [sub, Option.bind_eq_some_iff] at read
    obtain ⟨field,found,seen⟩ := read
    exact ih (solid_field good found) seen

/-- The paired parser and configuration live in the caller. Any further
pairs in this layout belong to the current frame. -/
structure LeafPairing (ρ : Map) (k c : Nat) (at_ : List Nat) (d : Nat) (way : List Nat) : Prop where
  fit : ρ.Fit
  fixed : ∀ r, isLocal r = true → ρ r r []
  parser : ρ ownerSlot (c+k) at_
  config : ρ configSlot (d+k) way
  caller : ∀ r q p, ρ r (q+k) p → q = c ∨ q = d

variable {ρ : Map} {k c d : Nat} {at_ way : List Nat}

theorem atomPairing (room : 200 < k) (apart : c ≠ d) : LeafPairing (atomMap k c at_ d way) k c at_ d way := by
  refine ⟨atomMap_fit room apart, atomMap_local, atomMap_owner, atomMap_config, ?_⟩
  rintro r q p (⟨inside,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩)
  · have := atom_local_lt room inside; omega
  · exact Or.inl (Nat.add_right_cancel h)
  · exact Or.inr (Nat.add_right_cancel h)

theorem paired_owner (config : ρ configSlot (d+k) way) (input : String) (pos : Nat) :
    Same ρ (ownerValue input pos) (Owner input pos (.ref (d+k) way)) := by
  change Same _ (Owner input pos (.ref configSlot [])) _
  rw [owner_eq, owner_eq]
  exact .node _ (.cons (.str _) (.cons (same_solid _ (charList_solid input))
    (.cons (.nat _) (.cons (by simpa using Same.ref [] config) .nil))))

theorem paired_owner_back_exact
    (whereConfig : ∀ q p, ρ configSlot q p → q = d+k ∧ p = way)
    {input : String} {pos : Nat} {V : Val}
    (same : Same ρ (ownerValue input pos) V) : V = Owner input pos (.ref (d+k) way) := by
  change Same _ (Owner input pos (.ref configSlot [])) V at same
  rw [owner_eq] at same ⊢
  cases same with
  | node _ fields =>
    obtain _ | ⟨a,_ | ⟨b,_ | ⟨n,_ | ⟨cfg,last⟩⟩⟩⟩ := fields
    cases a
    cases n
    cases last
    rw [solid_same (charList_solid input) b]
    cases cfg with
    | ref _ pair =>
      obtain ⟨rfl,rfl⟩ := whereConfig _ _ pair
      simp [owner]

theorem paired_owner_back (fit : ρ.Fit) (config : ρ configSlot (d+k) way)
    {input : String} {pos : Nat} {V : Val} (same : Same ρ (ownerValue input pos) V) :
    V = Owner input pos (.ref (d+k) way) :=
  paired_owner_back_exact (fun _ _ pair => fit.one pair config) same

def leafOperand (args : List Val) (j : Nat) : Val :=
  if j = 0 then .released else (args[j-1]?).getD .released

theorem enter_tail (k : Nat) (args : List Val) (S : Store) (q : Nat) :
    enter k args S (q+k) = push k (S q) := by simp [enter]

theorem atom_enter {S s : Store} {cfg : Val} {input : String} {pos : Nat} {extra : List Val}
    (room : 200 < k) (cfgSolid : solid cfg = true) (extras : solidList extra = true)
    (cfgHeld : sub (S d) way = some cfg)
    (held : sub (S c) at_ = some (Owner input pos (.ref d way)))
    (oldOwner : s ownerSlot = ownerValue input pos) (oldCfg : s configSlot = cfg)
    (locals : ∀ r, isLocal r = true → s r = leafOperand (parserRef :: extra) r) :
    Rel (atomMap k c at_ d way) s (enter k (.ref c at_ :: extra) S) := by
  rintro r q p (⟨loc,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
  · refine ⟨_,rfl,?_⟩
    have small := atom_local_lt room loc
    have value : enter k (.ref c at_ :: extra) S q = push k (leafOperand (.ref c at_ :: extra) q) := by
      simp only [enter, small, ↓reduceIte, leafOperand]
      split <;> rfl
    rw [value,locals q loc]
    rcases q with _ | _ | q
    · exact .released
    · simpa [leafOperand,parserRef,push,changeRoots,up] using (Same.ref [] (atomMap_owner (k := k)))
    · cases arg : extra[q]? with
      | none => simp [leafOperand,arg,push,changeRoots]; exact .released
      | some v =>
        have flat := solid_field extras arg
        simpa [leafOperand,arg,push,solid_roots _ flat] using (same_solid (atomMap k c at_ d way) flat)
  · refine ⟨Owner input pos (.ref (d+k) way),?_,?_⟩
    · rw [enter_tail,push_sub,held,Option.map_some,owner_eq,push_owner pos rfl (charList_solid input)]
      rfl
    · rw [oldOwner]
      exact paired_owner atomMap_config input pos
  · refine ⟨cfg,?_,?_⟩
    · rw [enter_tail,push_sub,cfgHeld,Option.map_some]
      simp [push,solid_roots _ cfgSolid]
    · rw [oldCfg]
      exact same_solid _ cfgSolid

theorem kept_put {S T : Store} {r q : Nat} {p : List Nat} {v : Val}
    (kept : Kept ρ S T) (pair : ρ r q p) (seen : sub (T q) p = some v) :
    put v (S q) p = some (T q) := by
  obtain ⟨x,wrote⟩ := (kept q).2 r p pair
  have same := Option.some.inj ((sub_put wrote).symm.trans seen)
  simpa [same] using wrote

/-- Relocate a checked borrowed-parser body and restore the full caller. -/
theorem paired_frame_run {w W : World} {g : List Code} {n oldRoot : Nat}
    {S init s t : Store} {records : List CallRecord} {cfg : Val} {input : String} {pos stop : Nat}
    (fit : ρ.Fit) (retPair : ρ 0 0 []) (parserPair : ρ oldRoot (c+k) at_)
    (configPair : ρ configSlot (d+k) way)
    (covered : ∀ r q p, ρ r (q+k) p → q = c ∨ q = d)
    (ops : Ops ρ w W) (code : ∀ c ∈ g, Code.Fixed ρ c) (start : Rel ρ s init)
    (tail : ∀ q, init (q+k) = push k (S q))
    (cfgSolid : solid cfg = true) (value : solid (t 0) = true)
    (cfgHeld : sub (S d) way = some cfg)
    (held : sub (S c) at_ = some (Owner input pos (.ref d way)))
    (ran : runCalls w g n 0 s = some (t,records))
    (next : t oldRoot = ownerValue input stop) (cfgKept : t configSlot = cfg)
    (answers : ∀ r ∈ records, Answers ρ W r) (more : Nat) :
    ∃ Y, put (Owner input stop (.ref d way)) (S c) at_ = some Y ∧
      (run W g (n+more) 0 init).bind (finish k) = some (t 0,S.set c Y) := by
  obtain ⟨T,done,rel,kept⟩ := run_moves fit ops code start ran answers
  obtain ⟨V,seen,same⟩ := rel 0 0 [] retPair
  have result : T 0 = t 0 := (Option.some.inj seen).trans (solid_same value same)
  obtain ⟨O,seenO,sameO⟩ := rel _ _ _ parserPair
  rw [next] at sameO
  rw [paired_owner_back fit configPair sameO] at seenO
  obtain ⟨C,seenC,sameC⟩ := rel _ _ _ configPair
  rw [cfgKept] at sameC
  rw [solid_same cfgSolid sameC] at seenC
  obtain ⟨Y,wrote,_⟩ := put_some held (Owner input stop (.ref d way))
  have pushOwner : push k (Owner input stop (.ref d way)) = Owner input stop (.ref (d+k) way) := by
    rw [owner_eq, owner_eq, push_owner stop rfl (charList_solid input)]
  have owner_cell : T (c+k) = push k Y := by
    have put_ := kept_put kept parserPair seenO
    rw [tail, ← pushOwner, push_put wrote] at put_
    exact (Option.some.inj put_).symm
  have cfg_cell : T (d+k) = push k (S d) := by
    have put_ := kept_put kept configPair seenC
    have cfgSeen : sub (push k (S d)) way = some cfg := by
      rw [push_sub,cfgHeld,Option.map_some]
      simp [push,solid_roots _ cfgSolid]
    rw [tail, put_same cfgSeen] at put_
    exact (Option.some.inj put_).symm
  have caller : parent k T = S.set c Y := by
    funext q
    by_cases own : q = c
    · subst own
      simp [parent,owner_cell,Store.set]
    by_cases conf : q = d
    · subst conf
      simp [parent,cfg_cell,Store.set,own]
    have free : ∀ r p, ¬ ρ r (q+k) p := fun r p pair =>
      (covered r q p pair).elim own conf
    simp [parent,(kept (q+k)).1 free,tail,Store.set,own]
  exact ⟨Y,wrote,by
    rw [run_more done more,Option.bind_some]
    simp [finish,result,pop,solid_roots _ value,caller]⟩

theorem leaf_frame_run {w W : World} {g : List Code} {n : Nat}
    {S init s t : Store} {records : List CallRecord} {cfg : Val} {input : String} {pos stop : Nat}
    (pairing : LeafPairing ρ k c at_ d way)
    (ops : Ops ρ w W) (code : low g = true) (start : Rel ρ s init)
    (tail : ∀ q, init (q+k) = push k (S q))
    (cfgSolid : solid cfg = true) (value : solid (t 0) = true)
    (cfgHeld : sub (S d) way = some cfg)
    (held : sub (S c) at_ = some (Owner input pos (.ref d way)))
    (ran : runCalls w g n 0 s = some (t,records))
    (next : t ownerSlot = ownerValue input stop) (cfgKept : t configSlot = cfg)
    (answers : ∀ r ∈ records, Answers ρ W r) (more : Nat) :
    ∃ Y, put (Owner input stop (.ref d way)) (S c) at_ = some Y ∧
      (run W g (n+more) 0 init).bind (finish k) = some (t 0,S.set c Y) :=
  paired_frame_run pairing.fit (pairing.fixed 0 (by decide)) pairing.parser pairing.config pairing.caller
    ops (low_fixed pairing.fixed code) start tail cfgSolid value cfgHeld held ran next cfgKept answers more

end RegexRel.OneReader.Relocate
