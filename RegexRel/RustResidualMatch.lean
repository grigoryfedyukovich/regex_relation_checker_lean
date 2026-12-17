module

public import RegexRel.RustAntimirovSearch

@[expose] public section

namespace RegexRel.RustResidualMatch

open RustResidualAlgebra RustResidualFrontier
open RustDerivativeSearch (Limits)

structure Model (K : Type) where
  step : K → Scalar → K
  accept : K → Bool
  dead : K → Bool
  language : K → Language Scalar
  accepts : ∀ k, accept k = true ↔ [] ∈ language k
  rejects : ∀ k, dead k = true → language k = 0
  consumes : ∀ k c, language (step k c) = leftQuotient c (language k)

variable {K : Type}

structure Edge where
  source : Nat
  letter : Scalar
  target : Nat

structure State (K : Type) where
  states : List K
  current : Nat
  cache : List Edge
  generated : Nat

def seed (k : K) : State K := ⟨[k],0,[],0⟩

def keyAt (s : State K) (i : Nat) : Option K := s.states[i]?

def lookup (current : Nat) (c : Scalar) (edges : List Edge) : Option Nat :=
  edges.findSome? (fun e => if e.source = current ∧ e.letter = c then some e.target else none)

theorem lookup_sound (current : Nat) (c : Scalar) (edges : List Edge) (target : Nat)
    (h : lookup current c edges = some target) :
    ∃ e ∈ edges, e.source = current ∧ e.letter = c ∧ e.target = target := by
  obtain ⟨prior,e,later,parts,hs,_⟩ := List.findSome?_eq_some_iff.mp h
  by_cases same : e.source = current ∧ e.letter = c
  · simp only [ite_eq_left same,Option.some.injEq] at hs
    exact ⟨e,by rw [parts]; exact List.mem_append_right _ List.mem_cons_self,same.1,same.2,hs⟩
  · simp [same] at hs

def Good (m : Model K) (s : State K) : Prop :=
  s.states.Nodup ∧ ∀ e ∈ s.cache, ∃ origin : K,
    keyAt s e.source = some origin ∧ keyAt s e.target = some (m.step origin e.letter)

def prefixFrame (s t : State K) : Prop :=
  ∃ added, t.states = s.states ++ added

theorem frameLookup {s t : State K} (h : prefixFrame s t) (i : Nat) (k : K)
    (found : keyAt s i = some k) : keyAt t i = some k := by
  obtain ⟨xs,eq⟩ := h
  unfold keyAt at found ⊢
  rw [eq,List.getElem?_append_left (RustDerivativeSearch.Fifo.get_index_lt found),found]

theorem cache_frame (m : Model K) (s t : State K) (h : prefixFrame s t)
    (ok : Good m s) (hn : t.states.Nodup) (same : t.cache = s.cache) : Good m t := by
  refine ⟨hn,?_⟩
  intro e he
  obtain ⟨src,hs,ht⟩ := ok.2 e (same ▸ he)
  exact ⟨src,frameLookup h _ _ hs,frameLookup h _ _ ht⟩

variable [DecidableEq K]

def findState (states : List K) (key : K) : Option Nat :=
  states.findIdx? (fun r => decide (r = key))

theorem findState_hits (states : List K) (key : K) (i : Nat)
    (h : findState states key = some i) : states[i]? = some key := by
  obtain ⟨inRange,eq,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [decide_eq_true_eq] at eq
  exact List.getElem?_eq_some_iff.mpr ⟨inRange,eq⟩

theorem findState_miss (states : List K) (key : K) :
    findState states key = none ↔ key ∉ states := by
  rw [findState,List.findIdx?_eq_none_iff]
  simp only [decide_eq_false_iff_not]
  exact ⟨fun all hit => all key hit rfl,fun no r hr e => no (e ▸ hr)⟩

def intern (states : List K) (key : K) (cap : Nat) : Option (Nat × List K) :=
  match findState states key with
  | some i => some (i,states)
  | none => if cap ≤ states.length then none else some (states.length,states ++ [key])

theorem intern_refusal (states : List K) (key : K) (cap : Nat) :
    intern states key cap = none ↔ key ∉ states ∧ cap ≤ states.length := by
  cases h : findState states key with
  | none => simp [intern,h,(findState_miss states key).mp h]
  | some i =>
      have atId := findState_hits states key i h
      simp [intern,h,List.mem_iff_getElem?.mpr ⟨i,atId⟩]

theorem intern_hit (states : List K) (key : K) (cap i : Nat) (out : List K)
    (good : states.Nodup) (h : intern states key cap = some (i,out)) :
    out[i]? = some key ∧ out.Nodup ∧ out.toFinset = insert key states.toFinset ∧
      (∃ tail, out = states ++ tail) := by
  cases eq : findState states key with
  | some j =>
      simp only [intern,eq,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have hit := findState_hits states key j eq
      exact ⟨hit,good,(Finset.insert_eq_of_mem (List.mem_toFinset.mpr
        (List.mem_iff_getElem?.mpr ⟨j,hit⟩))).symm,[],(List.append_nil _).symm⟩
  | none =>
      have unseen := (findState_miss states key).mp eq
      by_cases fits : cap ≤ states.length
      · simp [intern,eq,fits] at h
      · simp only [intern,eq,ite_eq_right fits,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨by simp, ?_,?_,[key],rfl⟩
        · exact List.nodup_append.mpr ⟨good,by simp,fun a ha b hb e => unseen ((e.trans
            (List.mem_singleton.mp hb)) ▸ ha)⟩
        · ext a
          simp

/-- The ID cache is checked before computing, interning or allocating a
residual. Its key includes the exact scalar. -/
def advance (m : Model K) (cap : Nat) (s : State K) (c : Scalar) : Option (State K) :=
  match lookup s.current c s.cache with
  | some id => some {s with current := id}
  | none => do
      let current ← keyAt s s.current
      let (id,states) ← intern s.states (m.step current c) cap
      pure {s with states, current := id, cache := ⟨s.current,c,id⟩ :: s.cache}

theorem advances (m : Model K) (cap : Nat) (s : State K) (current : K) (c : Scalar)
    (ready : Good m s) (known : keyAt s s.current = some current) :
    (advance m cap s c = none ↔ m.step current c ∉ s.states ∧ cap ≤ s.states.length) ∧
    ∀ t, advance m cap s c = some t →
      Good m t ∧ keyAt t t.current = some (m.step current c) ∧
        t.states.toFinset = insert (m.step current c) s.states.toFinset ∧
        t.generated = s.generated := by
  cases cached : lookup s.current c s.cache with
  | some id =>
      obtain ⟨e,he,hs,hl,ht⟩ := lookup_sound s.current c s.cache id cached
      obtain ⟨key,found,valid⟩ := ready.2 e he
      rw [hs,known] at found
      obtain rfl := Option.some.inj found
      rw [ht,hl] at valid
      have knownNext := List.mem_iff_getElem?.mpr ⟨id,valid⟩
      refine ⟨by simp [advance,cached,knownNext],?_⟩
      intro t ran
      simp only [advance,cached,Option.some.injEq] at ran
      subst t
      exact ⟨ready,valid,(Finset.insert_eq_of_mem (List.mem_toFinset.mpr knownNext)).symm,rfl⟩
  | none =>
      constructor
      · simp only [advance,cached,known]
        cases interned : intern s.states (m.step current c) cap with
        | none =>
            simp [interned,(intern_refusal _ _ _).mp interned]
        | some pair =>
            obtain ⟨id,states⟩ := pair
            have cannot : ¬ (m.step current c ∉ s.states ∧ cap ≤ s.states.length) := by
              intro no
              have bad := interned.symm.trans ((intern_refusal _ _ _).mpr no)
              cases bad
            simp [interned,cannot]
      · intro t ran
        simp only [advance,cached,known] at ran
        cases interned : intern s.states (m.step current c) cap with
        | none => simp [interned] at ran
        | some pair =>
            obtain ⟨id,states⟩ := pair
            simp [interned] at ran
            obtain rfl := ran
            obtain ⟨arrived,strong,set,growth⟩ :=
              intern_hit s.states (m.step current c) cap id states ready.1 interned
            have frame : prefixFrame s
                {s with states := states,current := id,cache := ⟨s.current,c,id⟩ :: s.cache} := growth
            refine ⟨⟨strong,?_⟩,arrived,set,rfl⟩
            intro e he
            rcases List.mem_cons.mp he with rfl | old
            · exact ⟨current,frameLookup frame _ _ known,arrived⟩
            · obtain ⟨key,source,target⟩ := ready.2 e old
              exact ⟨key,frameLookup frame _ _ source,frameLookup frame _ _ target⟩

inductive Stop where
  | decided (accepts : Bool)
  | timeout
  | stateLimit
  | invalidStorage
  deriving DecidableEq

structure Report (K : Type) where
  stop : Stop
  after : State K

def finish (m : Model K) (s : State K) : Report K :=
  match keyAt s s.current with
  | some k => ⟨.decided (m.accept k),s⟩
  | none => ⟨.invalidStorage,s⟩

/-- Poll before charging each scalar. An interned structural dead state
finishes immediately, and end of input takes no extra clock observation. -/
def walk (m : Model K) (limits : Limits) : List Scalar → State K → Report K
  | [], s => finish m s
  | c :: cs, s =>
      if limits.deadline ≤ limits.clock s.generated then ⟨.timeout,s⟩
      else
        let charged := {s with generated := s.generated + 1}
        match advance m limits.maxStates charged c with
        | none => ⟨.stateLimit,charged⟩
        | some t =>
            match keyAt t t.current with
            | none => ⟨.invalidStorage,t⟩
            | some k =>
                if m.dead k then finish m t else walk m limits cs t

def witness (w : List Scalar) (r : Report K) : Option (List Scalar) :=
  match r.stop with
  | .decided true => some w
  | _ => none

def run (m : Model K) (limits : Limits) (start : K) (w : List Scalar) : Report K :=
  walk m limits w (seed start)

def prefixes (m : Model K) : K → List Scalar → List K
  | s, [] => [s]
  | s, c :: cs => s :: prefixes m (m.step s c) cs

omit [DecidableEq K] in
theorem prefixes_length (m : Model K) (s : K) (w : List Scalar) :
    (prefixes m s w).length = w.length + 1 := by
  induction w generalizing s with
  | nil => rfl
  | cons c cs ih => simp [prefixes,ih]

omit [DecidableEq K] in
theorem prefixes_seed (m : Model K) (s : K) (w : List Scalar) : s ∈ prefixes m s w := by
  cases w <;> simp [prefixes]

def Enough (m : Model K) (lim : Limits) (s : State K) (k : K) (word : List Scalar) : Prop :=
  (s.states.toFinset ∪ (prefixes m k word).toFinset).card ≤ lim.maxStates ∧
    ∀ i < word.length, lim.clock (s.generated + i) < lim.deadline

def Stop.TriedExtra : Stop → Nat
  | .stateLimit => 1
  | _ => 0

structure Contract (m : Model K) (lim : Limits) (s : State K) (k : K)
    (word : List Scalar) (out : Report K) : Prop where
  nodup : out.after.states.Nodup
  visits : ∃ applied ≤ word.length,
    out.after.states.toFinset = s.states.toFinset ∪ (prefixes m k (word.take applied)).toFinset ∧
      out.after.generated = s.generated + applied + out.stop.TriedExtra
  exact : ∀ answer, out.stop = .decided answer → (answer = true ↔ word ∈ m.language k)
  enough : Enough m lim s k word → ∃ answer, out.stop = .decided answer

private theorem oldKey (s : State K) (k : K) (known : keyAt s s.current = some k) :
    k ∈ s.states.toFinset :=
  List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨s.current,known⟩)

private theorem prefix_insert (m : Model K) (s : State K) (k : K) (known : k ∈ s.states.toFinset)
    (c : Scalar) (w : List Scalar) :
    insert (m.step k c) s.states.toFinset ∪ (prefixes m (m.step k c) w).toFinset =
      s.states.toFinset ∪ (prefixes m k (c :: w)).toFinset := by
  have next : m.step k c ∈ (prefixes m (m.step k c) w).toFinset :=
    List.mem_toFinset.mpr (prefixes_seed m _ w)
  ext p
  simp only [Finset.mem_union,Finset.mem_insert,prefixes,List.toFinset_cons]
  constructor
  · rintro ((rfl | here) | here)
    · exact Or.inr (Or.inr next)
    · exact Or.inl here
    · exact Or.inr (Or.inr here)
  · rintro (here | rfl | here)
    · exact Or.inl (Or.inr here)
    · exact Or.inl (Or.inr known)
    · exact Or.inr here

private theorem route_fit (m : Model K) (limits : Limits) (s : State K) (k : K) (c : Scalar)
    (w : List Scalar) (wf : Good m s) (fit : Enough m limits s k (c :: w))
    (fresh : m.step k c ∉ s.states) : s.states.length < limits.maxStates := by
  let target := s.states.toFinset ∪ (prefixes m k (c :: w)).toFinset
  have subset : insert (m.step k c) s.states.toFinset ⊆ target := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | h
    · apply Finset.mem_union_right
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (prefixes_seed m _ w))
    · exact Finset.mem_union_left _ h
  have bound := (Finset.card_le_card subset).trans fit.1
  rw [Finset.card_insert_of_notMem (fun h => fresh (List.mem_toFinset.mp h)),
    List.toFinset_card_of_nodup wf.1] at bound
  omega

theorem walk_contract (m : Model K) (limits : Limits) (s : State K) (k : K)
    (w : List Scalar) (good : Good m s) (known : keyAt s s.current = some k) :
    Contract m limits s k w (walk m limits w s) := by
  induction w generalizing s k with
  | nil =>
      simp only [walk,finish,known]
      refine ⟨good.1,⟨0,Nat.le_refl _,?_,by simp [Stop.TriedExtra]⟩,?_,?_⟩
      · simp [prefixes,oldKey s k known]
      · intro answer h
        cases h
        exact m.accepts k
      · intro _
        exact ⟨m.accept k,rfl⟩
  | cons c cs ih =>
      have inStates := oldKey s k known
      rw [walk]
      split
      next expired =>
        refine ⟨good.1,⟨0,by omega,?_,by simp [Stop.TriedExtra]⟩,?_,?_⟩
        · simp [prefixes,inStates]
        · intro answer h
          cases h
        · intro ready
          have sample := ready.2 0 (by simp)
          simp only [Nat.add_zero] at sample
          exact False.elim (Nat.not_lt_of_ge expired sample)
      next live =>
        let charged : State K := {s with generated := s.generated + 1}
        have tr := advances m limits.maxStates charged k c good known
        change Contract m limits s k (c :: cs) (match advance m limits.maxStates charged c with
          | none => ⟨.stateLimit,charged⟩
          | some t =>
              match keyAt t t.current with
              | none => ⟨.invalidStorage,t⟩
              | some next => if m.dead next then finish m t else walk m limits cs t)
        split
        next refusal =>
          refine ⟨good.1,⟨0,by omega,?_,by simp [charged,Stop.TriedExtra]⟩,?_,?_⟩
          · simp [charged,prefixes,inStates]
          · intro answer h
            cases h
          · intro ready
            obtain ⟨fresh,full⟩ := tr.1.mp refusal
            exact False.elim (Nat.not_le_of_gt (route_fit m limits s k c cs good ready fresh) full)
        next t moved =>
          obtain ⟨hwf,arrived,keys,counter⟩ := tr.2 t moved
          have doneCounter : t.generated = s.generated + 1 := counter
          rw [arrived]
          by_cases dead : m.dead (m.step k c) = true
          · simp only [ite_eq_left dead,finish,arrived]
            have empty := m.rejects (m.step k c) dead
            refine ⟨hwf.1,⟨1,by simp,?_,by simp [doneCounter,Stop.TriedExtra]⟩,?_,?_⟩
            · rw [keys]
              have one := prefix_insert m s k inStates c []
              have e : insert (m.step k c) s.states.toFinset ∪ (prefixes m (m.step k c) []).toFinset =
                  insert (m.step k c) s.states.toFinset := Finset.union_eq_left.mpr (by
                    simp [prefixes])
              rw [e] at one
              simpa only [charged,List.take_succ_cons,List.take_zero] using one
            · intro answer eq
              cases eq
              rw [m.accepts, ← mem_leftQuotient, ← m.consumes, empty]
              simp only [Language.notMem_zero]
            · intro _
              exact ⟨m.accept (m.step k c),rfl⟩
          · simp only [ite_eq_right dead]
            have result := ih t (m.step k c) hwf arrived
            refine ⟨result.nodup,?_,?_,?_⟩
            · obtain ⟨used,within,kept,count⟩ := result.visits
              refine ⟨used+1,by simpa using Nat.succ_le_succ within,?_,?_⟩
              · rw [kept,keys,List.take_succ_cons]
                exact prefix_insert m s k inStates c (cs.take used)
              · rw [count,doneCounter]
                omega
            · intro answer h
              rw [result.exact answer h, m.consumes]
              rfl
            · intro ready
              apply result.enough
              refine ⟨?_,?_⟩
              · rw [keys,prefix_insert m s k inStates c cs]
                exact ready.1
              · intro i hi
                rw [doneCounter,Nat.add_assoc]
                exact ready.2 (1+i) (by simp only [List.length_cons]; omega)

omit [DecidableEq K] in
theorem start_good (m : Model K) (k : K) : Good m (seed k) := by
  refine ⟨by simp [seed],?_⟩
  intro e he
  cases he

theorem interner_match_correct (m : Model K) (lim : Limits) (k : K) (word : List Scalar) :
    let out := run m lim k word
    (∀ answer, out.stop = .decided answer → (answer = true ↔ word ∈ m.language k)) ∧
    (witness word out = some word ↔ out.stop = .decided true) ∧
    (∃ used ≤ word.length, out.after.states.length =
        (prefixes m k (word.take used)).toFinset.card ∧
        out.after.generated = used + out.stop.TriedExtra) ∧
    ((prefixes m k word).toFinset.card ≤ lim.maxStates →
      (∀ i < word.length, lim.clock i < lim.deadline) → ∃ answer, out.stop = .decided answer) := by
  let out := run m lim k word
  have runSpec := walk_contract m lim (seed k) k word (start_good m k) rfl
  refine ⟨runSpec.exact,?_,?_,?_⟩
  · change witness word out = some word ↔ out.stop = .decided true
    cases h : out.stop with
    | decided flag => cases flag <;> simp [witness,h]
    | timeout | stateLimit | invalidStorage => simp [witness,h]
  · obtain ⟨used,within,seen,steps⟩ := runSpec.visits
    have root := List.mem_toFinset.mpr (prefixes_seed m k (word.take used))
    refine ⟨used,within,?_,by simpa [run,seed] using steps⟩
    have length : out.after.states.length = out.after.states.toFinset.card :=
      (List.toFinset_card_of_nodup runSpec.nodup).symm
    rw [length]
    have eq := congrArg Finset.card seen
    simpa [out,run,seed,root] using eq
  · intro space clock
    apply runSpec.enough
    have root := List.mem_toFinset.mpr (prefixes_seed m k word)
    exact ⟨by simpa [seed,root] using space,by simpa [seed] using clock⟩

theorem scalar_cap_bound (m : Model K) (k : K) (w : List Scalar) :
    (prefixes m k w).toFinset.card ≤ w.length + 1 := by
  simpa only [prefixes_length] using List.toFinset_card_le (prefixes m k w)

def brzozowski : Model Reg where
  step := fun r c => derive c r
  accept := nullable
  dead := fun r => decide (r = .null)
  language := Reg.denote
  accepts := nullable_correct
  rejects := fun r h => by rw [of_decide_eq_true h,Reg.denote]
  consumes := fun r c => derive_correct c r

def antimirov : Model RustAntimirovSearch.NormalForm where
  step := fun form c => RustAntimirovSearch.nextForm c form
  accept := fun form => form.val.any nullable
  dead := fun form => form.val.isEmpty
  language := fun form => RustLinearForm.denote form.val
  accepts := RustAntimirovSearch.nullable_form
  rejects := RustAntimirovSearch.empty_language
  consumes := RustAntimirovSearch.next_correct

theorem source_brzozowski (r : RustAstAdapter.Expr) (lim : Limits) (word : List Scalar)
    (answer : Bool) (h : (run brzozowski lim (Reg.fromExpr r) word).stop = .decided answer) :
    answer = true ↔ word ∈ r.denote := by
  have exactResult := (interner_match_correct brzozowski lim (Reg.fromExpr r) word).1 answer h
  simpa only [brzozowski,Reg.fromExpr_correct] using exactResult

theorem source_antimirov (r : RustAstAdapter.Expr) (lim : Limits) (word : List Scalar)
    (answer : Bool)
    (h : (run antimirov lim (RustAntimirovSearch.sourceForm r) word).stop = .decided answer) :
    answer = true ↔ word ∈ r.denote := by
  have exactResult := (interner_match_correct antimirov lim (RustAntimirovSearch.sourceForm r) word).1 answer h
  simpa only [antimirov,RustAntimirovSearch.sourceForm,RustAntimirovSearch.initialForm_denote,
    Reg.fromExpr_correct] using exactResult

end RegexRel.RustResidualMatch
