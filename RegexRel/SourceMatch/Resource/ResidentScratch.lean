module

public import RegexRel.SourceRelation.Checked.ResourcePlan
public import RegexRel.SourceMatch.Resource.BuiltinStorage

/-! Deep storage for the two residual workers. Keys are charged by their
constructor encodings, partial plans by actual constructor occurrences,
and tables by their separate row and capacity policy. Sharing may only
decrease the occurrence charge. The bounds include old and new buffers.
The encoded plan charges one word per compiled node in addition to the
plan payload. Auxiliary DAG visitor sets, physical layouts,
allocation success, native stack frames and asynchronous
service effects remain external to the model. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ResidentScratch

open Deep (words payload branch_words member_words payload_cons mk_concat)
open Deep.Partial (planWords listWords)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (Plan NormalReg NormalForm norm_concat_children)
open MatchRelD2MirDerivative (callKeys normal_call_smaller)
open MatchRelD3MirPartial (RecursiveCalls collect normalizedSuffix concat_suffix_exact pinnedControl)
open MatchRelD3MirRawConstruct (computeRaw runRaw rawRecursiveCalls raw_recursive_frame_exact
  inspectedMemo inspectedModel capturedRaw many thenAll union tag)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD2MirRegLeaves (captured_nullable_exact)
open RustResidualFrontier (nullable derive)

theorem positive (r : Reg) : 0 < words r := by
  cases r <;> simp [words,Reg.orderKey]

theorem star_words (r : Reg) : words (.star r) = words r + 1 := by
  simp [words,Reg.orderKey]

/-- The packed suffix may grow by two header words, paid for by the
outer concatenation. The sum of the immediate child sizes never grows. -/
theorem child_width (r : Reg) :
    payload (callKeys r) ≤ words r ∧ ∀ k ∈ callKeys r, words k < words r := by
  cases r with
  | null | eps | atom => simp [callKeys,payload]
  | star k => simp [callKeys,star_words,payload]
  | alt parts =>
    rw [callKeys,(branch_words parts).2]
    exact ⟨by omega,fun k h => by have := member_words h; omega⟩
  | concat parts =>
    cases parts with
    | nil => simp [callKeys,payload]
    | cons k rest =>
      have := positive k
      have tail := mk_concat rest
      rw [callKeys,(branch_words _).1,payload_cons]
      split
      · rw [payload_cons,payload_cons]
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        refine ⟨by simp [payload] at *; omega,?_⟩
        rintro _ (rfl | rfl) <;> omega
      · simp [payload]; omega

/-- Potential for one fully copied raw partial plan, before Rc sharing. -/
def square (r : Reg) := 5 * words r * words r
def squares (xs : List Reg) := (xs.map square).sum

theorem squares_le (xs : List Reg) (n : Nat) (bounded : ∀ k ∈ xs, words k ≤ n) :
    squares xs ≤ 5 * n * payload xs := by
  induction xs with
  | nil => simp [squares,payload]
  | cons k ks ih =>
    have head := Nat.mul_le_mul_right (words k) (Nat.mul_le_mul_left 5 (bounded k List.mem_cons_self))
    rw [payload_cons,Nat.mul_add]
    exact Nat.add_le_add head (ih (fun r h => bounded r (List.mem_cons_of_mem _ h)))

theorem reserve_children (r : Reg) :
    4 + words r + squares (callKeys r) ≤ square r := by
  obtain ⟨sum,each⟩ := child_width r
  have pos := positive r
  have less := (squares_le _ (words r - 1) (fun k h => by have := each k h; omega)).trans
    (Nat.mul_le_mul_left _ sum)
  have eq : 5 * (words r - 1) * words r + 5 * words r = square r := by
    rw [← Nat.add_mul,show 5 * (words r - 1) + 5 = 5 * words r by omega]
    rfl
  omega

theorem many_le (xs : List Plan) :
    planWords (many capturedRaw xs) ≤ 2 + listWords xs := by
  have filtered : listWords (xs.filter (fun x => decide (tag x ≠ capturedRaw.groupEmpty))) ≤
      listWords xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [List.filter_cons,listWords]
      split
      · rw [listWords]; omega
      · omega
  unfold many
  generalize xs.filter _ = kept at *
  cases kept with
  | nil => simp [planWords]; omega
  | cons x xs =>
    cases xs with
    | nil => change planWords x ≤ _; rw [listWords] at filtered; omega
    | cons => rw [planWords]; omega

theorem union_le (a b : Plan) :
    planWords (union capturedRaw a b) ≤ 1 + planWords a + planWords b := by
  unfold union
  split
  · omega
  split
  · omega
  · rw [planWords]

theorem then_le (a : Plan) (r : NormalReg) :
    planWords (thenAll capturedRaw a r) ≤ 1 + planWords a + words r.val := by
  unfold thenAll
  split
  · rw [planWords]; omega
  split
  · omega
  split
  · rw [planWords]; omega
  · rw [planWords]

def Shaped (a : FormMemo) : Prop :=
  ∀ e ∈ a, planWords e.value ≤ square e.key.1.val

theorem collect_shaped (calls : RecursiveCalls FormMemo) (c : Scalar)
    (xs : List Reg) (normal : ∀ k ∈ xs, k.Normal) (a : FormMemo) (ok : Shaped a)
    (bound : ∀ child : NormalReg, child.val ∈ xs → ∀ t, Shaped t →
      let pair := calls.call t child c
      planWords pair.1 ≤ square child.val ∧ Shaped pair.2) :
    let pair := collect calls c xs normal a
    listWords pair.1 ≤ squares xs ∧ Shaped pair.2 := by
  induction xs generalizing a with
  | nil => simp only [collect,listWords,squares,List.map_nil,List.sum_nil,le_refl,true_and]; exact ok
  | cons k ks ih =>
    let first : NormalReg := ⟨k,normal _ List.mem_cons_self⟩
    obtain ⟨size,shape⟩ := bound first List.mem_cons_self a ok
    obtain ⟨later,done⟩ := ih (fun r h => normal r (List.mem_cons_of_mem _ h)) _ shape
      (fun child h => bound child (List.mem_cons_of_mem _ h))
    simp only [collect,listWords]
    exact ⟨Nat.add_le_add size later,done⟩

theorem miss_shaped (calls : RecursiveCalls FormMemo) (c : Scalar)
    (key : NormalReg) (a : FormMemo) (ok : Shaped a)
    (bound : ∀ child : NormalReg, child.val ∈ callKeys key.val → ∀ t, Shaped t →
      let pair := calls.call t child c
      planWords pair.1 ≤ square child.val ∧ Shaped pair.2) :
    let pair := computeRaw pinnedControl calls a key c
    planWords pair.1 ≤ square key.val ∧ Shaped pair.2 := by
  obtain ⟨key,normal⟩ := key
  have space := reserve_children key
  cases key with
  | null | eps =>
    refine ⟨?_,ok⟩
    simp only [computeRaw,MatchRelD3MirRawConstruct.empty,planWords]
    omega
  | atom rs =>
    simp only [computeRaw]
    split
    · refine ⟨?_,ok⟩
      rw [show MatchRelD3MirRawConstruct.singleton capturedRaw ⟨.eps,.eps⟩ = .leaf ⟨.eps,.eps⟩ from rfl,planWords]
      rw [show words (Reg.eps) = 1 by simp [words,Reg.orderKey]]
      omega
    · refine ⟨?_,ok⟩
      simp only [MatchRelD3MirRawConstruct.empty,planWords]
      omega
  | alt parts =>
    obtain ⟨h,last⟩ := collect_shaped calls c parts (RustAntimirovSearch.norm_alt_children _ normal) a ok bound
    refine ⟨((many_le _).trans (Nat.add_le_add_left h _)).trans ?_,last⟩
    change 2 + squares parts ≤ square (.alt parts)
    rw [callKeys] at space
    omega
  | star k =>
    let child : NormalReg := ⟨k,RustAntimirovSearch.norm_star_body k normal⟩
    obtain ⟨childSize,last⟩ := bound child (by simp [callKeys,child]) a ok
    simp only [computeRaw]
    refine ⟨(then_le _ _).trans ?_,last⟩
    change 1 + planWords (calls.call a child c).1 + words (.star k) ≤ square (.star k)
    simp only [callKeys,squares,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, Nat.add_zero] at space
    change planWords (calls.call a child c).1 ≤ square k at childSize
    omega
  | concat parts =>
    cases parts with
    | nil =>
      refine ⟨?_,ok⟩
      simp only [computeRaw,MatchRelD3MirRawConstruct.empty,planWords]
      omega
    | cons head rest =>
      let children := norm_concat_children (head :: rest) normal
      let first : NormalReg := ⟨head,children _ List.mem_cons_self⟩
      let tail := normalizedSuffix rest (fun r present => children _ (List.mem_cons_of_mem _ present))
      have tailKey : tail.val = Reg.mkConcat rest := concat_suffix_exact rest
      have tailCost := mk_concat rest
      have parent := (branch_words (head :: rest)).1
      rw [payload_cons] at parent
      obtain ⟨firstSize,firstOk⟩ := bound first (by simp [callKeys,first]) a ok
      change planWords (calls.call a first c).1 ≤ square head at firstSize
      simp only [computeRaw,captured_nullable_exact]
      by_cases branch : nullable head = true
      · obtain ⟨right,last⟩ := bound tail (by simp [callKeys,tailKey,branch]) _ firstOk
        rw [tailKey] at right
        simp only [branch,ite_true]
        refine ⟨(union_le _ _).trans ?_,last⟩
        change 1 + planWords (thenAll capturedRaw (calls.call a first c).1 tail) +
          planWords (calls.call (calls.call a first c).2 tail c).1 ≤ _
        have left := then_le (calls.call a first c).1 tail
        rw [tailKey] at left
        simp only [callKeys,squares,branch,ite_true,List.map_cons,List.map_nil,List.sum_cons,
          List.sum_nil,Nat.add_zero] at space
        omega
      · simp only [ite_eq_right branch]
        refine ⟨(then_le _ _).trans ?_,firstOk⟩
        simp only [callKeys,squares,ite_eq_right branch,List.map_cons,List.map_nil,List.sum_cons,
          List.sum_nil,Nat.add_zero] at space
        change 1 + planWords (calls.call a first c).1 + words tail.val ≤ _
        rw [tailKey]; omega

/-- Unlike extensional validity, this invariant bounds the actual raw
tree in every occupied memo row. It also holds for arbitrary collisions. -/
theorem raw_shaped (hash : TermKey → UInt64) (c : Scalar) (key : NormalReg)
    (a : FormMemo) (ok : Shaped a) :
    let pair := (rawRecursiveCalls hash).call a key c
    planWords pair.1 ≤ square key.val ∧ Shaped pair.2 := by
  rw [raw_recursive_frame_exact]
  cases hit : RustResidualCache.lookup hash (key,c) a with
  | some plan =>
    obtain ⟨e,h,_,hk,hv⟩ := MatchRelD1Hash.hit_witness hash (key,c) a plan hit
    have size := ok e h
    rw [hk,hv] at size
    simp only [runRaw,hit]
    exact ⟨size,ok⟩
  | none =>
    obtain ⟨size,last⟩ := miss_shaped (rawRecursiveCalls hash) c key a ok
      (fun child present t valid => raw_shaped hash c child t valid)
    simp only [runRaw,hit]
    refine ⟨size,?_⟩
    intro e h
    rcases List.mem_cons.mp h with rfl | tail
    · exact size
    · exact last _ tail
termination_by sizeOf key.val
decreasing_by exact (normal_call_smaller key.property present).2

def grouped (hash : TermKey → UInt64) (c : Scalar) (f : NormalForm) (a : FormMemo) :=
  many capturedRaw (collect (rawRecursiveCalls hash) c f.val f.property a).1

theorem form_shaped (hash : TermKey → UInt64) (f : NormalForm) (c : Scalar) (a : FormMemo)
    (ok : Shaped a) :
    planWords (grouped hash c f a) ≤ 2 + squares f.val ∧
    Shaped ((inspectedMemo hash).resolve a f c).2 := by
  obtain ⟨size,last⟩ := collect_shaped (rawRecursiveCalls hash) c f.val f.property a ok
    (fun child _ t valid => raw_shaped hash c child t valid)
  exact ⟨(many_le _).trans (Nat.add_le_add_left size _),last⟩

open RustResidualMatch (Model)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD1MirInit (Worker EdgeKey)
open MatchRelD3MirAntimirov (Config)
open MatchSource (Samples)
open RustPublicParsedMatch (sourceWord)
open Residual (Key Certificate Rule Tables Journal)

theorem zero_cost (m : Model K) (start : K) (ls : List Scalar) :
    Deep.prefixCost m (fun _ _ => 0) start ls = 0 := by
  induction ls generalizing start with
  | nil => rfl
  | cons _ _ ih => simp [Deep.prefixCost,ih]

theorem certificate_shaped {hash : TermKey → UInt64} {f : NormalForm} {input : String}
    {cfg : Config} {samples : Samples} {limit : Nat} {out : Residual.Result NormalForm FormMemo}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f input cfg samples limit out) : Shaped out.memo := by
  classical
  let debt := fun a : FormMemo => if Shaped a then 0 else 1
  have inv := Deep.certificate_payload cert debt (by simp [debt,Shaped])
    (fun _ _ => 0) (by
      intro a key c _ _
      by_cases good : Shaped a
      · simp [debt,good,(form_shaped hash key c a good).2]
      · simp [debt,good]; split <;> omega)
  rw [zero_cost] at inv
  by_contra fail
  simp [debt,fail] at inv

def copied : FormMemo → Nat
  | [] => 0
  | e :: rest => 2 + words e.key.1.val + planWords e.value + copied rest

theorem plan_charge (a : FormMemo) (n : Nat) (ok : Shaped a) (small : Deep.Partial.potential a ≤ n) :
    copied a ≤ (1 + 5*n) * Deep.Partial.potential a := by
  induction a with
  | nil => simp [copied,Deep.Partial.potential]
  | cons e rest ih =>
    have term := ok e List.mem_cons_self
    have prior := ih (fun x h => ok x (List.mem_cons_of_mem _ h))
      (by rw [Deep.Partial.potential] at small; omega)
    rw [Deep.Partial.potential,Deep.Partial.entryCost] at small
    unfold square at term
    have paid := term.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (show words e.key.1.val ≤ n by omega)))
    rw [copied,Deep.Partial.potential,Nat.mul_add]
    apply Nat.add_le_add _ prior
    rw [Deep.Partial.entryCost,Nat.add_mul,one_mul]
    have extend := Nat.mul_le_mul_left (5*n) (show words e.key.1.val ≤
      Deep.Partial.entryCost e.key.2 e.key.1.val by unfold Deep.Partial.entryCost; omega)
    unfold Deep.Partial.entryCost at extend
    omega


/-! Reachable state and ID payload, including all non-decision returns. -/
open RustResidualMatch (Good State keyAt walk advance finish seed)
open MatchRelE2 (idealKeys)
variable {K J V : Type}

theorem state_domain [DecidableEq K] (m : Model K) (lim : RustDerivativeSearch.Limits)
    (word : List Scalar) (s : State K) (k : K) (good : Good m s)
    (present : keyAt s s.current = some k) :
    ∀ key ∈ (walk m lim word s).after.states, key ∈ s.states ∨ key ∈ idealKeys m k word := by
  induction word generalizing s k with
  | nil =>
    simp only [walk,finish,present]
    exact fun _ h => Or.inl h
  | cons c cs ih =>
    rw [walk]
    split
    · exact fun _ h => Or.inl h
    dsimp only
    cases moved : advance m lim.maxStates {s with generated := s.generated + 1} c with
    | none => exact fun _ h => Or.inl h
    | some t =>
      obtain ⟨wf,found,added,_⟩ :=
        (RustResidualMatch.advances m lim.maxStates {s with generated := s.generated + 1}
          k c good present).2 _ moved
      change t.states.toFinset = insert (m.step k c) s.states.toFinset at added
      have step (key : K) (h : key ∈ t.states) : key ∈ s.states ∨ key = m.step k c := by
        have mem := List.mem_toFinset.mpr h
        rw [added,Finset.mem_insert,List.mem_toFinset] at mem
        exact mem.symm
      simp only [found,MatchRelE2.attempted_cons]
      split
      · intro key member
        simp only [finish,found] at member
        rcases step key member with old | rfl
        · exact Or.inl old
        · exact Or.inr (by simp)
      · intro key member
        rcases ih t (m.step k c) wf found key member with old | later
        · rcases step key old with prev | eq
          · exact Or.inl prev
          · subst key
            exact Or.inr (List.mem_cons_of_mem _ (List.mem_toFinset.mp
              (MatchRelE2.initial_key_counted m (m.step k c) cs).1))
        · exact Or.inr (List.mem_cons_of_mem _ later)

variable [DecidableEq K] [DecidableEq J] {m : Model K}
  {ops : PrivateMemo m (Residual.Memo J V)} {worker : Worker} {inner : Key K}
  {outer : Key EdgeKey} {rule : Rule ops} {start : K} {input : String} {cfg : Config}
  {samples : Samples} {limit : Nat} {out : Residual.Result K (Residual.Memo J V)}

theorem resident_keys
    (cert : Certificate worker inner outer rule start input cfg samples limit out)
    (measure : K → Nat) :
    let ceiling := keyMaximum m measure start (sourceWord input)
    (∀ k ∈ out.live.store.states, measure k ≤ ceiling) ∧
    (∀ e ∈ out.live.store.ids.toList, measure e.key ≤ ceiling) := by
  obtain ⟨edges,_,report⟩ := cert.report
  have keys := congrArg (fun r => r.after.states) report
  have all (k : K) (h : k ∈ out.live.store.states) :
      measure k ≤ keyMaximum m measure start (sourceWord input) := by
    change out.live.store.states =
      (RustResidualMatch.run m _ start (sourceWord input)).after.states at keys
    rw [keys] at h
    apply ideal_key_bound
    rcases state_domain m _ _ (seed start) start (RustResidualMatch.start_good m start)
      rfl k h with first | later
    · have eq : k = start := List.mem_singleton.mp first
      subst k
      exact List.mem_toFinset.mp (MatchRelE2.initial_key_counted _ _ _).1
    · exact later
  refine ⟨all,?_⟩
  intro e h
  have read := (cert.last.ids.read e h).2
  have found := (cert.tables e.key).symm.trans read
  exact all _ (List.mem_iff_getElem?.mpr ⟨_, RustResidualMatch.findState_hits _ _ _ found⟩)

omit [DecidableEq K] in
theorem writes_keep {hash : J → UInt64} {cap : Nat} {a b : Tables K J V}
    (tail : Journal inner outer hash cap a b) :
    a.states.Sublist b.states ∧ a.ids.toList.Sublist b.ids.toList ∧ a.memo.Sublist b.memo := by
  induction tail with
  | nil => exact ⟨List.Sublist.refl _,List.Sublist.refl _,List.Sublist.refl _⟩
  | add _ step ih =>
    obtain ⟨s,i,t⟩ := ih
    cases step with
    | cache => exact ⟨s,i,.cons _ t⟩
    | push => exact ⟨s.trans (List.sublist_append_left ..),i,t⟩
    | bind =>
      simp only [Residual.Key.put,Array.toList_push]
      exact ⟨s,i.trans (List.sublist_append_left ..),t⟩
    | publish => exact ⟨s,i,t⟩

open MatchRelD2Steps (Memo MemoKey)
open RustResidualMatch (brzozowski)
open MatchRelD1MirInit (antimirovInitial)

/-- Distinguish ownership of an ID's key and duplication during
relocation. Moving pointers does not duplicate the underlying arrays.
The byte rate prices one encoded structural word, including its selected
implementation overhead. It is an explicit layout parameter. -/
structure Layout where
  vec : Policy
  table : Policy
  rate : Nat
  copyIDs : Bool
  copyMove : Bool

def duplicate (copy : Bool) (n : Nat) := if copy then 2*n else n

theorem duplicate_mono (copy : Bool) {n m : Nat} (h : n ≤ m) :
    duplicate copy n ≤ duplicate copy m := by
  unfold duplicate
  split <;> omega

structure Budget where
  rows : Rows
  key : Nat
  memo : Nat
  scratch : Nat

def Budget.bytes (b : Budget) (w : Worker) (l : Layout) :=
  b.rows.bytes w l.vec l.table + l.rate *
    (duplicate l.copyMove (duplicate l.copyIDs (b.rows.states * b.key) + b.memo) + b.scratch)

def liveWords (copyIDs : Bool) (measure : K → Nat) (amount : Residual.Memo J V → Nat)
    (t : Tables K J V) :=
  (t.states.map measure).sum + (if copyIDs then (t.ids.toList.map (fun e => measure e.key)).sum
    else 0) + amount t.memo

theorem list_budget {A : Type} (f : A → Nat) (xs : List A) (n r : Nat)
    (point : ∀ x ∈ xs, f x ≤ n) (count : xs.length ≤ r) : (xs.map f).sum ≤ r*n := by
  refine le_trans ?_ (Nat.mul_le_mul_right n count)
  clear count
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_comm]
    exact Nat.add_le_add (ih (fun k h => point k (List.mem_cons_of_mem _ h))) (point x List.mem_cons_self)

theorem owned_mono {a b : Memo} (h : a.Sublist b) : Deep.owned a ≤ Deep.owned b := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => rw [Deep.owned]; omega
  | cons_cons _ _ ih => rw [Deep.owned,Deep.owned]; omega

theorem copied_mono {a b : FormMemo} (h : a.Sublist b) : copied a ≤ copied b := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => rw [copied]; omega
  | cons_cons _ _ ih => rw [copied,copied]; omega

omit [DecidableEq K] in
def Fits (worker : Worker) (inner : Key K) (outer : Key EdgeKey) (hash : J → UInt64)
    (cap : Nat) (last : Tables K J V) (measure : K → Nat) (amount : Residual.Memo J V → Nat)
    (b : Budget) : Prop :=
  ∀ t, Journal inner outer hash cap t last → b.rows.Covers t ∧
    ∀ (l : Layout) (buffer : b.rows.Buffers l.vec l.table) (extra : Nat), extra ≤ b.scratch →
    buffer.bytes worker + l.rate * (duplicate l.copyMove (liveWords l.copyIDs measure amount t)
      + extra) ≤ b.bytes worker l

theorem every_write
    (cert : Certificate worker inner outer rule start input cfg samples limit out)
    (measure : K → Nat) (amount : Residual.Memo J V → Nat) (b : Budget)
    (covers : b.rows.Covers (Residual.tables out.live out.memo))
    (keys : keyMaximum m measure start (sourceWord input) ≤ b.key)
    (memo : amount out.memo ≤ b.memo)
    (mono : ∀ {x y}, x.Sublist y → amount x ≤ amount y) :
    Fits worker inner outer rule.hash cfg.cap (Residual.tables out.live out.memo) measure amount b := by
  intro t tail
  have row := Rows.Covers.before tail covers
  obtain ⟨state,ids,sub⟩ := writes_keep tail
  obtain ⟨a,c⟩ := resident_keys cert measure
  refine ⟨row,?_⟩
  intro l buffer extra h
  have states := list_budget measure t.states b.key b.rows.states
    (fun key member => (a key (state.subset member)).trans keys) row.state
  have names := list_budget (fun e => measure e.key) t.ids.toList b.key b.rows.states
    (fun e member => (c e (ids.subset member)).trans keys) (by simpa using row.ids)
  apply Nat.add_le_add (buffer.bound _) (Nat.mul_le_mul_left _ (Nat.add_le_add _ h))
  apply duplicate_mono
  apply Nat.add_le_add _ ((mono sub).trans memo)
  unfold duplicate
  split <;> omega

/-! Local constructor arguments at each normalized derivative miss.
For concatenations the suffix builder and the two result builders can
have distinct, overlapping lifetimes. -/
def windows (c : Scalar) : Reg → List (List Reg)
  | .concat (head :: rest) =>
    let tail := Reg.mkConcat rest
    let left := Reg.mkConcat [derive c head,tail]
    rest :: [derive c head,tail] :: if nullable head then [[left,derive c tail]] else []
  | .alt xs => [xs.map (derive c)]
  | .star k => [[derive c k,.star k]]
  | _ => []

theorem squares_map (xs : List Reg) (c : Scalar)
    (h : ∀ k ∈ xs, words (derive c k) ≤ square k) :
    payload (xs.map (derive c)) ≤ squares xs := by
  induction xs with
  | nil => exact le_rfl
  | cons k ks ih =>
    exact Nat.add_le_add (h k List.mem_cons_self)
      (ih (fun x p => h x (List.mem_cons_of_mem _ p)))

theorem width_step (c : Scalar) (r : Reg) (normal : r.Normal)
    (recs : ∀ child ∈ callKeys r, words (derive c child) ≤ square child) :
    words (derive c r) ≤ square r ∧ ∀ xs ∈ windows c r, payload xs ≤ square r := by
  have room := reserve_children r
  have empty : payload [] = 0 := rfl
  have zero : words .null = 1 := by simp [words,Reg.orderKey]
  have one : words .eps = 1 := by simp [words,Reg.orderKey]
  cases r with
  | null | eps =>
    simp only [derive,RustResidualFrontier.deriveWith,windows,List.not_mem_nil,zero]
    exact ⟨by omega, fun _ h => False.elim h⟩
  | atom rs =>
    refine ⟨?_, by simp [windows]⟩
    simp only [derive,RustResidualFrontier.deriveWith]
    split <;> omega
  | alt xs =>
    rw [callKeys] at recs room
    have h := squares_map xs c recs
    simp only [windows,List.mem_singleton,forall_eq]
    constructor
    · simp only [derive,RustResidualFrontier.deriveWith]
      exact (Deep.mk_alt _).trans (by change 2 + payload (xs.map (derive c)) ≤ _; omega)
    · omega
  | star k =>
    have child := recs k (by simp [callKeys])
    simp only [callKeys,squares,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at room
    simp only [windows,List.mem_singleton,forall_eq,payload_cons,empty]
    constructor
    · simp only [derive,RustResidualFrontier.deriveWith]
      apply (mk_concat _).trans
      change 2 + payload [derive c k,.star k] ≤ _
      rw [payload_cons,payload_cons,empty]
      omega
    · omega
  | concat xs =>
    cases xs with
    | nil => simp [derive,RustResidualFrontier.deriveWith,RustResidualFrontier.concatDerivative,zero,windows]; omega
    | cons k ks =>
      have child := recs k (by simp [callKeys])
      have parent := (branch_words (k :: ks)).1
      rw [payload_cons] at parent
      have suffix := mk_concat ks
      have left := mk_concat [derive c k, Reg.mkConcat ks]
      rw [payload_cons,payload_cons,empty] at left
      rw [MatchRelD2Steps.normalized_concat_step c k ks normal]
      by_cases flag : nullable k = true
      · have right := recs (Reg.mkConcat ks) (by simp [callKeys,flag])
        simp only [callKeys,squares,flag,ite_true,List.map_cons,List.map_nil,List.sum_cons,
          List.sum_nil,Nat.add_zero] at room
        simp only [windows,flag,ite_true,List.mem_cons,List.not_mem_nil,or_false]
        constructor
        · apply (Deep.mk_alt _).trans
          rw [payload_cons,payload_cons,empty]
          omega
        · rintro _ (rfl | rfl | rfl) <;> simp only [payload_cons,empty] at * <;> omega
      · simp only [callKeys,squares,ite_eq_right flag,List.map_cons,List.map_nil,List.sum_cons,
          List.sum_nil,Nat.add_zero] at room
        simp only [windows,ite_eq_right flag,List.mem_cons,List.not_mem_nil,or_false]
        refine ⟨by omega,?_⟩
        rintro _ (rfl | rfl) <;> simp only [payload_cons,empty] at * <;> omega

theorem derivation_width (c : Scalar) (r : Reg) (normal : r.Normal) :
    words (derive c r) ≤ square r ∧ ∀ xs ∈ windows c r, payload xs ≤ square r :=
  width_step c r normal (fun child h =>
    (derivation_width c child (normal_call_smaller normal h).1).1)
termination_by sizeOf r
decreasing_by exact (normal_call_smaller normal h).2

/-- Both normalization paths and two full-length comparison keys. Each
site still owns its original argument vector. -/
def normalizing (xs : List Reg) :=
  payload xs + payload (Reg.flattenAlt xs) + payload (Reg.canonicalAlt xs) +
    payload ((Reg.flattenConcat xs).getD []) + 2 * payload xs

theorem compared {a b : Reg} {xs : List Reg} (left : a ∈ Reg.flattenAlt xs)
    (right : b ∈ Reg.flattenAlt xs) : words a + words b ≤ 2 * payload xs := by
  have := member_words left
  have := member_words right
  have := Deep.flatten_alt xs
  omega

theorem normalizing_width (xs : List Reg) : normalizing xs ≤ 6 * payload xs := by
  have a := Deep.flatten_alt xs
  have b := Deep.canonical_alt xs
  unfold normalizing
  cases h : Reg.flattenConcat xs with
  | none => change _ + payload [] + _ ≤ _; rw [show payload [] = 0 from rfl]; omega
  | some ys => have := Deep.flatten_concat h; change _ + payload ys + _ ≤ _; omega

theorem window_count (r : Reg) (c : Scalar) : (windows c r).length ≤ 3 := by
  cases r with
  | concat parts =>
    cases parts with
    | nil => simp [windows]
    | cons => simp only [windows]; split <;> simp
  | _ => simp [windows]

def derivationFrame (c : Scalar) (r : Reg) :=
  2 + words r + words (derive c r) + ((windows c r).map normalizing).sum

theorem derivation_frame (c : Scalar) (r : Reg) (normal : r.Normal) :
    derivationFrame c r ≤ 20 * square r := by
  obtain ⟨result,all⟩ := derivation_width c r normal
  have sites := list_budget normalizing (windows c r) (6 * square r) 3
    (fun xs h => (normalizing_width xs).trans (Nat.mul_le_mul_left _ (all xs h))) (window_count r c)
  have := reserve_children r
  unfold derivationFrame
  omega

/-- Keep the raw child vector, the constructor result and a memo copy.
Using an empty child vector on a hit would only decrease this quantity.
A separate normalized suffix is charged at its parent's full width. -/
def partialFrame (hash : TermKey → UInt64) (c : Scalar) (r : NormalReg) (a : FormMemo) :=
  2 + 2 * words r.val + squares (callKeys r.val) +
    2 * planWords ((rawRecursiveCalls hash).call a r c).1

theorem partial_frame (hash : TermKey → UInt64) (c : Scalar) (r : NormalReg) (a : FormMemo)
    (ok : Shaped a) : partialFrame hash c r a ≤ 4 * square r.val := by
  have := (raw_shaped hash c r a ok).1
  have := reserve_children r.val
  unfold partialFrame
  omega

/-- An active stack follows the same child relation as both memo
workers. All temporary vectors of every suspended parent remain live.
The unit here is payload words, not platform stack bytes. -/
inductive Frame : Reg → Nat → Prop
  | derivative (c : Scalar) (r : Reg) (normal : r.Normal) : Frame r (derivationFrame c r)
  | form (hash : TermKey → UInt64) (c : Scalar) (r : NormalReg) (a : FormMemo) (ok : Shaped a) :
      Frame r.val (partialFrame hash c r a)

inductive Active : Reg → Nat → Prop
  | top {r : Reg} {n : Nat} (f : Frame r n) : Active r n
  | suspend {r k : Reg} {n j : Nat} (f : Frame r n) (child : k ∈ callKeys r)
      (next : Active k j) : Active r (n+j)

def stack (n : Nat) := n * (20 * (5*n*n))

theorem stack_mono {x y : Nat} (h : x ≤ y) : stack x ≤ stack y :=
  Nat.mul_le_mul h (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h))

theorem frame_size {r : Reg} {n : Nat} (f : Frame r n) : n ≤ 20 * square r := by
  cases f with
  | derivative c k normal => exact derivation_frame c _ normal
  | form hash c k a ok => have := partial_frame hash c k a ok; omega

theorem stack_size {r : Reg} {n : Nat} (trace : Active r n) : n ≤ stack (words r) := by
  induction trace with
  | @top k i frame =>
    exact (frame_size frame).trans (Nat.le_mul_of_pos_left _ (positive k))
  | @suspend k child i j frame smaller _ ih =>
    have lt := (child_width k).2 child smaller
    have total := Nat.mul_le_mul_right (20 * square k) lt
    have small := Nat.mul_le_mul_left (words child)
      (Nat.mul_le_mul_left 20 (Nat.mul_le_mul (Nat.mul_le_mul_left 5 lt.le) lt.le))
    change j ≤ words child * (20 * square child) at ih
    rw [Nat.succ_mul] at total
    exact (Nat.add_comm i j).le.trans ((Nat.add_le_add (ih.trans small) (frame_size frame)).trans total)

open RustAntimirovSearch (nextForm)
open MatchRelE2 (attempted)
open MatchRelD1MirCallKeyBudget (derivativeRouteCharge partialRouteCharge)

/-- Explicit normalization buffers. A pair of complete comparison keys
may be retained even while the output is still being deduplicated. -/
def raw (f : NormalForm) (c : Scalar) := payload (f.val.flatMap (RustLinearForm.rawPartial c))
def size (f : NormalForm) := payload f.val
def normalize (f : NormalForm) (c : Scalar) := 3 * raw f c + size (nextForm c f)

theorem normalize_width (f : NormalForm) (c : Scalar) : normalize f c ≤ 4 * raw f c := by
  have small : size (nextForm c f) ≤ raw f c := (Deep.normalization f c).1
  unfold normalize
  omega

/-- The domains are selected by the oriented subject, up to and
including its first structurally dead edge. Repeated scalars are safe.
Taking the full product over-approximates the actual zipped trace. -/
def rawMax (letters : List Scalar) (f : NormalForm) := ((letters.map (raw f))).foldr max 0

theorem raw_member (f : NormalForm) {letters : List Scalar} {c : Scalar} (present : c ∈ letters) :
    raw f c ≤ rawMax letters f := by
  induction letters with
  | nil => cases present
  | cons x xs ih =>
    rcases List.mem_cons.mp present with rfl | member
    · exact le_max_left ..
    · exact (ih member).trans (le_max_right ..)

def derivative (r : Reg) (s : String) (cap : Nat) : Budget :=
  let n := keyMaximum brzozowski words r (sourceWord s)
  ⟨derivativeRows r s cap, n, Deep.inputCharge r s, stack n⟩

def antimirov (f : NormalForm) (s : String) (cap : Nat) : Budget :=
  let word := sourceWord s
  let n := keyMaximum inspectedModel size f word
  let z := Deep.Partial.inputCost f s
  let u := keyMaximum inspectedModel (rawMax (attempted inspectedModel f word)) f word
  ⟨partialRows f s cap, n, (1 + 5*z)*z, stack n + (2 + 5*n*n) + (2 + 5*n*n) + (5*n*n) + 4*u⟩

theorem derivative_stack {r key : Reg} {s : String} {cap n : Nat}
    (reachable : key ∈ idealKeys brzozowski r (sourceWord s)) (use : Active key n) :
    n ≤ (derivative r s cap).scratch :=
  (stack_size use).trans (stack_mono (ideal_key_bound _ _ _ _ reachable))

open RustAntimirovSearch (compile emptyCursor)

def built (p : Plan) := (compile p emptyCursor).after.next

theorem built_size (p : Plan) : built p ≤ planWords p := by
  rw [built,plan_allocations]
  simpa only [emptyCursor,Nat.zero_add] using Deep.Partial.records_le p

/-- Account for every raw child, even those discarded by grouping.
Allow the original child vector, grouped result, live recursive path,
raw terms and output to coexist. Empty forms need no recursive frame. -/
def formFrame (hash : TermKey → UInt64) (c : Scalar) (f : NormalForm) (a : FormMemo) (path : Nat) :=
  path + planWords (grouped hash c f a) + built (grouped hash c f a) +
    listWords (collect (rawRecursiveCalls hash) c f.val f.property a).1 + normalize f c

def Running (g : NormalForm) (n : Nat) : Prop :=
  n = 0 ∨ ∃ r ∈ g.val, Active r n

theorem partial_stack {f g : NormalForm} {s : String} {cap n : Nat} {c : Scalar}
    (reachable : g ∈ idealKeys inspectedModel f (sourceWord s))
    (letter : c ∈ attempted inspectedModel f (sourceWord s))
    (hash : TermKey → UInt64) (a : FormMemo) (ok : Shaped a) (use : Running g n) :
    formFrame hash c g a n ≤ (antimirov f s cap).scratch := by
  let m := keyMaximum inspectedModel size f (sourceWord s)
  have small : payload g.val ≤ m := ideal_key_bound inspectedModel size _ _ reachable
  have under (k : Reg) (h : k ∈ g.val) : words k ≤ m := (member_words h).trans small
  have path : n ≤ stack m := by
    rcases use with rfl | ⟨k,h,active⟩
    · exact Nat.zero_le _
    · exact (stack_size active).trans (stack_mono (under k h))
  have group := (form_shaped hash g c a ok).1
  have list := (collect_shaped (rawRecursiveCalls hash) c g.val g.property a ok
    (fun child _ t valid => raw_shaped hash c child t valid)).1
  have bound := (squares_le g.val m under).trans (Nat.mul_le_mul_left _ small)
  have norm := (normalize_width g c).trans (Nat.mul_le_mul_left _ ((raw_member g letter).trans
    (ideal_key_bound inspectedModel (rawMax _) _ _ reachable)))
  have paid := group.trans (Nat.add_le_add_left bound 2)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add path paid)
    ((built_size _).trans paid)) (list.trans bound)) norm

theorem partial_shape_before {hash : TermKey → UInt64} {f : NormalForm}
    {result : Residual.Result NormalForm FormMemo} {t : Tables NormalForm TermKey Plan}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f input cfg samples limit result)
    (tail : Journal Residual.form Residual.edge hash cfg.cap t
      (Residual.tables result.live result.memo)) : Shaped t.memo :=
  fun e h => certificate_shaped cert e ((writes_keep tail).2.2.subset h)


theorem attempted_bound (m : Model K) (lim : RustDerivativeSearch.Limits)
    (word : List Scalar) (s : State K) (k : K) (good : Good m s)
    (present : keyAt s s.current = some k) :
    (walk m lim word s).after.generated ≤ s.generated + (attempted m k word).length := by
  induction word generalizing s k with
  | nil => simp [walk,finish,present,attempted]
  | cons c cs ih =>
    rw [walk,attempted]
    split
    · simp
    dsimp only
    cases moved : advance m lim.maxStates {s with generated := s.generated + 1} c with
    | none => simp
    | some t =>
      obtain ⟨wf,found,_,steps⟩ :=
        (RustResidualMatch.advances m lim.maxStates {s with generated := s.generated + 1}
          k c good present).2 _ moved
      change t.generated = s.generated + 1 at steps
      have next := ih t (m.step k c) wf found
      simp only [found,List.length_cons]
      split
      · simp only [finish,found]; omega
      · omega

theorem generated_member (cert : Certificate worker inner outer rule start input cfg samples limit out)
    {c : Scalar} (member : c ∈ (sourceWord input).take out.live.generated) :
    c ∈ attempted m start (sourceWord input) := by
  obtain ⟨_,_,reported⟩ := cert.report
  have generated := congrArg (fun r => r.after.generated) reported
  change out.live.generated = (RustResidualMatch.run m _ start (sourceWord input)).after.generated at generated
  have small : out.live.generated ≤ (attempted m start (sourceWord input)).length := by
    rw [generated]
    simpa only [RustResidualMatch.run,seed,Nat.zero_add] using attempted_bound m
      (MatchSource.limits cfg.cap cfg.deadline samples)
      (sourceWord input) (seed start) start (RustResidualMatch.start_good m start) rfl
  obtain ⟨xs,eq⟩ := MatchRelE2.attempted_prefix m start (sourceWord input)
  rw [← eq,List.take_append_of_le_length small] at member
  exact List.mem_of_mem_take member

theorem derivative_fit {hash : MemoKey → UInt64} {r : Reg} {result : Residual.Result Reg Memo}
    (cert : Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      r input cfg samples limit result)
    (rows : (derivativeRows r input cfg.cap).Covers (Residual.tables result.live result.memo)) :
    Fits .brzozowski Residual.reg Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
      words Deep.owned (derivative r input cfg.cap) :=
  every_write cert words Deep.owned _ rows le_rfl
    (Deep.certificate_payload cert Deep.owned rfl Deep.charge
      (fun a k c h v => (Deep.checked_memo hash k c a h v).1)) owned_mono

theorem partial_fit {hash : TermKey → UInt64} {f : NormalForm}
    {result : Residual.Result NormalForm FormMemo}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f input cfg samples limit result)
    (rows : (partialRows f input cfg.cap).Covers (Residual.tables result.live result.memo)) :
    Fits .antimirov Residual.form Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
      size copied (antimirov f input cfg.cap) := by
  have small : Deep.Partial.potential result.memo ≤ Deep.Partial.inputCost f input :=
    Deep.certificate_payload cert Deep.Partial.potential rfl Deep.Partial.formCost
      (fun a k c _ _ => Deep.Partial.form_bound hash k c a)
  exact every_write cert size copied _ rows le_rfl
    ((plan_charge _ _ (certificate_shaped cert) small).trans (Nat.mul_le_mul_left _ small)) copied_mono

theorem derivative_peak (hash : MemoKey → UInt64) (r : Reg) (normal : r.Normal)
    (s : String) (cfg : Config) (samples : Samples) (width : (sourceWord s).length ≤ cfg.wordMax) :
    ∃ result, Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      r s cfg samples (derivativeRouteCharge r s) result ∧
      Fits .brzozowski Residual.reg Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
        words Deep.owned (derivative r s cfg.cap) := by
  obtain ⟨result,cert,rows⟩ := derivative_row_certificate hash r normal s cfg samples width
  exact ⟨result,cert,derivative_fit cert rows⟩

theorem partial_peak (hash : TermKey → UInt64) (r : Reg) (normal : r.Normal)
    (s : String) (cfg : Config) (samples : Samples) (width : (sourceWord s).length ≤ cfg.wordMax) :
    let f := antimirovInitial r normal
    ∃ result, Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f s cfg samples (partialRouteCharge f s) result ∧
      Fits .antimirov Residual.form Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
        size copied (antimirov f s cfg.cap) := by
  obtain ⟨result,cert,rows⟩ := partial_row_certificate hash r normal s cfg samples width
  exact ⟨result,cert,partial_fit cert rows⟩


/-- Every combination of a legal journal cut, two simultaneous
allocation requests per collection, and a valid amount of temporary
work. The cut may fall inside the private memo insertion sequence. -/
theorem cut_covered {letter : J → Scalar} {b : Budget}
    {measure : K → Nat} {amount : Residual.Memo J V → Nat}
    (cert : Certificate worker inner outer rule start input cfg samples limit out)
    (writes : Residual.Writes rule letter)
    (fit : Fits worker inner outer rule.hash cfg.cap (Residual.tables out.live out.memo)
      measure amount b)
    (n : Nat) (lo : 2 ≤ n) (hi : n ≤ Residual.occupancy out.live out.memo) :
    ∃ t, Journal inner outer rule.hash cfg.cap
      (Residual.tables (Residual.seed worker inner start) []) t ∧ t.count = n ∧
      Journal inner outer rule.hash cfg.cap t (Residual.tables out.live out.memo) ∧
      b.rows.Covers t ∧
      ∀ (l : Layout) (buffers : b.rows.Buffers l.vec l.table) (extra : Nat), extra ≤ b.scratch →
        buffers.bytes worker +
          l.rate * (duplicate l.copyMove (liveWords l.copyIDs measure amount t) + extra)
            ≤ b.bytes worker l := by
  obtain ⟨t,first,eq,last⟩ := (cert.write_peak writes n).mpr ⟨lo,hi⟩
  exact ⟨t,first,eq,last,fit t last⟩

theorem state_reachable {t : Tables K J V} {k : K}
    (cert : Certificate worker inner outer rule start input cfg samples limit out)
    (tail : Journal inner outer rule.hash cfg.cap t (Residual.tables out.live out.memo))
    (present : k ∈ t.states) : k ∈ idealKeys m start (sourceWord input) := by
  have h := (writes_keep tail).1.subset present
  obtain ⟨_,_,reported⟩ := cert.report
  have keys := congrArg (fun r => r.after.states) reported
  change out.live.store.states =
    (RustResidualMatch.run m _ start (sourceWord input)).after.states at keys
  change k ∈ out.live.store.states at h
  rw [keys] at h
  rcases state_domain m _ _ (seed start) start (RustResidualMatch.start_good m start)
    rfl k h with first | later
  · have eq : k = start := List.mem_singleton.mp first
    subst k
    exact List.mem_toFinset.mp (MatchRelE2.initial_key_counted _ _ _).1
  · exact later

theorem derivative_live {hash : MemoKey → UInt64} {r k : Reg} {result : Residual.Result Reg Memo}
    {t : Tables Reg MemoKey Reg} {n : Nat}
    (cert : Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      r input cfg samples limit result)
    (fit : Fits .brzozowski Residual.reg Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
      words Deep.owned (derivative r input cfg.cap))
    (tail : Journal Residual.reg Residual.edge hash cfg.cap t (Residual.tables result.live result.memo))
    (present : k ∈ t.states) (run : Active k n)
    (l : Layout) (buffers : (derivative r input cfg.cap).rows.Buffers l.vec l.table) :
    buffers.bytes .brzozowski + l.rate *
      (duplicate l.copyMove (liveWords l.copyIDs words Deep.owned t) + n) ≤
       (derivative r input cfg.cap).bytes .brzozowski l :=
  (fit t tail).2 l buffers n (derivative_stack (state_reachable cert tail present) run)

theorem partial_live {hash : TermKey → UInt64} {f g : NormalForm} {c : Scalar} {n : Nat}
    {result : Residual.Result NormalForm FormMemo} {t : Tables NormalForm TermKey Plan}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f input cfg samples limit result)
    (fit : Fits .antimirov Residual.form Residual.edge hash cfg.cap (Residual.tables result.live result.memo)
      size copied (antimirov f input cfg.cap))
    (tail : Journal Residual.form Residual.edge hash cfg.cap t (Residual.tables result.live result.memo))
    (present : g ∈ t.states)
    (member : c ∈ (sourceWord input).take result.live.generated) (run : Running g n)
    (l : Layout) (buffers : (antimirov f input cfg.cap).rows.Buffers l.vec l.table) :
    buffers.bytes .antimirov + l.rate *
      (duplicate l.copyMove (liveWords l.copyIDs size copied t) + formFrame hash c g t.memo n) ≤
       (antimirov f input cfg.cap).bytes .antimirov l :=
  (fit t tail).2 l buffers _ (partial_stack (state_reachable cert tail present)
    (generated_member cert member) hash t.memo (partial_shape_before cert tail) run)


/-! Specialization to the selected built-in worker. The graph and the
reverse-expression builder are separate owners. The residual budget
uses the expression and scalar order actually handed to the worker. -/
open MatchOrient (mode orient send)
open MatchRelG3Domain (Receipt)
open MatchRelG3RawNfa (NativeConfig)
open MatchConfig (Job)
open Public (Time)
open RegexConfig (Selection)

variable {files : BuiltinPin.Files} {ext : RegexConfig.Error → String}
  {j : Job} {r : Receipt} {t : Time} {native : NativeConfig} {sel : Selection}

theorem routed_derivative_peak (detail : Builtin.Detail files ext j t native sel r)
    (domain : Public.Domain j.rs t native j.pattern j.subject)
    (selected : MatchOrient.worker sel.backend = .derivative) :
    let direction := mode sel.orientation
    let s := send direction j.subject
    let e := orient direction r.analysis.tree.expr
    let key := Reg.fromExpr e
    let q := native.request j.pattern j.subject
    let config := Anti.config q
    ∃ result, Certificate .brzozowski Residual.reg Residual.edge
      (Residual.derivativeRule Builtin.hashes.derivative) key s config t.worker
      (derivativeRouteCharge key s) result ∧
      Fits .brzozowski Residual.reg Residual.edge Builtin.hashes.derivative config.cap
        (Residual.tables result.live result.memo) words Deep.owned (derivative key s config.cap) ∧
      MatchOrient.receive direction (Brzo.answer t.worker e s q) = r.analysis.raw := by
  obtain ⟨result,cert,rows,answer⟩ := routed_derivative_rows detail domain selected
  exact ⟨result,cert,derivative_fit cert rows,answer⟩

theorem routed_partial_peak (detail : Builtin.Detail files ext j t native sel r)
    (domain : Public.Domain j.rs t native j.pattern j.subject)
    (selected : MatchOrient.worker sel.backend = .antimirov) :
    let direction := mode sel.orientation
    let s := send direction j.subject
    let e := orient direction r.analysis.tree.expr
    let f := antimirovInitial (Reg.fromExpr e) (Reg.fromExpr_normal e)
    let q := native.request j.pattern j.subject
    let config := Anti.config q
    ∃ result, Certificate .antimirov Residual.form Residual.edge
      (Residual.formRule Builtin.hashes.partials) f s config t.worker
      (partialRouteCharge f s) result ∧
      Fits .antimirov Residual.form Residual.edge Builtin.hashes.partials config.cap
        (Residual.tables result.live result.memo) size copied (antimirov f s config.cap) ∧
      MatchOrient.receive direction (Anti.raw t.worker e s q) = r.analysis.raw := by
  obtain ⟨result,cert,rows,answer⟩ := routed_partial_rows detail domain selected
  exact ⟨result,cert,partial_fit cert rows,answer⟩

/-- Keep original and routed text plus one scalar vector in the byte
envelope. Charging both strings also covers a borrowed forward string.
Use a separate earlier peak and retained owners for graph and parser. -/
def routedBytes (b : Budget) (worker : Worker) (l : Layout) (subject : String)
    (earlier retained : Nat) :=
  SourceRelation.Checked.ResourcePlan.peak earlier retained
    (2 * subject.utf8ByteSize + 4 * subject.length + b.bytes worker l)

omit [DecidableEq K] in
theorem routed_live {hash : J → UInt64} {cap : Nat} {last first : Tables K J V}
    {b : Budget} {measure : K → Nat} {amount : Residual.Memo J V → Nat}
    (fit : Fits worker inner outer hash cap last measure amount b)
    (tail : Journal inner outer hash cap first last)
    (l : Layout) (buffers : b.rows.Buffers l.vec l.table) {extra : Nat} (under : extra ≤ b.scratch)
    (direction : MatchOrient.Mode) (subject : String) (early retained : Nat) :
    retained + (subject.utf8ByteSize + (send direction subject).utf8ByteSize +
      4 * (sourceWord (send direction subject)).length +
      (buffers.bytes worker + l.rate *
        (duplicate l.copyMove (liveWords l.copyIDs measure amount first) + extra))) ≤
        routedBytes b worker l subject early retained := by
  rw [Orient.send_bytes,MatchOrient.send_length]
  apply le_trans _ (le_max_right _ _)
  have := (fit first tail).2 l buffers extra under
  omega


open MatchRelD2MirDerivative (recursiveMemoWithConstructs)
open MatchRelD3MirDag (flattenWithThen)

/-- Use the actual return key of the checked constructor resolver, even
when lookup returns a key cached by a previous, colliding call. -/
def executedDerivative (hash : MemoKey → UInt64) (a : Memo) (k : Reg) (c : Scalar) :=
  2 + words k + words ((recursiveMemoWithConstructs hash).resolve a k c).1 +
    ((windows c k).map normalizing).sum

theorem derivative_resolve {hash : MemoKey → UInt64} {r k : Reg}
    {result : Residual.Result Reg Memo} {t : Tables Reg MemoKey Reg}
    (cert : Certificate .brzozowski Residual.reg Residual.edge (Residual.derivativeRule hash)
      r input cfg samples limit result)
    (tail : Journal Residual.reg Residual.edge hash cfg.cap t (Residual.tables result.live result.memo))
    (present : k ∈ t.states) (c : Scalar) :
    Active k (executedDerivative hash t.memo k c) ∧
      (recursiveMemoWithConstructs hash).Valid ((recursiveMemoWithConstructs hash).resolve t.memo k c).2 := by
  have valid : (recursiveMemoWithConstructs hash).Valid t.memo :=
    fun e h => cert.last.valid e ((writes_keep tail).2.2.subset h)
  obtain ⟨eq,last⟩ := (recursiveMemoWithConstructs hash).exact t.memo k c valid
  refine ⟨?_,last⟩
  rw [executedDerivative,eq]
  exact Active.top (.derivative c k (cert.last.keys k ((writes_keep tail).1.subset present)))

theorem grouped_output (hash : TermKey → UInt64) (a : FormMemo) (g : NormalForm) (c : Scalar) :
    ((inspectedMemo hash).resolve a g c).1.val = flattenWithThen (grouped hash c g a) := rfl

/-- A replay at a legal cut uses its actual grouped plan, compiled node
count and rendered vector. The theorem does not prescribe a hash or an
allocation identity for equal nodes. -/
theorem partial_resolve {hash : TermKey → UInt64} {f g : NormalForm} {c : Scalar} {n : Nat}
    {result : Residual.Result NormalForm FormMemo} {t : Tables NormalForm TermKey Plan}
    (cert : Certificate .antimirov Residual.form Residual.edge (Residual.formRule hash)
      f input cfg samples limit result)
    (tail : Journal Residual.form Residual.edge hash cfg.cap t (Residual.tables result.live result.memo))
    (present : g ∈ t.states)
    (member : c ∈ (sourceWord input).take result.live.generated) (run : Running g n) :
    let pair := (inspectedMemo hash).resolve t.memo g c
    let plan := grouped hash c g t.memo
    (inspectedMemo hash).Valid pair.2 ∧ Shaped pair.2 ∧
      pair.1.val = flattenWithThen plan ∧
      n + planWords plan + built plan +
        listWords (collect (rawRecursiveCalls hash) c g.val g.property t.memo).1 +
        (3 * raw g c + payload pair.1.val) ≤ (antimirov f input cfg.cap).scratch := by
  have valid : (inspectedMemo hash).Valid t.memo :=
    fun e h => cert.last.valid e ((writes_keep tail).2.2.subset h)
  have shape := partial_shape_before cert tail
  obtain ⟨eq,last⟩ := (inspectedMemo hash).exact t.memo g c valid
  refine ⟨last,(form_shaped hash g c t.memo shape).2,grouped_output _ _ _ _,?_⟩
  rw [eq]
  exact partial_stack (state_reachable cert tail present) (generated_member cert member)
    hash t.memo shape run

end RegexRel.SourceMatch.Resource.ResidentScratch
