module

public import RegexRel.SourceMatch.Resource.PartialSortProfile

/-! One bounded preflight pass over the capped Antimirov worker.
Every attempted scalar pays for the outer lookup, every reached miss
pays for one resolver, and every produced owner pays for one profile
visit. Each charge precedes the operation it meters. The work meter is
logical and does not assign physical costs to the resolver primitives. -/

public section
namespace RegexRel.SourceMatch.Resource.PartialSurvey

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open RustPublicParsedMatch (sourceWord)
open MatchRelD1MirInit (Worker advanceTwoMaps)
open MatchRelD3MemoWalk (TermKey FormMemo)
open MatchRelD3MirRawConstruct (inspectedMemo)
open MatchRelD3MirAntimirov (Fault)
open Residual (State Move charge edge form seed)
open PartialMissBudget (round missAt following sweep heapExtra stackPeak padding sortCost)
open PartialSortProfile (height depth_eq peak_perm)
open DerivativePathBudget (peak)

structure Summary where
  attempts : Nat := 0
  misses : Nat := 0
  owners : Nat := 0
  padding : Nat := 0
  sorting : Nat := 0
  deriving DecidableEq, Repr

@[expose] def Summary.units (p : Summary) := p.attempts + p.misses + p.owners

inductive Stage where
  | outerLookup
  | resolve
  | profile
  deriving DecidableEq, Repr

structure Cut where
  attempt : Nat
  stage : Stage
  needed : Nat
  deriving DecidableEq, Repr

private def reserve (limit : Option Nat) (index : Nat) (stage : Stage) (needed : Nat) :
    Except Cut Unit :=
  match limit with
  | none => .ok ()
  | some available =>
    if needed ≤ available then .ok () else .error ⟨index,stage,needed⟩

private def Room (limit : Option Nat) (n : Nat) : Prop :=
  match limit with
  | none => True
  | some available => n ≤ available

private theorem room_mono {limit : Option Nat} {x y : Nat} (le : x ≤ y) :
    Room limit y → Room limit x := by
  cases limit
  · simp [Room]
  · exact le.trans

@[simp] private theorem bind_reserve {limit : Option Nat} {index needed : Nat} {stage : Stage}
    {next : Unit → Except Cut α} {result : α} :
    (reserve limit index stage needed >>= next) = .ok result ↔
      Room limit needed ∧ next () = .ok result := by
  cases limit with
  | none => simp [reserve,Room,Bind.bind,Except.bind]
  | some available =>
    by_cases fits : needed ≤ available <;> simp [reserve,Room,fits,Bind.bind,Except.bind]

private def profileOwners (limit : Option Nat) (index used : Nat) :
    List Reg → Nat → Nat → Except Cut (Nat × Nat)
  | [], width, deepest => .ok (width,deepest)
  | owner :: tail, width, deepest => do
    reserve limit index .profile (used + (width + 1))
    profileOwners limit index used tail (width + 1) (max deepest (height owner))

private theorem profileOwners_iff {limit : Option Nat} {index used : Nat} (owners : List Reg)
    {width deepest : Nat} {result : Nat × Nat} (ready : Room limit (used + width)) :
    profileOwners limit index used owners width deepest = .ok result ↔
      result = (width + owners.length,max deepest (peak owners height)) ∧
      Room limit (used + (width + owners.length)) := by
  induction owners generalizing width deepest with
  | nil => simp [profileOwners,peak,ready,eq_comm]
  | cons owner tail ih =>
    rw [profileOwners,bind_reserve]
    have ordered : width + 1 + tail.length = width + (owner :: tail).length := by simp; omega
    have deepest_iff : max (max deepest (height owner)) (peak tail height) =
        max deepest (peak (owner :: tail) height) := by
      simpa only [peak,List.map_cons,List.foldr_cons] using max_assoc ..
    constructor
    · rintro ⟨room,done⟩
      simpa only [ordered,deepest_iff] using (ih room).mp done
    · rintro ⟨eq,room⟩
      have first := room_mono (limit := limit) (x := used + (width + 1))
        (y := used + (width + (owner :: tail).length)) (by simp) room
      exact ⟨first,(ih first).mpr (by simpa only [ordered,deepest_iff] using And.intro eq room)⟩

private def lookup (s : State NormalForm) (memo : FormMemo) (c : Scalar) :
    Except Fault (Move NormalForm FormMemo ⊕ NormalForm) :=
  match edge.get s.outer (s.current,c) with
  | some target => .ok (.inl ⟨true,{charge s with current := target},memo⟩)
  | none => match s.store.states[s.current]? with
    | some key => .ok (.inr key)
    | none => .error .absentState

private def resolvedMove (cap : Nat) (s : State NormalForm) (c : Scalar)
    (next : NormalForm) (memo : FormMemo) : Move NormalForm FormMemo :=
  let (target,store') := Worker.antimirov.internControl.run form.operations s.store next cap
  match target with
  | none => ⟨false,{charge s with store := store'},memo⟩
  | some id => ⟨true,⟨store',id,edge.operations.insert s.outer (s.current,c) id,
      (charge s).generated⟩,memo⟩

private def Summary.profile (r : ResidualCheck.Rates) (p : Summary)
    (width deepest : Nat) : Summary :=
  { p with
    owners := p.owners + width
    padding := max p.padding (PartialMissBudget.padding width)
    sorting := max p.sorting (ResidualWorkspace.sortStack r width deepest) }

private def step (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap : Nat)
    (limit : Option Nat) (p : Summary) (s : State NormalForm) (memo : FormMemo) (c : Scalar) :
    Except Cut (Summary × Option (Move NormalForm FormMemo)) := do
  let checked := {p with attempts := p.attempts + 1}
  reserve limit checked.attempts .outerLookup checked.units
  match lookup s memo c with
  | .error _ => return (checked, none)
  | .ok (.inl move) => return (checked, some move)
  | .ok (.inr key) =>
    let checked := {checked with misses := checked.misses + 1}
    reserve limit checked.attempts .resolve checked.units
    let (next,memo') := (inspectedMemo hash).resolve memo key c
    let (width,deepest) ← profileOwners limit checked.attempts checked.units next.val 0 0
    return (checked.profile r width deepest, some (resolvedMove cap s c next memo'))

private def scan (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap : Nat)
    (limit : Option Nat) :
    List Scalar → Summary → State NormalForm → FormMemo → Except Cut Summary
  | [], p, _, _ => .ok p
  | c :: tail, p, s, memo => do
    let (p,move) ← step r hash cap limit p s memo c
    match move with
    | none => return p
    | some advanced =>
      if following advanced then
        scan r hash cap limit tail p advanced.after advanced.memo
      else return p

private theorem owners_perm (hash : TermKey → UInt64) (key : NormalForm)
    (c : Scalar) (memo : FormMemo) :
    ((inspectedMemo hash).resolve memo key c).1.val.Perm
      (ResidualBudget.collected (ResidentScratch.grouped hash c key memo)) := by
  rw [ResidentScratch.grouped_output hash memo key c,ResidualBudget.flatten_sort]
  exact List.mergeSort_perm _ _

private theorem profile_padding (r : ResidualCheck.Rates) (p : Summary)
    {owners original : List Reg} (perm : owners.Perm original) :
    (p.profile r owners.length (peak owners height)).padding = max p.padding (padding original.length) := by
  simp only [Summary.profile,perm.length_eq]

private theorem profile_sorting (r : ResidualCheck.Rates) (p : Summary)
    {owners original : List Reg} (perm : owners.Perm original) :
    (p.profile r owners.length (peak owners height)).sorting = max p.sorting (sortCost r original) := by
  simp only [Summary.profile,sortCost,depth_eq,perm.length_eq,peak_perm perm height]

private theorem step_refines (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap : Nat)
    (p : Summary) (s : State NormalForm) (memo : FormMemo) (c : Scalar) :
    ∃ q, step r hash cap none p s memo c = .ok (q,(round hash cap s memo c).toOption) ∧
      q.padding = max p.padding (heapExtra (missAt hash s memo c)) ∧
      q.sorting = max p.sorting (stackPeak r (missAt hash s memo c)) ∧ p.units ≤ q.units := by
  have uncharged : (charge s).outer = s.outer ∧ (charge s).current = s.current ∧
      (charge s).store = s.store := ⟨rfl,rfl,rfl⟩
  rcases uncharged with ⟨outer,current,store⟩
  cases hit : edge.get s.outer (s.current,c) with
  | some id =>
    let q := {p with attempts := p.attempts + 1}
    refine ⟨q,?_,?_,?_,by simp [q,Summary.units]⟩
    · simp only [step,reserve,Bind.bind,Except.bind,lookup,hit,round,advanceTwoMaps,
        show edge.operations.get = edge.get from rfl,outer,current,Pure.pure,Except.pure,
        Except.toOption,q]
    · simp [q,missAt,hit,heapExtra,peak]
    · simp [q,missAt,hit,stackPeak,peak]
  | none =>
    cases found : s.store.states[s.current]? with
    | none =>
      let q := {p with attempts := p.attempts + 1}
      refine ⟨q,?_,?_,?_,by simp [q,Summary.units]⟩
      · simp only [step,reserve,Bind.bind,Except.bind,lookup,hit,found,round,advanceTwoMaps,
          show edge.operations.get = edge.get from rfl,outer,current,store,Pure.pure,Except.pure,
          Except.toOption,q]
      · simp [q,missAt,hit,found,heapExtra,peak]
      · simp [q,missAt,hit,found,stackPeak,peak]
    | some key =>
      let p' := {p with attempts := p.attempts + 1, misses := p.misses + 1}
      let owners := ((inspectedMemo hash).resolve memo key c).1.val
      let q := p'.profile r owners.length (peak owners height)
      refine ⟨q,?_,?_,?_,by simp [q,p',Summary.profile,Summary.units]; omega⟩
      · have traced : profileOwners none p'.attempts p'.units owners 0 0 =
            .ok (owners.length,peak owners height) :=
          (profileOwners_iff owners (show Room none (p'.units + 0) from trivial)).mpr (by simp [Room])
        simp only [step,reserve,Bind.bind,Except.bind,lookup,hit,found]
        change (profileOwners none p'.attempts p'.units owners 0 0 >>= _) = _
        rw [traced]
        simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,q,round,advanceTwoMaps,
          show edge.operations.get = edge.get from rfl,outer,current,store,hit,found,resolvedMove]
        cases (Worker.antimirov.internControl.run form.operations s.store
          ((inspectedMemo hash).resolve memo key c).1 cap).1 <;> rfl
      · simpa [q,p',heapExtra,missAt,hit,found,peak] using
          profile_padding r p' (owners_perm hash key c memo)
      · simpa [q,p',stackPeak,missAt,hit,found,peak] using
          profile_sorting r p' (owners_perm hash key c memo)

private theorem peak_append (a b : List α) (price : α → Nat) :
    peak (a ++ b) price = max (peak a price) (peak b price) := by
  induction a with
  | nil => simp [peak]
  | cons x xs ih =>
    simp only [List.cons_append,peak,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

private theorem scan_refines (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap : Nat)
    (word : List Scalar) (p : Summary) (s : State NormalForm) (memo : FormMemo) :
    ∃ q, scan r hash cap none word p s memo = .ok q ∧
      q.padding = max p.padding (heapExtra (sweep hash cap word s memo)) ∧
      q.sorting = max p.sorting (stackPeak r (sweep hash cap word s memo)) ∧ p.units ≤ q.units := by
  induction word generalizing p s memo with
  | nil => exact ⟨p,rfl,by simp [sweep,heapExtra,peak],by simp [sweep,stackPeak,peak],le_rfl⟩
  | cons c cs ih =>
    obtain ⟨mid,stepped,pad,sort,spent⟩ := step_refines r hash cap p s memo c
    rw [scan,stepped,sweep]
    cases next : round hash cap s memo c with
    | error => exact ⟨mid,rfl,by simpa [heapExtra] using pad,
        by simpa [stackPeak] using sort,spent⟩
    | ok move =>
      by_cases live : following move = true
      · obtain ⟨q,rest,qp,qs,used⟩ := ih mid move.after move.memo
        simp only [Except.toOption,Bind.bind,Except.bind,live,ite_true]
        refine ⟨q,rest,?_,?_,spent.trans used⟩
        · simp only [qp,pad,heapExtra,peak_append,max_assoc]
        · simp only [qs,sort,stackPeak,peak_append,max_assoc]
      · refine ⟨mid,by simp [Except.toOption,Bind.bind,Except.bind,Pure.pure,Except.pure,live],
          ?_,?_,spent⟩
        · simpa [live,heapExtra] using pad
        · simpa [live,stackPeak] using sort

private theorem bind_ok {call : Except Cut α} {next : α → Except Cut β} {result : β} :
    (call >>= next) = .ok result ↔ ∃ x, call = .ok x ∧ next x = .ok result := by
  cases call <;> simp [Bind.bind,Except.bind]

private theorem bind_profile {limit : Option Nat} {index used : Nat} {owners : List Reg}
    {next : Nat × Nat → Except Cut α} {result : α} (ready : Room limit used) :
    (profileOwners limit index used owners 0 0 >>= next) = .ok result ↔
      Room limit (used + owners.length) ∧ next (owners.length,peak owners height) = .ok result := by
  have priced := @profileOwners_iff limit index used owners 0 0
  simp only [Nat.add_zero,Nat.zero_add,Nat.zero_max] at priced
  simp only [bind_ok,priced ready]
  constructor
  · rintro ⟨_,⟨rfl,room⟩,done⟩
    exact ⟨room,done⟩
  · rintro ⟨room,done⟩
    exact ⟨_,⟨rfl,room⟩,done⟩

private theorem step_iff {r : ResidualCheck.Rates} {hash : TermKey → UInt64} {cap : Nat}
    {limit : Option Nat} {p : Summary} {s : State NormalForm} {memo : FormMemo} {c : Scalar}
    {result : Summary × Option (Move NormalForm FormMemo)} :
    step r hash cap limit p s memo c = .ok result ↔
      step r hash cap none p s memo c = .ok result ∧ Room limit result.1.units := by
  let tried := {p with attempts := p.attempts + 1}
  let resolved := {tried with misses := tried.misses + 1}
  have before : Room limit resolved.units → Room limit tried.units :=
    room_mono (by simp [tried,resolved,Summary.units])
  simp only [step,bind_reserve,Room,true_and]
  cases hit : lookup s memo c with
  | error =>
    change (Room limit tried.units ∧ Except.ok (tried,none) = .ok result) ↔ _
    constructor
    · rintro ⟨fits,eq⟩
      cases eq
      exact ⟨rfl,fits⟩
    · rintro ⟨eq,fits⟩
      cases eq
      exact ⟨fits,rfl⟩
  | ok found =>
    cases found with
    | inl move =>
      change (Room limit tried.units ∧ Except.ok (tried,some move) = .ok result) ↔ _
      constructor
      · rintro ⟨fits,eq⟩
        cases eq
        exact ⟨rfl,fits⟩
      · rintro ⟨eq,fits⟩
        cases eq
        exact ⟨fits,rfl⟩
    | inr key =>
      let owners := ((inspectedMemo hash).resolve memo key c).1.val
      let move := resolvedMove cap s c ((inspectedMemo hash).resolve memo key c).1
        ((inspectedMemo hash).resolve memo key c).2
      let quoted := (resolved.profile r owners.length (peak owners height), some move)
      have next : quoted.1.units = resolved.units + owners.length := by
        simp [quoted,Summary.profile,Summary.units,Nat.add_assoc]
      have passed : profileOwners none resolved.attempts resolved.units owners 0 0 =
          .ok (owners.length,peak owners height) := by
        exact (profileOwners_iff owners (show Room none (resolved.units + 0) from trivial)).mpr
          (by simp [Room])
      simp only [bind_reserve,Room,true_and]
      change (Room limit tried.units ∧ Room limit resolved.units ∧
        (profileOwners limit resolved.attempts resolved.units owners 0 0 >>= _) = .ok result) ↔
        (profileOwners none resolved.attempts resolved.units owners 0 0 >>= _) = .ok result ∧ _
      rw [passed]
      change _ ↔ Except.ok (ε := Cut) quoted = Except.ok result ∧ _
      constructor
      · rintro ⟨_,room,walked⟩
        obtain ⟨fits,eq⟩ := (bind_profile room).mp walked
        change Except.ok (ε := Cut) quoted = Except.ok result at eq
        have same := Except.ok.inj eq
        refine ⟨eq,?_⟩
        rw [← same,next]
        exact fits
      · rintro ⟨eq,fits⟩
        have same := Except.ok.inj eq
        rw [← same,next] at fits
        have room := room_mono (Nat.le_add_right ..) fits
        exact ⟨before room,room,(bind_profile room).mpr ⟨fits,eq⟩⟩

private theorem bind_step {r : ResidualCheck.Rates} {hash : TermKey → UInt64} {cap : Nat}
    {limit : Option Nat} {p q : Summary} {s : State NormalForm} {memo : FormMemo} {c : Scalar}
    {move : Option (Move NormalForm FormMemo)}
    {next : Summary × Option (Move NormalForm FormMemo) → Except Cut α} {result : α}
    (known : step r hash cap none p s memo c = .ok (q,move)) :
    (step r hash cap limit p s memo c >>= next) = .ok result ↔
      Room limit q.units ∧ next (q,move) = .ok result := by
  simp only [bind_ok,step_iff,known,Except.ok.injEq]
  constructor
  · rintro ⟨_,⟨rfl,room⟩,done⟩
    exact ⟨room,done⟩
  · rintro ⟨room,done⟩
    exact ⟨_,⟨rfl,room⟩,done⟩

private theorem scan_iff {r : ResidualCheck.Rates} {hash : TermKey → UInt64} {cap : Nat}
    {limit : Option Nat} (word : List Scalar) {p q : Summary} {s : State NormalForm} {memo : FormMemo}
    (ready : Room limit p.units) :
    scan r hash cap limit word p s memo = .ok q ↔
      scan r hash cap none word p s memo = .ok q ∧ Room limit q.units := by
  induction word generalizing p q s memo with
  | nil =>
    simp only [scan,Except.ok.injEq]
    exact ⟨fun eq => ⟨eq,eq ▸ ready⟩,And.left⟩
  | cons c tail ih =>
    obtain ⟨mid,stepped,_,_,_⟩ := step_refines r hash cap p s memo c
    rw [scan,bind_step stepped,scan,stepped]
    cases move : (round hash cap s memo c).toOption with
    | none =>
      simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq]
      exact ⟨fun ⟨room,eq⟩ => ⟨eq,eq ▸ room⟩,fun ⟨eq,room⟩ => ⟨eq.symm ▸ room,eq⟩⟩
    | some m =>
      by_cases live : following m = true
      · simp only [live,ite_true,Bind.bind,Except.bind]
        constructor
        · exact fun ⟨midRoom,ran⟩ => (ih midRoom).mp ran
        · rintro ⟨done,room⟩
          obtain ⟨final,ran,_,_,total⟩ := scan_refines r hash cap tail mid m.after m.memo
          have eq := Except.ok.inj (ran.symm.trans done)
          subst final
          have stayed := room_mono total room
          exact ⟨stayed,(ih stayed).mpr ⟨done,room⟩⟩
      · simp only [live,Bool.false_eq_true,ite_false,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq]
        exact ⟨fun ⟨room,eq⟩ => ⟨eq,eq ▸ room⟩,fun ⟨eq,room⟩ => ⟨eq.symm ▸ room,eq⟩⟩

def run (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap : Nat)
    (first : NormalForm) (input : String) (limit : Option Nat) : Except Cut Summary :=
  scan r hash cap limit (sourceWord input) {} (seed .antimirov form first) []

theorem unbounded (r : ResidualCheck.Rates) (hash : TermKey → UInt64) (cap : Nat)
    (first : NormalForm) (input : String) :
    ∃ q, run r hash cap first input none = .ok q ∧
      q.padding = heapExtra (PartialMissBudget.misses hash cap first input) ∧
      q.sorting = stackPeak r (PartialMissBudget.misses hash cap first input) := by
  obtain ⟨q,done,pad,sort,_⟩ := scan_refines r hash cap (sourceWord input) {}
    (seed .antimirov form first) []
  exact ⟨q,done,by simpa [PartialMissBudget.misses] using pad,
    by simpa [PartialMissBudget.misses] using sort⟩

theorem bounded_iff {r : ResidualCheck.Rates} {hash : TermKey → UInt64} {cap : Nat}
    {first : NormalForm} {input : String} {summary : Summary} {available : Nat} :
    run r hash cap first input (some available) = .ok summary ↔
      run r hash cap first input none = .ok summary ∧ summary.units ≤ available :=
  scan_iff (sourceWord input) (show Room (some available) ({} : Summary).units from Nat.zero_le _)

end RegexRel.SourceMatch.Resource.PartialSurvey
