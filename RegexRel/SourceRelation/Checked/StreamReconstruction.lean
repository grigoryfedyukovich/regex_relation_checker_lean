module

public import RegexRel.SourceRelation.Checked.StreamInversion

/-! Recover the original and guarded reports and the first capacity at
which their stdout bytes would differ. A difference in exit status can
already be visible when the shorter file has exactly filled its quota. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StreamEmission

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open RecordCommand (Input projection)
open StreamCapture (Port)
open CommandDispatch (service)
open InterruptedProcess (Native)
open BudgetedHeaders (Limit)
open ClockSites (Reading)
open PairedReceipt (Pair)
open HeaderRoute (Launch)
open MeteredRoute (Price)
open WritePair (previousIO guardedIO)
open StreamRecord (healthy gate header check)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
  (program : CharsetRelation.Program pg)
  (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
  {x : Input} {a : Limit} {obs : Delivery.Seen} {ans : Pair}
  {es : List Reading} {k t : Nat}


open WritePair (First)
open CommandDispatch (Result)

def locate (x y : ByteArray) (lo hi : Nat) : Nat → Nat
  | 0 => hi
  | fuel + 1 =>
    if hi ≤ lo + 1 then hi else
    let mid := (lo + hi) / 2
    if x.extract 0 mid = y.extract 0 mid then locate x y mid hi fuel
    else locate x y lo mid fuel

def boundary (x y : ByteArray) : Option Nat :=
  if x = y then none else
  let high := max x.size y.size
  some (locate x y 0 high high)

theorem locate_exact {x y : ByteArray} {n : Nat} (least : First x y n) (fuel lo hi : Nat)
    (low : lo < n) (upper : n ≤ hi) (enough : hi ≤ lo + fuel + 1) :
    locate x y lo hi fuel = n := by
  induction fuel generalizing lo hi with
  | zero => rw [locate]; omega
  | succ k ih =>
    rw [locate]
    split
    · omega
    · let mid := (lo + hi) / 2
      by_cases same : x.extract 0 mid = y.extract 0 mid
      · have m : mid < n := Nat.lt_of_not_ge fun e => (least.2.2 mid).mpr e same
        rw [ite_eq_left same]
        apply ih _ _ m upper
        unfold mid
        omega
      · rw [ite_eq_right same]
        apply ih _ _ low ((least.2.2 mid).mp same)
        unfold mid
        omega

theorem boundary_iff (x y : ByteArray) (n : Nat) : boundary x y = some n ↔ First x y n := by
  by_cases same : x = y
  · simp only [boundary,ite_eq_left same]
    exact ⟨fun q => (nomatch q),fun q => ((WritePair.first_iff ..).mpr ⟨n,q⟩ same).elim⟩
  · obtain ⟨m,first⟩ := (WritePair.first_iff ..).mp same
    rw [boundary,ite_eq_right same]
    dsimp only
    rw [locate_exact first (max x.size y.size) _ _ first.1 first.2.1 (by omega)]
    exact ⟨fun e => Option.some.inj e ▸ first,fun h => congrArg some (WritePair.first_unique first h)⟩

theorem no_boundary (x y : ByteArray) : boundary x y = none ↔ x = y := by
  unfold boundary
  split <;> simp_all

theorem visible (s : Delivery.Seen) (b : Pair) (k : Nat) :
    (truncate k s).out ≠ (clip k b).guardedSeen.out ↔
      ∃ n, boundary s.out b.guardedSeen.out = some n ∧ n ≤ k := by
  simp only [clip,prefix_bytes,boundary_iff]
  constructor
  · intro diff
    obtain ⟨n,least⟩ := (WritePair.first_iff s.out b.guardedSeen.out).mp
      (fun eq => diff (congrArg (fun t : ByteArray => t.extract 0 k) eq))
    exact ⟨n,least,(least.2.2 k).mp diff⟩
  · rintro ⟨n,least,le⟩
    exact (least.2.2 k).mpr le

theorem termination (ok : healthy program x a = some (obs,ans)) (k : Nat) :
    (truncate k obs).stop ≠ (clip k ans).guardedSeen.stop ↔
      min obs.out.size ans.guardedSeen.out.size ≤ k ∧ k < max obs.out.size ans.guardedSeen.out.size := by
  obtain ⟨code,b,c,orig,guarded⟩ := healthy_shape program ok
  rw [min_le_iff,lt_max_iff]
  by_cases p : k < obs.out.size <;> by_cases q : k < ans.guardedSeen.out.size <;>
    simp only [clip,truncate,p,q,↓reduceIte] <;>
    simp [orig,guarded] at p q ⊢ <;> omega

def expand (x : Input) (a : Limit) : Option (Native × Pair) := do
  let .main _ (.report _) ← check program help x a | none
  let (s,b) ← healthy program x a
  let n ← InterruptedProcess.observe 0 s
  return (n,b)

theorem expand_iff {n : Native} {b : Pair} :
    expand program help x a = some (n,b) ↔
      ∃ k t s o d, full program help {x with native := n} a = some (s,b) ∧
        emit program help {x with native := n} a k t = some (x,.main o (.report d)) := by
  constructor
  · intro ok
    unfold expand at ok
    obtain ⟨v,pass,h⟩ := Option.bind_eq_some_iff.mp ok
    cases v with
    | auxiliary => contradiction
    | main o answer =>
      cases answer with
      | stopped => contradiction
      | report d =>
        obtain ⟨m,s,u,_,complete,_,tid,_,made⟩ := restored program help pass
        have good : healthy program x a = some (s,u) := ((full_iff program help).mp complete).2.1
        have seen := ((full_iff program help).mp complete).2.2
        change (do let (q,z) ← healthy program x a
                   let native ← InterruptedProcess.observe 0 q
                   pure (native,z)) = some (n,b) at h
        simp only [good,Bind.bind,Option.bind_some,seen] at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨_,tid,s,o,d,complete,made⟩
  · rintro ⟨k,t,s,o,d,complete,made⟩
    obtain ⟨_,good,native⟩ := (full_iff program help).mp complete
    change healthy program x a = some (s,b) at good
    simp only [expand,accepted program help made,Bind.bind,Option.bind_some,good,native]
    rfl

theorem reconstructed (ok : check program help x a = some (.main obs (.report ans))) :
    ∃ n b, expand program help x a = some (n,b) ∧
      ans = clip x.native.out.size b ∧
      (x.native.out ≠ ans.guardedSeen.out ↔
        ∃ j, boundary n.out b.guardedSeen.out = some j ∧ j ≤ x.native.out.size) ∧
      (obs.stop ≠ ans.guardedSeen.stop ↔ b.guardedSeen.out.size ≤ x.native.out.size) := by
  obtain ⟨n,s,b,_,complete,cut,t,_,made⟩ := restored program help ok
  obtain ⟨_,_,_,s',b',complete',seen,answer⟩ := identifies program help made
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (complete.symm.trans complete'))
  have whole := ((full_iff program help).mp complete).2.1
  have old : n.out = s.out := (original program help complete).1
  obtain ⟨short,eq⟩ := (StreamLimit.cut_iff ..).mp cut
  refine ⟨n,b,(expand_iff program help).mpr ⟨_,_,s,obs,ans,complete,made⟩,answer,?_,?_⟩
  · have e := visible s b x.native.out.size
    rw [prefix_bytes,← old,eq,← answer] at e
    exact e
  · rw [seen,answer,termination program whole,← old]
    omega

end RegexRel.SourceRelation.Checked.StreamEmission
