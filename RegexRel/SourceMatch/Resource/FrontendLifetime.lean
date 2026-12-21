module

public import RegexRel.SourceMatch.Trust.ArenaPlan
public import RegexRel.SourceMatch.BuildOrder
public import RegexRel.SourceRelation.Checked.NativeTarget

/-! Allocation schedules for the grammar loops and the forward NFA builder.
A meter charges live payload, including the prior buffer at a growth. It
follows the returning and rejecting grammar paths. Native allocation,
diagnostic strings and the temporary work of character-set services remain
separate premises. The histories are logical requested capacities. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.FrontendLifetime

open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed Sequence nextChar stopsConcat concatNode altNode)
open RustAstAdapter (Expr)
open ParserSites (Result)
open MatchRelG3RawNfa (NativeConfig)
open SourceMatch.Trust
open SourceRelation.Checked

namespace Grammar

/-- The result remembers only the payload moved out of the call. -/
structure Meter (α : Type) where
  output : Result (α × Nat)
  cuts : List Nat

def Meter.retained (m : Meter α) : Nat :=
  match m.output with
  | .error _ => 0
  | .ok (_,bytes) => bytes

def Meter.peak (m : Meter α) : Nat := m.cuts.foldr max m.retained

private theorem mem_fold_max {cut endBytes : Nat} {cuts : List Nat} (h : cut ∈ cuts) :
    cut ≤ cuts.foldr max endBytes := by
  induction cuts with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | tail
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

theorem Meter.cut_le (m : Meter α) {n : Nat} (h : n ∈ m.cuts) : n ≤ m.peak :=
  mem_fold_max h

theorem Meter.retained_le (m : Meter α) : m.retained ≤ m.peak := by
  unfold Meter.peak
  induction m.cuts with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

def Meter.result (m : Meter α) : Result α := m.output.map Prod.fst

def Meter.after (m : Meter α) (k : α → Nat → Meter β) : Meter β :=
  let next := m.output.map (fun (x,bytes) => k x bytes)
  let later := match next with
    | .error _ => []
    | .ok work => work.cuts
  ⟨next >>= Meter.output,m.cuts ++ later⟩

def Meter.hold (m : Meter α) (bytes : Nat) : Meter α :=
  ⟨m.output,m.cuts.map (bytes + ·)⟩

def Meter.observe (m : Meter α) (bytes : Nat) : Meter α :=
  ⟨m.output,bytes :: m.cuts⟩

@[simp] theorem Meter.observe_result (m : Meter α) (bytes : Nat) :
    (m.observe bytes).result = m.result := rfl

@[simp] theorem Meter.observe_after_result (m : Meter α) (bytes : Nat) (k : α → Nat → Meter β) :
    ((m.observe bytes).after k).result = (m.after k).result := rfl

def Meter.done (x : α) (bytes : Nat) : Meter α :=
  ⟨.ok (x,bytes),[bytes]⟩

def Meter.charge (r : Result α) (bytes : Nat) : Meter α :=
  ⟨r.map (fun x => (x,bytes)),[bytes]⟩

theorem Meter.after_result (m : Meter α) (k : α → Nat → Meter β) :
    (m.after k).result = match m.output with
      | .error f => .error f
      | .ok (x,n) => (k x n).result := by
  cases h : m.output with
  | error => simp [Meter.after,Meter.result,h,Except.map,Bind.bind,Except.bind]
  | ok a => cases a; simp [Meter.after,Meter.result,h,Except.map,Bind.bind,Except.bind]

theorem Meter.bind_result (m : Meter α) (k : α → Nat → Meter β) (f : α → Result β)
    (exact : ∀ x n, (k x n).result = f x) :
    (m.after k).result = m.result >>= f := by
  rw [Meter.after_result]
  cases h : m.output with
  | error => simp [Meter.result,h,Except.map,Bind.bind,Except.bind]
  | ok a => obtain ⟨x,n⟩ := a; simpa [Meter.result,h,Except.map,Bind.bind,Except.bind] using exact x n

@[simp] theorem Meter.hold_result (m : Meter α) (bytes : Nat) :
    (m.hold bytes).result = m.result := rfl

@[simp] theorem Meter.done_result (x : α) (bytes : Nat) :
    (Meter.done x bytes).result = .ok x := rfl

@[simp] theorem Meter.charge_result (r : Result α) (bytes : Nat) :
    (Meter.charge r bytes).result = r := by
  cases r <;> rfl

@[simp] theorem Meter.charge_ok_after_result (x : α) (bytes held : Nat) (k : α → Nat → Meter β) :
    (((Meter.charge (.ok x) bytes).hold held).after k).result = (k x bytes).result := rfl

/-- A single pending expression vector. The children carry their private
allocations. Increasing capacity moves the inline expressions and keeps
one copy of each private allocation. -/
structure Pending where
  count : Nat
  slots : Nat
  children : Nat

def Pending.empty : Pending := ⟨0,0,0⟩
def Pending.first (bytes : Nat) : Pending := ⟨1,1,bytes⟩
def Pending.push (v : Pending) (bytes : Nat) : Pending :=
  ⟨v.count+1,NativeTarget.grow v.slots (v.count+1) 4,v.children+bytes⟩

/-- The exact one-slot alternation allocation and empty concatenation
start independent lifetimes. Every later request comes from one push. -/
inductive Pending.History : Pending → Prop
  | empty : History .empty
  | first (bytes : Nat) : History (.first bytes)
  | push {v : Pending} (prior : History v) (bytes : Nat) : History (v.push bytes)

theorem Pending.History.capacity {v : Pending} (h : v.History) :
    NativeTarget.History v.count v.slots := by
  induction h with
  | empty => exact .exact 0 (Nat.le_refl _)
  | first bytes => exact .exact 1 (Nat.le_refl _)
  | @push v prior bytes ih =>
    exact .reserve (ih.lift (Nat.le_succ v.count)) (v.count+1) 4 (Nat.le_refl _) (by decide)

theorem Pending.History.room {v : Pending} (h : v.History) : v.count ≤ v.slots := by
  induction h with
  | empty | first => exact Nat.le_refl _
  | @push v prior bytes ih =>
    unfold Pending.push NativeTarget.grow
    dsimp only
    split <;> omega

def Pending.live (v : Pending) : Nat := 48 * v.slots + v.children
def Pending.retained (v : Pending) : Nat :=
  if v.count ≤ 1 then v.children else v.live

def Pending.pushPeak (v : Pending) (bytes : Nat) : Nat :=
  let next := v.push bytes
  next.live + (if next.slots = v.slots then 0 else 48 * v.slots)

theorem Pending.push_width {v : Pending} (h : v.History) (bytes : Nat)
    (cut : v.pushPeak bytes < 2^63) :
    48 * (v.push bytes).slots < 2^63 ∧ 2 * v.slots < 2^64 ∧ v.count+1 < 2^64 := by
  have final : 48 * (v.push bytes).slots ≤ v.pushPeak bytes := by
    unfold Pending.pushPeak Pending.live
    dsimp only
    omega
  obtain ⟨old,requested,_⟩ := NativeTarget.grow_bounds
    (h.capacity.lift (Nat.le_succ v.count)).fits (show v.count+1 ≤ v.count+1 from Nat.le_refl _)
    (show 4 ≤ 8 by decide)
  change v.slots ≤ (v.push bytes).slots at old
  change v.count+1 ≤ (v.push bytes).slots at requested
  exact ⟨Nat.lt_of_le_of_lt final cut,by omega,by omega⟩

/-- A character-set result retains one interval vector. The count bound
is the numerical Unicode domain, including the surrogate gap. -/
def label : Nat := 8 * NativeTarget.capacity 0x110000

def leafBytes (r : Result Parsed) : Nat :=
  match r with
  | .ok ⟨.charSet _ _,_⟩ => label
  | _ => 0

structure Layer where
  atom : Nat → Meter Parsed
  concat : Pending → Nat → Meter Sequence
  branches : Pending → Nat → Meter Sequence
  alt : Nat → Meter Parsed

def atom (p : Policy) (s : String) (inner : Nat → Meter Parsed) (i : Nat) : Meter Parsed :=
  if nextChar s i = some '(' ∧ nextChar s (i+1) ≠ some '?' then
    (inner (i+1)).after fun t bytes => Meter.charge (ParserSites.groupEnd s i t) bytes
  else
    let r := ParserSites.atomStep p s (fun j => .error (ParserSites.abortAt s j)) i
    Meter.charge r (leafBytes r)

theorem atom_result (p : Policy) (s : String) (inner : Nat → Meter Parsed) (i : Nat) :
    (atom p s inner i).result = ParserSites.atomStep p s (fun j => (inner j).result) i := by
  unfold atom
  by_cases opening : nextChar s i = some '('
  · by_cases prefixed : nextChar s (i+1) = some '?'
    · simp [opening,prefixed,ParserSites.atomStep,ParserSites.groupAt]
    · rw [ite_eq_left ⟨opening,prefixed⟩]
      simp only [ParserSites.atomStep,opening,ParserSites.groupAt,ite_eq_right prefixed]
      exact Meter.bind_result _ _ _ (fun _ _ => Meter.charge_result _ _)
  · rw [ite_eq_right (fun h => opening h.1),Meter.charge_result]
    simp only [ParserSites.atomStep]
    split
    · rfl
    · contradiction
    · rfl

def repeatBox (before after : Nat) : Nat := if after = before then 0 else 48

theorem repeat_box {p : Policy} {s : String} {child result : Expr} {i j : Nat}
    (found : ParserSites.repeatAt p s child i = .ok (result,j)) :
    (result = child ∧ j = i ∧ repeatBox i j = 0) ∨
    ∃ bounds, result = RustParserRepeat.repeated s child bounds ∧ j = bounds.next ∧
      i < j ∧ repeatBox i j = 48 := by
  have exactResult := (ParserSites.repeat_eq p s child i).symm.trans (congrArg ParserSites.forget found)
  rcases RustParserRepeat.parse_repeat_contract p s child i result j exactResult with
    ⟨_,same,rfl⟩ | ⟨bounds,quant,_,same,rfl,_,_,_⟩
  · exact .inl ⟨same,rfl,by simp [repeatBox]⟩
  · have advance := (RustParserRepeat.quantifier_progress p s i bounds quant).1
    exact .inr ⟨bounds,same,rfl,advance,by simp [repeatBox,advance.ne']⟩

def concat (p : Policy) (s : String) (g : Layer) (v : Pending) (i : Nat) : Meter Sequence :=
  if stopsConcat s i then
    (Meter.done ⟨[],i⟩ v.retained).hold (v.live - v.retained)
  else
    ((g.atom i).hold v.live).after fun x bytes =>
      let r := ParserSites.repeatAt p s x.expr x.next
      let result := r.map fun (body,j) => (body,j,bytes + repeatBox x.next j)
      ((Meter.charge result bytes).hold v.live).after fun (body,j,kept) _ =>
        ((g.concat (v.push kept) j).observe (v.pushPeak kept)).after
          fun tail total => Meter.done ⟨body :: tail.expressions,tail.next⟩ total

def branches (s : String) (g : Layer) (v : Pending) (i : Nat) : Meter Sequence :=
  if nextChar s i = some '|' then
    ((g.concat .empty (i+1)).hold v.live).after fun x bytes =>
      ((g.branches (v.push bytes) x.next).observe (v.pushPeak bytes)).after
        fun xs total => Meter.done
          ⟨concatNode s (i+1) x.next x.expressions :: xs.expressions,xs.next⟩ total
  else (Meter.done ⟨[],i⟩ v.retained).hold (v.live - v.retained)

/-- In the captured alternation, bb1 allocates the `Box<[Expr; 1]>`
before bb2 calls concat. Its buffer becomes the branch vector after
initialization, or bb8 drops it if concat failed. -/
def alt (s : String) (g : Layer) (i : Nat) : Meter Parsed :=
  ((g.concat .empty i).hold (Pending.first 0).live).after fun x bytes =>
    let v := Pending.first bytes
    ((g.branches v x.next).observe v.live).after fun xs total =>
      Meter.done ⟨altNode s i xs.next (concatNode s i x.next x.expressions) xs.expressions,xs.next⟩ total

def layer (p : Policy) (s : String) : Nat → Layer
  | 0 =>
    let stop {α : Type} (i : Nat) : Result α := .error (ParserSites.abortAt s i)
    ⟨fun i => Meter.charge (stop i) 0,fun v i => (Meter.charge (stop i) 0).hold v.live,
      fun v i => (Meter.charge (stop i) 0).hold v.live,fun i => Meter.charge (stop i) 0⟩
  | n+1 =>
    let g := layer p s n
    ⟨atom p s g.alt,concat p s g,branches s g,alt s g⟩

theorem layer_result (p : Policy) (s : String) (n : Nat) :
    (∀ i, ((layer p s n).atom i).result = (ParserSites.layer p s n).leaf i) ∧
    (∀ v i, ((layer p s n).concat v i).result = (ParserSites.layer p s n).cat i) ∧
    (∀ v i, ((layer p s n).branches v i).result = (ParserSites.layer p s n).branches i) ∧
    (∀ i, ((layer p s n).alt i).result = (ParserSites.layer p s n).alt i) := by
  induction n with
  | zero => simp [layer,ParserSites.layer]
  | succ n ih =>
    simp only [layer,ParserSites.layer]
    obtain ⟨leaf,cat,bar,root⟩ := ih
    refine ⟨fun i => by simp only [atom_result,root],?_,?_,?_⟩
    · intro v i
      rw [concat,ParserSites.concatStep]
      split
      · simp
      · let continuation (x : Parsed) : Result Sequence := do
          let (body,j) ← ParserSites.repeatAt p s x.expr x.next
          let tail ← (ParserSites.layer p s n).cat j
          pure ⟨body :: tail.expressions,tail.next⟩
        rw [Meter.bind_result _ _ continuation,Meter.hold_result,leaf]
        intro x bytes
        unfold continuation
        cases ParserSites.repeatAt p s x.expr x.next with
        | error f => simp [Meter.after,Meter.hold,Meter.charge,Meter.result,Except.map,Bind.bind,Except.bind]
        | ok pair =>
          obtain ⟨body,j⟩ := pair
          simp only [Except.map,Meter.charge_ok_after_result,Meter.observe_after_result]
          rw [Meter.bind_result _ _ (fun tail => .ok ⟨body :: tail.expressions,tail.next⟩)]
          · rw [cat]
            rfl
          · intro tail total; rfl
    · intro v i
      rw [branches,ParserSites.branchesStep]
      split
      · let continuation (x : Sequence) : Result Sequence := do
          let xs ← (ParserSites.layer p s n).branches x.next
          pure ⟨concatNode s (i+1) x.next x.expressions :: xs.expressions,xs.next⟩
        rw [Meter.bind_result _ _ continuation,Meter.hold_result,cat]
        intro x bytes
        unfold continuation
        simp only [Meter.observe_after_result]
        rw [Meter.bind_result _ _ (fun xs => .ok
          ⟨concatNode s (i+1) x.next x.expressions :: xs.expressions,xs.next⟩)]
        · rw [bar]
          rfl
        · intro xs total; rfl
      · simp
    · intro i
      rw [alt,ParserSites.altStep]
      let continuation (x : Sequence) : Result Parsed := do
        let xs ← (ParserSites.layer p s n).branches x.next
        pure ⟨altNode s i xs.next (concatNode s i x.next x.expressions) xs.expressions,xs.next⟩
      rw [Meter.bind_result _ _ continuation,Meter.hold_result,cat]
      intro x bytes
      unfold continuation
      simp only [Meter.observe_after_result]
      rw [Meter.bind_result _ _ (fun xs => .ok
        ⟨altNode s i xs.next (concatNode s i x.next x.expressions) xs.expressions,xs.next⟩)]
      · rw [bar]
        rfl
      · intro xs total; rfl

/-- The index is collected before entering the grammar and stays live
through the trailing-input and anchor checks. Its reserve high-water
mark allows iterator size hints up to the input's byte count. -/
def indexBytes (s : String) : Nat := 16 * NativeTarget.capacity s.utf8ByteSize

def raw (p : Policy) (s : String) : Meter Parsed :=
  (layer p s (6 * (s.toList.length+1))).alt 0

def measure (p : Policy) (s : String) : Meter Parsed :=
  let run := ((raw p s).after fun t bytes =>
    Meter.charge (ParserSites.complete s t >>= ParserSites.anchor) bytes).hold (indexBytes s)
  run.observe (2 * indexBytes s)

theorem measure_result (p : Policy) (s : String) : (measure p s).result = ParserSites.parse p s := by
  rw [measure,Meter.observe_result,Meter.hold_result,Meter.bind_result _ _ (fun t => ParserSites.complete s t >>= ParserSites.anchor)]
  · unfold ParserSites.parse ParserSites.whole raw
    rw [(layer_result p s _).2.2.2]
    cases (ParserSites.layer p s (6 * (s.toList.length+1))).alt 0 <;> rfl
  · intro t bytes; exact Meter.charge_result _ _

def run (cfg : NativeConfig) (s : String) :=
  (measure cfg.policy s).result.mapError Parse.diagnostic

theorem run_exact (cfg : NativeConfig) (s : String) : run cfg s = Parse.run cfg s := by
  unfold run
  rw [measure_result,Parse.run,Parse.execute_exact]

theorem run_mir {mir : String} {program : SourceMatch.Trust.Parser.Program}
    (decoded : SourceMatch.Trust.Parser.decode mir = some program)
    (address : MatchRelB2MirEndpoint.Address) (cfg : NativeConfig) (s : String)
    (width : s.utf8ByteSize < 2^64) :
    SourceMatch.Trust.Parser.runText mir address cfg.policy s = some (run cfg s) := by
  have diagnostic : Parse.diagnostic =
      fun fault => MatchRelA4Unsupported.rejectionError fault.report :=
    funext Parse.diagnostic_exact
  rw [SourceMatch.Trust.Parser.run_public_exact decoded address cfg.policy s width,
    run,measure_result,diagnostic]

theorem run_retained {cfg : NativeConfig} {s : String} {t : Parsed}
    (parsed : Parse.run cfg s = .ok t) :
    (measure cfg.policy s).output = .ok (t,(measure cfg.policy s).retained) := by
  rw [← run_exact] at parsed
  unfold run Meter.result at parsed
  cases reported : (measure cfg.policy s).output with
  | error => simp [reported,Except.map,Except.mapError] at parsed
  | ok answer =>
    obtain ⟨r,bytes⟩ := answer
    simp only [reported,Except.map,Except.mapError,Except.ok.injEq] at parsed
    subst r
    simp [Meter.retained,reported]

/-- Retain the first tree while parsing the second. Its scalar index has
already been released. A left refusal takes exactly the left heap path. -/
def pair (p : Policy) (left right : String) : Meter (Parsed × Parsed) :=
  (measure p left).after fun x bytes =>
    ((measure p right).hold bytes).after fun y rightBytes =>
      Meter.done (x,y) (bytes+rightBytes)

theorem pair_result (p : Policy) (left right : String) :
    (pair p left right).result =
      (ParserSites.parse p left >>= fun x =>
        ParserSites.parse p right >>= fun y => .ok (x,y)) := by
  rw [pair,Meter.bind_result _ _ (fun x => ParserSites.parse p right >>= fun y => .ok (x,y)),
    measure_result]
  intro x bytes
  rw [Meter.bind_result _ _ (fun y => .ok (x,y)),Meter.hold_result,measure_result]
  intro y rightBytes; rfl

theorem pair_retained {cfg : NativeConfig} {left right : String} {a b : Parsed}
    (parsed : SourceRelation.parsePair cfg left right = .ok (a,b)) :
    (pair cfg.policy left right).output = .ok ((a,b),
      (measure cfg.policy left).retained + (measure cfg.policy right).retained) := by
  obtain ⟨first,second⟩ := (SourceRelation.parse_pair_ok ..).mp parsed
  have l := run_retained first
  have r := run_retained second
  simp [pair,Meter.after,Meter.hold,Meter.done,l,r,Except.map,Bind.bind,Except.bind]

theorem pair_left_refusal {p : Policy} {left right : String} {f : ParserSites.Fault}
    (h : ParserSites.parse p left = .error f) :
    (pair p left right).cuts = (measure p left).cuts := by
  rw [← measure_result] at h
  unfold Meter.result at h
  cases cut : (measure p left).output with
  | error fault => simp [pair,Meter.after,cut,Except.map]
  | ok got => simp [cut,Except.map] at h

def heap (p : Policy) (s : String) (services : Nat) : Nat :=
  (measure p s).peak + services

def check (p : Policy) (s : String) (services room : Nat) : Bool :=
  decide (heap p s services ≤ room ∧ heap p s services < 2^63)

theorem parser_cut {p : Policy} {s : String} {services room : Nat}
    (admitted : check p s services room = true) {cut : Nat}
    (seen : cut ∈ (measure p s).cuts) :
    cut + services ≤ room ∧ cut + services < 2^63 := by
  have ok : heap p s services ≤ room ∧ heap p s services < 2^63 := by
    simpa [check] using admitted
  have within := Nat.add_le_add_right (Meter.cut_le _ seen) services
  exact ⟨within.trans ok.1,within.trans_lt ok.2⟩

theorem parser_width {p : Policy} {s : String} {services room : Nat}
    (admitted : check p s services room = true) : s.utf8ByteSize < 2^64 := by
  have cut : 2 * indexBytes s ∈ (measure p s).cuts := by simp [measure,Meter.observe]
  have width := (parser_cut admitted cut).2
  unfold indexBytes NativeTarget.capacity at width
  omega

theorem checked_parser {cfg : NativeConfig} {s mir : String} {services room : Nat}
    {program : SourceMatch.Trust.Parser.Program}
    (decoded : SourceMatch.Trust.Parser.decode mir = some program)
    (address : MatchRelB2MirEndpoint.Address) (admitted : check cfg.policy s services room = true) :
    SourceMatch.Trust.Parser.runText mir address cfg.policy s = some (run cfg s) ∧
    (∀ cut ∈ (measure cfg.policy s).cuts, cut + services ≤ room) :=
  ⟨run_mir decoded address cfg s (parser_width admitted),fun _ seen => (parser_cut admitted seen).1⟩

end Grammar

namespace Compiler

open RustNfaArena (Nfa Arena State Resources readState labelAdmitted)
open MatchRelC2Compile.Trace (History)
open MatchRelC1ReverseSeed (stateBytes usizeBytes transitionBytes intervalBytes)
open RustCostedBuilderPreflightBudget (unicode_label_length_bound)
open Build (Write)

theorem layout :
    stateBytes = NativeTarget.pair.bytes ∧ usizeBytes = NativeTarget.word.bytes ∧
      transitionBytes = NativeTarget.transition.bytes ∧ intervalBytes = 8 := by decide +kernel

def row (s : State) : Nat :=
  usizeBytes * ArenaPlan.capacity s.epsilon.length +
  transitionBytes * ArenaPlan.capacity s.transitions.length +
  Build.labelBytes s.transitions

def resident (a : Arena) : Nat :=
  stateBytes * ArenaPlan.capacity a.length + (a.map row).sum

theorem row_le (s : State) : row s ≤ Build.rowBytes s :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (ArenaPlan.capacity_bounds _).2)
    (Nat.mul_le_mul_left _ (ArenaPlan.capacity_bounds _).2)) _

private theorem rows_le (a : Arena) : (a.map row).sum ≤ (a.map Build.rowBytes).sum := by
  induction a with
  | nil => exact le_rfl
  | cons s a ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (row_le s) ih

theorem resident_le (a : Arena) : resident a ≤ Build.payload a :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (ArenaPlan.capacity_bounds _).2) (rows_le a)

def relocating (stride before : Nat) : Nat :=
  if ArenaPlan.capacity before = ArenaPlan.capacity (before+1) then 0
  else stride * ArenaPlan.capacity before

theorem relocating_le (stride before : Nat) :
    relocating stride before ≤ stride * ArenaPlan.capacity before := by
  unfold relocating
  split <;> omega

def old (a : Arena) : Write → Nat
  | .state _ => relocating stateBytes a.length
  | .epsilon source _ =>
    match readState a source with
    | none => 0
    | some s => relocating usizeBytes s.epsilon.length
  | .transition source _ label =>
    if label.val.isEmpty then 0
    else match readState a source with
      | none => 0
      | some s => relocating transitionBytes s.transitions.length

def cloneBytes : Write → Nat
  | .transition _ _ label => intervalBytes * label.val.length
  | _ => 0

def Admitted : Write → Prop
  | .transition _ _ label => labelAdmitted label = true
  | _ => True

private theorem old_row {a : Arena} {i : Nat} {s : State}
    (found : readState a i = some s) : row s ≤ resident a := by
  have elem : s ∈ a := List.mem_of_getElem? (show a[i]? = some s from found)
  have all {xs : Arena} (mem : s ∈ xs) : row s ≤ (xs.map row).sum := by
    induction xs with
    | nil => simp at mem
    | cons hd tl ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | rest
      · exact Nat.le_add_right _ _
      · exact (ih rest).trans (Nat.le_add_left _ _)
  exact (all elem).trans (Nat.le_add_left _ _)

theorem old_le (a : Arena) (op : Write) : old a op ≤ resident a := by
  cases op with
  | state =>
    exact (relocating_le _ _).trans (Nat.le_add_right _ _)
  | epsilon source target =>
    cases found : readState a source with
    | none => simp [old,found]
    | some s =>
      rw [old,found]
      exact (relocating_le _ _).trans
        ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (old_row found)))
  | transition source target label =>
    rw [old]
    split
    · exact Nat.zero_le _
    · cases found : readState a source with
      | none => exact Nat.zero_le _
      | some s =>
        have bound := (relocating_le transitionBytes s.transitions.length).trans
          ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (old_row found)))
        simpa only [found] using bound

theorem clone_le (op : Write) (valid : Admitted op) : cloneBytes op ≤ intervalBytes * 0x110000 := by
  cases op with
  | state | epsilon => exact Nat.zero_le _
  | transition _ _ label =>
    exact Nat.mul_le_mul_left _ (unicode_label_length_bound label valid)

/-- Before a transition its clone is owned by the argument. When the
entry is installed, the clone belongs to the destination row. Moving a
row header never duplicates allocations in that row. -/
def event (before after : Arena) (op : Write) : List Nat :=
  [resident before + cloneBytes op,resident after + old before op]

/-- Two cuts per primitive, newest primitive first. -/
def cuts {rs : Resources} {a : Arena} (h : History rs a) : List Nat :=
  match h with
  | .start => [0]
  | @History.state _ before after prior id _ => event before after (.state id) ++ cuts prior
  | @History.epsilon _ before after prior a b _ => event before after (.epsilon a b) ++ cuts prior
  | @History.transition _ before after prior a b label _ =>
    event before after (.transition a b label) ++ cuts prior

private theorem event_le {rs : Resources} {t : Parsed} {before after : Arena} {op : Write}
    (b : Build.payload before ≤ Build.plannedBytes rs t)
    (a : Build.payload after ≤ Build.plannedBytes rs t) (valid : Admitted op)
    {bytes : Nat} (seen : bytes ∈ event before after op) :
    bytes ≤ Build.peakBytes rs t := by
  have b' := (resident_le _).trans b
  have a' := (resident_le _).trans a
  have retained := (old_le before op).trans b'
  have clone := clone_le op valid
  simp only [event,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl <;> unfold Build.peakBytes <;> omega

private theorem snapshot_self {rs : Resources} {a : Arena} (h : History rs a) :
    a ∈ h.snapshots := by
  cases h <;> simp [History.snapshots]

theorem cuts_le {rs : Resources} {a : Arena} (h : History rs a) (t : Parsed)
    (bounded : ∀ a' ∈ h.snapshots, Build.payload a' ≤ Build.plannedBytes rs t) :
    ∀ bytes ∈ cuts h, bytes ≤ Build.peakBytes rs t := by
  induction h with
  | start => simp [cuts]
  | @state before after prior id ran ih =>
    intro bytes seen
    rcases List.mem_append.mp seen with here | there
    · exact event_le (op := .state id)
        (bounded before (List.mem_cons_of_mem _ (snapshot_self prior)))
        (bounded after (by simp [History.snapshots])) trivial here
    · exact ih (fun _ h => bounded _ (List.mem_cons_of_mem _ h)) _ there
  | @epsilon before after prior a b ran ih =>
    intro bytes seen
    rcases List.mem_append.mp seen with here | there
    · exact event_le (op := .epsilon a b)
        (bounded before (List.mem_cons_of_mem _ (snapshot_self prior)))
        (bounded after (by simp [History.snapshots])) trivial here
    · exact ih (fun _ h => bounded _ (List.mem_cons_of_mem _ h)) _ there
  | @transition before after prior a b label ran ih =>
    intro bytes seen
    rcases List.mem_append.mp seen with here | there
    · exact event_le (op := .transition a b label)
        (bounded before (List.mem_cons_of_mem _ (snapshot_self prior)))
        (bounded after (by simp [History.snapshots])) (Build.transition_eq ran).2.1 here
    · exact ih (fun _ h => bounded _ (List.mem_cons_of_mem _ h)) _ there

private theorem final_event {rs : Resources} {before after : Arena}
    (h : History rs before) (op : Write) :
    ∃ n ∈ event before after op ++ cuts h, resident after ≤ n := by
  exact ⟨resident after + old before op,List.mem_append.mpr (.inl (by simp [event])),
    Nat.le_add_right _ _⟩

theorem final_cut {rs : Resources} {a : Arena} (h : History rs a) :
    ∃ n ∈ cuts h, resident a ≤ n := by
  cases h with
  | start => exact ⟨0,by simp [cuts],by simp [resident,ArenaPlan.capacity]⟩
  | state prior id ran => exact final_event prior (.state id)
  | epsilon prior source target ran => exact final_event prior (.epsilon source target)
  | transition prior source target label ran => exact final_event prior (.transition source target label)

/-- Replay the primitive schedule of a successful forward build. The
envelopes use the parsed expression and the admitted target word width. -/
theorem planned_cuts {cfg : NativeConfig} {s : String} {t : Parsed} {rs : Resources}
    (parsed : Parse.run cfg s = .ok t) (room : ArenaPlan.space rs t = true) :
    ∃ f : MatchRelC2Compile.Trace.Fragment rs, ArenaPlan.collect rs t = some f ∧
      Build.run rs t = some f.graph ∧
      resident f.graph.states ≤ Build.plannedBytes (ArenaPlan.reserve t) t ∧
      (∀ bytes ∈ cuts f.storage.history, bytes ≤ Build.peakBytes (ArenaPlan.reserve t) t) := by
  obtain ⟨machine,within⟩ := (ArenaPlan.space_iff ..).mp room
  obtain ⟨output,_,_,evidence⟩ := SourceRelation.compile_source_graph cfg s t rs machine parsed within
  obtain ⟨f,plan⟩ := ArenaPlan.plan_of_evidence .left within evidence
  have built : Build.run rs t = some f.graph := by
    unfold Build.run Build.fromExpr
    have traced := plan.traced
    unfold ArenaPlan.collect at traced
    rw [traced]
    exact Build.materialize_eq f
  have planned : Build.plannedBytes rs t = Build.plannedBytes (ArenaPlan.reserve t) t := by
    unfold Build.plannedBytes ArenaPlan.reserve
    dsimp only
    rw [machine]
  have peak : Build.peakBytes rs t = Build.peakBytes (ArenaPlan.reserve t) t :=
    congrArg (fun n : Nat => 2 * n + intervalBytes * 0x110000) planned
  refine ⟨f,plan.traced,built,?_,?_⟩
  · rw [plan.compiled,← planned]
    exact (resident_le _).trans plan.retained
  · intro bytes seen
    rw [← peak]
    exact cuts_le f.storage.history t (fun a h => (plan.prefixRoom a h).2) bytes seen

/-- A larger envelope is available from the raw input before parsing. -/
theorem checked_cuts {cfg : NativeConfig} {s : String} {t : Parsed} {rs : Resources}
    (parsed : Parse.run cfg s = .ok t) (room : ArenaPlan.space rs t = true) :
    ∃ f : MatchRelC2Compile.Trace.Fragment rs, ArenaPlan.collect rs t = some f ∧
      Build.run rs t = some f.graph ∧
      (∀ bytes ∈ cuts f.storage.history, bytes ≤ Build.inputBytes cfg s) := by
  obtain ⟨f,collect,built,_,bounded⟩ := planned_cuts parsed room
  refine ⟨f,collect,built,fun bytes seen => (bounded bytes seen).trans ?_⟩
  exact Build.input_peak (ArenaPlan.reserve t) ((Parse.run_ok ..).mp parsed)

theorem checked_mir_cuts {mir : String} {program : SourceMatch.Trust.Compiler.Program}
    {cfg : NativeConfig} {s : String} {t : Parsed} {rs : Resources}
    (decoded : SourceMatch.Trust.Compiler.decode mir = some program)
    (parsed : Parse.run cfg s = .ok t) (room : ArenaPlan.space rs t = true) :
    ∃ f : MatchRelC2Compile.Trace.Fragment rs, ArenaPlan.collect rs t = some f ∧
      SourceMatch.Trust.Compiler.fromExpr program rs t.expr = some f.graph ∧
      (∀ bytes ∈ cuts f.storage.history, bytes ≤ Build.inputBytes cfg s) := by
  obtain ⟨f,collected,_,within⟩ := checked_cuts parsed room
  refine ⟨f,collected,?_,within⟩
  rw [← ArenaPlan.compiler_replay decoded .left rs t,collected]
  exact ArenaPlan.materialize_exact .left f

/-- A parsed operand keeps its AST during construction. Parser snapshots
and compiler snapshots are alternatives in time. This preflight uses the
grammar schedule and the logical builder plan. -/
def heap (cfg : NativeConfig) (s : String) (services : Nat) : Nat :=
  let parser := Grammar.measure cfg.policy s
  match parser.output with
  | .error _ => services + parser.peak
  | .ok (t,kept) => services + max parser.peak (kept + Build.peakBytes (ArenaPlan.reserve t) t)

theorem frontend_cuts {cfg : NativeConfig} {s : String} {t : Parsed} {rs : Resources} (services : Nat)
    (parsed : Parse.run cfg s = .ok t) (room : ArenaPlan.space rs t = true) :
    ∃ f : MatchRelC2Compile.Trace.Fragment rs, ArenaPlan.collect rs t = some f ∧ Build.run rs t = some f.graph ∧
      (∀ n ∈ (Grammar.measure cfg.policy s).cuts, services + n ≤ heap cfg s services) ∧
      (∀ n ∈ cuts f.storage.history,
        services + ((Grammar.measure cfg.policy s).retained + n) ≤ heap cfg s services) := by
  obtain ⟨f,collected,replayed,_,bounded⟩ := planned_cuts parsed room
  simp only [heap,Grammar.run_retained parsed]
  refine ⟨f,collected,replayed,?_,?_⟩
  · intro n hn
    exact Nat.add_le_add_left ((Grammar.Meter.cut_le _ hn).trans (le_max_left _ _)) _
  · intro n hn
    exact Nat.add_le_add_left ((Nat.add_le_add_left (bounded n hn) _).trans (le_max_right _ _)) _

/-- The parser pair releases each index before the next phase. The
second build owns the retained left graph and both original trees. -/
def pairHeap (cfg : NativeConfig) (left right : String) (services : Nat) : Nat :=
  let parser := Grammar.pair cfg.policy left right
  match parser.output with
  | .error _ => services + parser.peak
  | .ok ((a,b),kept) =>
    services + max parser.peak
      (kept + ArenaPlan.required (ArenaPlan.reserve a) (ArenaPlan.reserve b) a b)

theorem frontend_pair_cuts {cfg : NativeConfig} {left right : String} {a b : Parsed}
    {rl rr : Resources} (services : Nat)
    (parsed : SourceRelation.parsePair cfg left right = .ok (a,b))
    (leftRoom : ArenaPlan.space rl a = true) (rightRoom : ArenaPlan.space rr b = true) :
    ∃ lf : MatchRelC2Compile.Trace.Fragment rl, ∃ rf : MatchRelC2Compile.Trace.Fragment rr,
      Build.run rl a = some lf.graph ∧ Build.run rr b = some rf.graph ∧
      (∀ n ∈ (Grammar.pair cfg.policy left right).cuts,
        services + n ≤ pairHeap cfg left right services) ∧
      (∀ n ∈ cuts lf.storage.history,
        services + ((Grammar.pair cfg.policy left right).retained + n) ≤
          pairHeap cfg left right services) ∧
      (∀ n ∈ cuts rf.storage.history,
        services + ((Grammar.pair cfg.policy left right).retained +
          (resident lf.graph.states + n)) ≤ pairHeap cfg left right services) := by
  obtain ⟨l,r⟩ := (SourceRelation.parse_pair_ok ..).mp parsed
  obtain ⟨lf,_,replayedLeft,leftBytes,withinLeft⟩ := planned_cuts l leftRoom
  obtain ⟨rf,_,replayedRight,_,withinRight⟩ := planned_cuts r rightRoom
  have output := Grammar.pair_retained parsed
  simp only [pairHeap,Grammar.Meter.retained,output]
  refine ⟨lf,rf,replayedLeft,replayedRight,?_,?_,?_⟩
  · intro n hn
    exact Nat.add_le_add_left ((Grammar.Meter.cut_le _ hn).trans (le_max_left _ _)) _
  · intro n hn
    have grow : n ≤ ArenaPlan.required (ArenaPlan.reserve a) (ArenaPlan.reserve b) a b :=
      (withinLeft n hn).trans (Nat.le_max_left _ _)
    exact Nat.add_le_add_left ((Nat.add_le_add_left grow _).trans (le_max_right _ _)) _
  · intro n hn
    have grow : resident lf.graph.states + n ≤
        ArenaPlan.required (ArenaPlan.reserve a) (ArenaPlan.reserve b) a b :=
      (Nat.add_le_add leftBytes (withinRight n hn)).trans (Nat.le_max_right _ _)
    exact Nat.add_le_add_left ((Nat.add_le_add_left grow _).trans (le_max_right _ _)) _

end Compiler

end RegexRel.SourceMatch.Resource.FrontendLifetime
