module

public import RegexRel.SourceMatch.Trust.ParserClassTimeline
public import RegexRel.SourceMatch.Resource.FrontendLifetime

/-! Compose the decoded bracket allocation trace with the grammar's live expression
vectors. The cursor and every suspended call contribute to each reached cut.
A successful class transfers only its published vector to the enclosing AST.
The opaque non-bracket charset services keep their existing payload contract. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedParserStorage

open SourceMatch.Resource.FrontendLifetime.Grammar (Layer Meter Pending)
open SourceMatch.Resource.FrontendLifetime
open RustParserRecursive (Parsed Sequence nextChar concatNode altNode stopsConcat)
open ParserSites (Result)
open RegexSourceLanguage (Policy)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelB2MirEndpoint (defaultAddress)
open ClassPublicationTimeline (Refusal)
open ClassUnionBudget (Frame)

set_option maxHeartbeats 3000000

abbrev Certificate (files : PublicPin.Files) := ParserClassTimeline.Certificate files

def ceiling : Nat := 2^63

def exceeds (room bytes : Nat) : Bool := decide (room < bytes ∨ ceiling ≤ bytes)

theorem exceeds_false {room bytes : Nat} :
    exceeds room bytes = false ↔ bytes ≤ room ∧ bytes < ceiling := by
  simp [exceeds]

theorem class_frame_liveness (outer : Nat) (f : Frame) :
    outer + f.liveBytes = outer + f.before.bytes + f.afterOldDrop := by
  rw [← (ClassUnionBudget.overlap_drop f).1]
  omega

def classRun (im : ClassAllocation.Image mir) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :=
  ClassPublicationTimeline.run im defaultAddress p (ceiling - 1) s i

/-- Capture every inspected allocation preceding the class result. A failed receipt
has either a first fatal allocation or the sentinel which violates the signed bound. -/
def classCosts (r : ClassPublicationTimeline.Receipt) : List Nat :=
  r.union.meter.accepted.map Frame.liveBytes ++
    match r.output with
    | .error (.union (.overlap f)) => [f.liveBytes]
    | .error (.union _) => [ceiling]
    | _ => r.closing.map ClassPublicationTimeline.Cut.bytes

/-- The storage receipt must move the label and final cursor actually returned by
the parser. A disagreement makes the resource execution ineligible for admission. -/
def classLeaf (r : ClassPublicationTimeline.Receipt) (source : Result Parsed) : Meter Parsed :=
  let (bytes, valid) := match r.output, source with
    | .ok (.ok (label,stop)), .ok ⟨.charSet expected _,next⟩ =>
      (label.bytes, label.rows == expected.val && stop == next)
    | .ok (.error _), .error _ => (0,true)
    | _, _ => (0,false)
  ⟨source.map (fun tree => (tree,bytes)), classCosts r ++ [if valid then bytes else ceiling]⟩

theorem class_leaf_output (r : ClassPublicationTimeline.Receipt) (source : Result Parsed) :
    (classLeaf r source).result = source := by
  cases source <;> rfl

theorem class_leaf_handoff (r : ClassPublicationTimeline.Receipt) (source : Result Parsed)
    (room outer : Nat) (bounded : ∀ n ∈ ((classLeaf r source).hold outer).cuts,
      exceeds room n = false) (tree : Parsed) (success : source = .ok tree) :
    ∃ label, r.output = .ok (.ok (label,tree.next)) ∧
      (classLeaf r source).retained = label.bytes ∧
      ∃ set span, tree.expr = .charSet set span ∧ label.rows = set.val := by
  have impossible (h : ceiling ∈ (classLeaf r source).cuts) : False := by
    have bound := bounded (outer + ceiling) (List.mem_map.mpr ⟨ceiling,h,rfl⟩)
    exact (Nat.not_lt_of_ge (Nat.le_add_left _ _)) (exceeds_false.mp bound).2
  subst source
  obtain ⟨expr,next⟩ := tree
  cases issued : r.output with
  | error =>
    exact (impossible (by simp [classLeaf,issued])).elim
  | ok result =>
    cases result with
    | error =>
      exact (impossible (by simp [classLeaf,issued])).elim
    | ok payload =>
      obtain ⟨label,stop⟩ := payload
      cases expr with
      | charSet expected span =>
        by_cases valid : label.rows == expected.val && stop == next
        · have both : (label.rows == expected.val) = true ∧ (stop == next) = true := by
            simpa only [Bool.and_eq_true] using valid
          obtain ⟨rows, sameStop⟩ := both
          have stopEq : stop = next := eq_of_beq sameStop
          subst stop
          exact ⟨label,rfl,by simp [classLeaf,issued,Meter.retained,Except.map],
            expected,span,rfl,eq_of_beq rows⟩
        · exact (impossible (by simp [classLeaf,issued,valid])).elim
      | _ => exact (impossible (by simp [classLeaf,issued])).elim

def atom (im : ClassAllocation.Image mir) (p : Policy) (s : String) (ready : ClassRoute.Ready)
    (inner : Nat → Meter Parsed) (i : Nat) : Meter Parsed :=
  if nextChar s i = some '[' then
    let source := ParserSites.atomStep p s (fun j => (inner j).result) i
    classLeaf (classRun im p ready i) source
  else Grammar.atom p s inner i

theorem atom_result (im : ClassAllocation.Image mir) (p : Policy) (s : String)
    (ready : ClassRoute.Ready) (inner : Nat → Meter Parsed) (i : Nat) :
    (atom im p s ready inner i).result = ParserSites.atomStep p s (fun j => (inner j).result) i := by
  unfold atom
  split
  · exact class_leaf_output _ _
  · exact Grammar.atom_result _ _ _ _

def layer (im : ClassAllocation.Image mir) (p : Policy) (s : String)
    (ready : ClassRoute.Ready) : Nat → Layer
  | 0 => Grammar.layer p s 0
  | n + 1 =>
    let prev := layer im p s ready n
    ⟨atom im p s ready prev.alt, Grammar.concat p s prev, Grammar.branches s prev,
      Grammar.alt s prev⟩

theorem layer_result (im : ClassAllocation.Image mir) (p : Policy) (s : String)
    (ready : ClassRoute.Ready) (fuel : Nat) :
    let g := layer im p s ready fuel
    let plain := ParserSites.layer p s fuel
    (∀ i, (g.atom i).result = plain.leaf i) ∧
    (∀ v i, (g.concat v i).result = plain.cat i) ∧
    (∀ v i, (g.branches v i).result = plain.branches i) ∧
    (∀ i, (g.alt i).result = plain.alt i) := by
  induction fuel with
  | zero => exact Grammar.layer_result p s 0
  | succ n ih =>
    dsimp only [layer,ParserSites.layer]
    obtain ⟨leaf,cat,bar,root⟩ := ih
    refine ⟨fun i => by simp only [atom_result,root],?_,?_,?_⟩
    · intro v i
      rw [Grammar.concat,ParserSites.concatStep]
      split
      · simp
      · let k (x : Parsed) : Result Sequence := do
          let (body,j) ← ParserSites.repeatAt p s x.expr x.next
          let tail ← (ParserSites.layer p s n).cat j
          pure ⟨body :: tail.expressions,tail.next⟩
        rw [Meter.bind_result _ _ k,Meter.hold_result,leaf]
        intro x bytes
        unfold k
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
      rw [Grammar.branches,ParserSites.branchesStep]
      split
      · let k (x : Sequence) : Result Sequence := do
          let xs ← (ParserSites.layer p s n).branches x.next
          pure ⟨concatNode s (i+1) x.next x.expressions :: xs.expressions,xs.next⟩
        rw [Meter.bind_result _ _ k,Meter.hold_result,cat]
        intro x bytes
        unfold k
        simp only [Meter.observe_after_result]
        rw [Meter.bind_result _ _ (fun xs => .ok
          ⟨concatNode s (i+1) x.next x.expressions :: xs.expressions,xs.next⟩)]
        · rw [bar]
          rfl
        · intro xs total; rfl
      · simp
    · intro i
      rw [Grammar.alt,ParserSites.altStep]
      let k (x : Sequence) : Result Parsed := do
        let xs ← (ParserSites.layer p s n).branches x.next
        pure ⟨altNode s i xs.next (concatNode s i x.next x.expressions) xs.expressions,xs.next⟩
      rw [Meter.bind_result _ _ k,Meter.hold_result,cat]
      intro x bytes
      unfold k
      simp only [Meter.observe_after_result]
      rw [Meter.bind_result _ _ (fun xs => .ok
        ⟨altNode s i xs.next (concatNode s i x.next x.expressions) xs.expressions,xs.next⟩)]
      · rw [bar]
        rfl
      · intro xs total; rfl

def measure (c : Certificate files) (cfg : NativeConfig) (pattern : String)
    (width : pattern.utf8ByteSize < 2^64) : Meter Parsed :=
  let im := ParserClassAllocation.classImage c.base
  let ready := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls pattern width
  let raw := (layer im cfg.policy pattern ready (6 * (pattern.toList.length + 1))).alt 0
  let run := (raw.after fun t bytes =>
    Meter.charge (ParserSites.complete pattern t >>= ParserSites.anchor) bytes).hold
      (Grammar.indexBytes pattern)
  run.observe (2 * Grammar.indexBytes pattern)

theorem measure_result (c : Certificate files) (cfg : NativeConfig) (pattern : String)
    (width : pattern.utf8ByteSize < 2^64) :
    (measure c cfg pattern width).result = ParserSites.parse cfg.policy pattern := by
  rw [measure,Meter.observe_result,Meter.hold_result,
    Meter.bind_result _ _ (fun t => ParserSites.complete pattern t >>= ParserSites.anchor)]
  · unfold ParserSites.parse ParserSites.whole
    rw [(layer_result _ _ _ _ _).2.2.2]
    cases (ParserSites.layer cfg.policy pattern (6 * (pattern.toList.length+1))).alt 0 <;> rfl
  · intro t bytes; exact Meter.charge_result _ _

theorem measure_checked (c : Certificate files) (cfg : NativeConfig) (pattern : String)
    (width : pattern.utf8ByteSize < 2^64) :
    CharsetMatch.parse (ParserClassAllocation.classImage c.base).base.base cfg pattern =
      some ((measure c cfg pattern width).result.mapError Parse.diagnostic) := by
  rw [measure_result, CharsetMatch.parse_exact _ _ _ width, Parse.run, Parse.execute_exact]

def denial (room : Nat) (cuts : List Nat) : Option Nat :=
  cuts.find? (exceeds room)

theorem first_denial {room : Nat} {cuts : List Nat} {bytes : Nat} :
    denial room cuts = some bytes ↔ ∃ before after, cuts = before ++ bytes :: after ∧
      (∀ n ∈ before, n ≤ room ∧ n < ceiling) ∧ (room < bytes ∨ ceiling ≤ bytes) := by
  rw [denial,List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨bad,prior,next,origin,inside⟩
    refine ⟨prior,next,origin,?_,of_decide_eq_true bad⟩
    intro n member
    have pass := inside n member
    apply exceeds_false.mp
    cases h : exceeds room n <;> simp_all
  · rintro ⟨prior,next,origin,inside,bad⟩
    refine ⟨decide_eq_true bad,prior,next,origin,?_⟩
    intro n member
    rw [exceeds_false.mpr (inside n member)]
    rfl

theorem admitted {room : Nat} {cuts : List Nat} :
    denial room cuts = none ↔ ∀ n ∈ cuts, n ≤ room ∧ n < ceiling := by
  simp only [denial,List.find?_eq_none, ← Bool.eq_false_iff,exceeds_false]

theorem nested_holds (m : Meter α) (held outer n : Nat) (member : n ∈ m.cuts) :
    outer + (held + n) ∈ ((m.hold held).hold outer).cuts := by
  exact List.mem_map.mpr ⟨held + n,List.mem_map.mpr ⟨n,member,rfl⟩,rfl⟩

theorem nested_first_branch (pattern : String) (prev : Layer) (i n : Nat)
    (cut : n ∈ (prev.concat Pending.empty i).cuts) :
    48 + n ∈ (Grammar.alt pattern prev i).cuts := by
  have seed : (Pending.first 0).live = 48 := rfl
  unfold Grammar.alt
  rw [seed]
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨n,cut,rfl⟩))

theorem nested_concat_atom (p : Policy) (pattern : String) (prev : Layer)
    (v : Pending) (i n : Nat) (entered : stopsConcat pattern i = false)
    (cut : n ∈ (prev.atom i).cuts) :
    v.live + n ∈ (Grammar.concat p pattern prev v i).cuts := by
  rw [Grammar.concat,ite_eq_right (by simp [entered])]
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨n,cut,rfl⟩))

theorem nested_later_branch (pattern : String) (prev : Layer)
    (v : Pending) (i n : Nat) (entered : nextChar pattern i = some '|')
    (cut : n ∈ (prev.concat Pending.empty (i+1)).cuts) :
    v.live + n ∈ (Grammar.branches pattern prev v i).cuts := by
  rw [Grammar.branches,ite_eq_left entered]
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨n,cut,rfl⟩))

/-- A first-branch class allocates under the current concatenation vector and
the alternation seed, in addition to any enclosing calls. This also holds
if the class or a later parser check fails. -/
theorem nested_first_class (im : ClassAllocation.Image mir) (p : Policy) (pattern : String)
    (ready : ClassRoute.Ready) (fuel i n : Nat) (v : Pending)
    (opening : nextChar pattern i = some '[') (entered : stopsConcat pattern i = false)
    (cut : n ∈ classCosts (classRun im p ready i)) :
    v.live + n ∈
      (Grammar.concat p pattern (layer im p pattern ready (fuel+1)) v i).cuts := by
  apply nested_concat_atom p pattern _ v i n entered
  rw [layer]
  change n ∈ (atom im p pattern ready (layer im p pattern ready fuel).alt i).cuts
  rw [atom,ite_eq_left opening]
  exact List.mem_append.mpr (.inl cut)

theorem nested_denial (m : Meter α) (held outer room n : Nat)
    (inside : n ∈ m.cuts) (over : room < outer + (held + n)) :
    (denial room ((m.hold held).hold outer).cuts).isSome = true := by
  cases h : denial room ((m.hold held).hold outer).cuts with
  | some => rfl
  | none =>
    have paid := (admitted.mp h) _ (nested_holds m held outer n inside)
    exact (Nat.not_lt_of_ge paid.1 over).elim

end RegexRel.SourceMatch.Trust.NestedParserStorage
