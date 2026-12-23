module

public import RegexRel.SourceMatch.Trust.OnlineOwnersClass
public import RegexRel.SourceMatch.Trust.OnlineParser

/-! The scalar suffix gives a decreasing bound for every recursive
grammar call. This bound excludes even a denied cutoff request. Budget
denial and parser errors can only shorten the reached request prefix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineDepth

open OnlineCuts OnlineOwners
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter Pending)
open RustParserRecursive (Parsed Sequence nextChar stopsConcat)
open ParserSites (Result)
open RegexSourceLanguage (Policy)
open MatchRelG3RawNfa (NativeConfig)

variable {files : PublicPin.Files} {mir : String}

def Room (text : String) (fuel phase pos : Nat) : Prop :=
  pos ≤ text.toList.length ∧ 6 * (text.toList.length - pos) + phase ≤ fuel

def Ordinary (r : Request) : Prop := r.site ≠ .cutoff

private theorem charge_ordinary (scope : Scope) (site : Site) (pos bytes : Nat)
    (value : Unit → Result α) (ordinary : site ≠ .cutoff) :
    EveryRequest Ordinary (charge site pos bytes value scope) :=
  issued Ordinary _ _ _ _ _ ordinary (no_requests _ _)

private theorem done_ordinary (scope : Scope) (site : Site) (pos bytes : Nat)
    (value : Unit → α) (ordinary : site ≠ .cutoff) :
    EveryRequest Ordinary (done site pos bytes value scope) :=
  charge_ordinary scope site pos bytes (fun _ => .ok (value ())) ordinary

private theorem observe_ordinary (scope : Scope) (site : Site) (pos bytes : Nat)
    (next : Unit → Plan α) (ordinary : site ≠ .cutoff)
    (later : EveryRequest Ordinary (next () scope)) :
    EveryRequest Ordinary (observe site pos bytes next scope) :=
  issued Ordinary _ _ _ _ _ ordinary later

private theorem output_of_follow (room : Nat) (cuts : List Nat) (value : α) {seen : α}
    (h : (LiveBudget.follow room cuts ([],.ok value)).2 = .ok seen) :
    value = seen := by
  induction cuts with
  | nil => exact Except.ok.inj h
  | cons bytes rest ih =>
    change (LiveBudget.step room bytes (LiveBudget.follow room rest ([],.ok value))).2 = _ at h
    unfold LiveBudget.step at h
    split at h
    · contradiction
    · exact ih h

theorem successful {plan : Plan α} {meter : Meter α} (spec : Models plan meter)
    {scope : Scope} {value : α} {bytes : Nat}
    (seen : (plan scope).result = .ok (.ok (value,bytes))) : meter.result = .ok value := by
  have h := congrArg Prod.snd (spec scope)
  simp only [inspect,seen,Except.mapError] at h
  have eq := output_of_follow _ _ _ h.symm
  simp [Meter.result,eq,Except.map]

theorem after_reached {P : Request → Prop} {scope : Scope} {plan : Plan α}
    {next : α → Nat → Plan β} (before : EveryRequest P (plan scope))
    (later : ∀ x bytes, (plan scope).result = .ok (.ok (x,bytes)) →
      EveryRequest P (next x bytes scope)) :
    EveryRequest P (after plan next scope) := by
  apply chained _ _ _ before
  rintro (e|⟨x,bytes⟩) observed
  · exact no_requests _ _
  · exact later x bytes observed

theorem charge_result {scope : Scope} {site : Site} {pos bytes : Nat}
    {value : Unit → Result α} {x : α} {kept : Nat}
    (h : (charge site pos bytes value scope).result = .ok (.ok (x,kept))) :
    value () = .ok x ∧ kept = bytes := by
  unfold charge issue at h
  dsimp only at h
  split at h
  · contradiction
  · have paid := Except.ok.inj h
    cases v : value () with
    | error e => simp [v,Except.map] at paid
    | ok a =>
      simp only [v,Except.map] at paid
      have kept := Prod.mk.inj (Except.ok.inj paid)
      exact ⟨congrArg Except.ok kept.1,kept.2.symm⟩

private theorem char_inside {text : String} {pos : Nat} {c : Char}
    (h : nextChar text pos = some c) : pos + 1 ≤ text.toList.length := by
  obtain ⟨e,found,_⟩ := Option.map_eq_some_iff.mp h
  exact (RustParserStream.bump_success text pos e found).2.1

private theorem repeat_progress (p : Policy) (text : String) (x : Parsed)
    (inside : x.next ≤ text.toList.length) {body : RustAstAdapter.Expr} {next : Nat}
    (h : ParserSites.repeatAt p text x.expr x.next = .ok (body,next)) :
    x.next ≤ next ∧ next ≤ text.toList.length := by
  have original := (ParserSites.repeat_eq p text x.expr x.next).symm.trans (congrArg ParserSites.forget h)
  rcases RustParserRepeat.parse_repeat_contract p text x.expr x.next body next original with
    ⟨_,_,rfl⟩ | ⟨bounds,quant,_,_,rfl,_,_,_⟩
  · exact ⟨le_rfl,inside⟩
  · obtain ⟨advances,safe⟩ := RustParserRepeat.quantifier_progress p text x.next bounds quant
    exact ⟨advances.le,safe⟩

theorem layer_depth (im : ClassAllocation.Image mir) (p : Policy) (text : String)
    (ready : ClassRoute.Ready) (bracket : Nat → Plan Parsed)
    (model : ClassPlan im p text ready bracket)
    (classes : ∀ i, nextChar text i = some '[' → ∀ scope, EveryRequest Ordinary (bracket i scope))
    (fuel : Nat) :
    let g := layer p text bracket fuel
    (∀ i, Room text fuel 1 i → ∀ scope, EveryRequest Ordinary (g.atom i scope)) ∧
    (∀ v i, Room text fuel 2 i → ∀ scope, EveryRequest Ordinary (g.concat v i scope)) ∧
    (∀ v i, Room text fuel 2 i → ∀ scope, EveryRequest Ordinary (g.branches v i scope)) ∧
    (∀ i, Room text fuel 3 i → ∀ scope, EveryRequest Ordinary (g.alt i scope)) := by
  induction fuel with
  | zero =>
    refine ⟨?_,?_,?_,?_⟩
    · intro i h; unfold Room at h; omega
    · intro v i h; unfold Room at h; omega
    · intro v i h; unfold Room at h; omega
    · intro i h; unfold Room at h; omega
  | succ n ih =>
    dsimp only [layer]
    obtain ⟨leaf,cat,bar,alts⟩ := ih
    have models := layer_exact im p text ready bracket model n
    have output := NestedParserStorage.layer_result im p text ready n
    have eq := ParserSites.layer_eq p text n
    obtain ⟨atomMoves,catMoves,_,_⟩ := RustParserRecursive.phases_progress p text n
    have atomMove (i : Nat) (x : Parsed) (bytes : Nat) (scope : Scope)
        (h : ((layer p text bracket n).atom i scope).result = .ok (.ok (x,bytes))) :
        i < x.next ∧ x.next ≤ text.toList.length := by
      have fromModel := successful (models.1 i) h
      rw [output.1 i] at fromModel
      exact atomMoves _ _ (by rw [← eq.1 i,fromModel]; rfl)
    have catMove (v : Pending) (i : Nat) (x : Sequence) (bytes : Nat) (scope : Scope)
        (inside : i ≤ text.toList.length)
        (h : ((layer p text bracket n).concat v i scope).result = .ok (.ok (x,bytes))) :
        i ≤ x.next ∧ x.next ≤ text.toList.length := by
      have fromModel := successful (models.2.1 v i) h
      rw [output.2.1 v i] at fromModel
      obtain ⟨forward,safe,_⟩ := catMoves _ _ inside (by rw [← eq.2.1 i,fromModel]; rfl)
      exact ⟨forward,safe⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i enough scope
      unfold atom
      split
      · exact classes _ ‹_› _
      · split
        · rename_i group
          have inside := char_inside group.1
          have inner : Room text n 3 (i+1) := by unfold Room at *; omega
          apply after_requests _ _ _ _ (alts _ inner _)
          intro t bytes
          exact charge_ordinary _ _ _ _ _ (by intro h; cases h)
        · exact charge_ordinary _ _ _ _ _ (by intro h; cases h)
    · intro v i enough scope
      unfold concat
      split
      · exact done_ordinary _ _ _ _ _ (by intro h; cases h)
      · have inner : Room text n 1 i := by unfold Room at *; omega
        apply after_reached (scope := scope) (plan := hold (.concat i v) _) (leaf _ inner _)
        intro x bytes reached
        have moved := atomMove i x bytes _ reached
        apply after_reached
        · exact charge_ordinary _ _ _ _ _ (by intro h; cases h)
        rintro ⟨body,j,kept⟩ _ repeated
        obtain ⟨returned,_⟩ := charge_result repeated
        have read : ParserSites.repeatAt p text x.expr x.next = .ok (body,j) := by
          cases h : ParserSites.repeatAt p text x.expr x.next with
          | error f => rw [h] at returned; contradiction
          | ok result =>
            obtain ⟨found,stop⟩ := result
            rw [h] at returned
            have same := Except.ok.inj returned
            cases same
            rfl
        have advanced := repeat_progress p text x moved.2 read
        have enoughMore : Room text n 2 j := by unfold Room at *; omega
        apply after_requests
        · exact observe_ordinary _ _ _ _ _ (by intro h; cases h) (cat _ _ enoughMore _)
        intro tail total
        exact done_ordinary _ _ _ _ _ (by intro h; cases h)
    · intro v i enough scope
      unfold branches
      split
      · have inside := char_inside (show nextChar text i = some '|' from ‹_›)
        have inner : Room text n 2 (i+1) := by unfold Room at *; omega
        apply after_reached (scope := scope) (plan := hold (.branches i v) _) (cat _ _ inner _)
        intro x bytes reached
        obtain ⟨advanced,safe⟩ := catMove .empty (i+1) x bytes _ inside reached
        have enoughMore : Room text n 2 x.next := by unfold Room at *; omega
        apply after_requests
        · exact observe_ordinary _ _ _ _ _ (by intro h; cases h) (bar _ _ enoughMore _)
        intro tail total
        exact done_ordinary _ _ _ _ _ (by intro h; cases h)
      · exact done_ordinary _ _ _ _ _ (by intro h; cases h)
    · intro i enough scope
      unfold alt
      have inner : Room text n 2 i := by unfold Room at *; omega
      apply after_reached (scope := scope) (plan := hold (.seed i) _) (cat _ _ inner _)
      intro x bytes reached
      obtain ⟨advanced,safe⟩ := catMove .empty i x bytes _ inner.1 reached
      have enoughMore : Room text n 2 x.next := by unfold Room at *; omega
      apply after_requests
      · exact observe_ordinary _ _ _ _ _ (by intro h; cases h) (bar _ _ enoughMore _)
      intro tail total
      exact done_ordinary _ _ _ _ _ (by intro h; cases h)

theorem no_cutoff (c : NestedParserStorage.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    EveryRequest Ordinary (OnlineParser.run c cfg text width room held) := by
  let im := ParserClassAllocation.classImage c.base
  let ready := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text width
  let bracket := ClassLivePublicationRun.classPlan im cfg.policy ready
  have same : ready.state.input = text := by unfold ready; rw [ClassRoute.boot_exact] <;> rfl
  have model := ClassLivePublicationRun.represents im cfg.policy ready
  rw [same] at model
  have classes (i : Nat) (_opening : nextChar text i = some '[') (scope : Scope) :
      EveryRequest Ordinary (bracket i scope) := by
    dsimp only [bracket]
    rw [ClassLivePublicationRun.global_exact]
    exact OnlineOwnersClass.class_sites im cfg.policy ready i scope
  have proof := layer_depth im cfg.policy text ready bracket model classes (6 * (text.toList.length + 1))
  unfold OnlineParser.run
  rw [OnlineParser.plan_exact]
  unfold OnlineParser.sourcePlan observe
  apply issued Ordinary _ _ _ _ _
  · intro h; cases h
  · have enough : Room text (6 * (text.toList.length + 1)) 3 0 := by unfold Room; omega
    apply after_requests _ _ _ _ (proof.2.2.2 0 enough _)
    intro t bytes
    exact charge_ordinary _ _ _ _ _ (by intro h; cases h)

end RegexRel.SourceMatch.Trust.OnlineDepth
