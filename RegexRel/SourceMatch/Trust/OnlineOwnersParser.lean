module

public import RegexRel.SourceMatch.Trust.OnlineOwnersClass
public import RegexRel.SourceMatch.Trust.OnlineParser

/-! Propagate the owner invariant through each suspended grammar call,
resumption and class handoff, including requests at which the run stopped. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlineOwnersParser

open OnlineCuts OnlineOwners
open SourceMatch.Resource.FrontendLifetime.Grammar (Pending indexBytes)
open RustParserRecursive (Parsed nextChar)
open RegexSourceLanguage (Policy)
open MatchRelG3RawNfa (NativeConfig)

variable {files : PublicPin.Files}

def LeafOwners (room held cursor : Nat) (text : String) (bracket : Nat → Plan Parsed) : Prop :=
  ∀ i scope, Context room held cursor scope → nextChar text i = some '[' →
    EveryRequest (RequestOK room held cursor) (bracket i scope)

def Owns (room held cursor : Nat) (plan : Plan α) : Prop :=
  ∀ scope, Context room held cursor scope → EveryRequest (RequestOK room held cursor) (plan scope)

def LayerOwners (room held cursor : Nat) (g : Layer) : Prop :=
  (∀ i, Owns room held cursor (g.atom i)) ∧
  (∀ v i, Owns room held cursor (g.concat v i)) ∧
  (∀ v i, Owns room held cursor (g.branches v i)) ∧
  (∀ i, Owns room held cursor (g.alt i))

theorem layer_owners (room held cursor : Nat) (p : Policy) (text : String)
    (bracket : Nat → Plan Parsed) (classes : LeafOwners room held cursor text bracket)
    (n : Nat) : LayerOwners room held cursor (layer p text bracket n) := by
  induction n with
  | zero =>
    dsimp only [layer,LayerOwners,Owns]
    refine ⟨?_,?_,?_,?_⟩
    · intro i scope ctx
      exact context_charge ctx .cutoff i 0 _ (by intro h; cases h) rfl
    · intro v i scope ctx
      dsimp only [hold]
      exact context_charge (ctx.extend (owner := .concat i v) trivial) .cutoff i 0 _
        (by intro h; cases h) rfl
    · intro v i scope ctx
      dsimp only [hold]
      exact context_charge (ctx.extend (owner := .branches i v) trivial) .cutoff i 0 _
        (by intro h; cases h) rfl
    · intro i scope ctx
      exact context_charge ctx .cutoff i 0 _ (by intro h; cases h) rfl
  | succ n ih =>
    dsimp only [layer,LayerOwners,Owns]
    obtain ⟨atoms,cats,bars,alts⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · intro i scope ctx
      unfold atom
      split
      · exact classes i scope ctx ‹_›
      · split
        · apply after_requests _ _ _ _ (alts _ _ ctx)
          intro x bytes
          exact context_charge ctx .group i bytes _ (by intro h; cases h) trivial
        · exact context_charge ctx .leaf i _ _ (by intro h; cases h) trivial
    · intro v i scope ctx
      unfold concat
      split
      · exact context_done (ctx.extend (owner := .finalizing i v) trivial) .concatEnd i
          v.retained _ (by intro h; cases h) ⟨v,scope.owners,rfl,rfl⟩
      · have suspended := ctx.extend (owner := .concat i v) trivial
        apply after_requests _ scope (hold (.concat i v) _) _ (atoms i _ suspended)
        intro x bytes
        apply after_requests
        · refine context_charge suspended .repeat i bytes _ (by intro h; cases h) ?_
          exact ⟨v,scope.owners,rfl⟩
        rintro ⟨body,j,kept⟩ _
        apply after_requests
        · exact context_observe ctx (.concatPush v kept) j (v.pushPeak kept) _
            (by intro h; cases h) rfl (cats (v.push kept) j _ ctx)
        intro tail total
        exact context_done ctx .concatReturn i total _ (by intro h; cases h) trivial
    · intro v i scope ctx
      unfold branches
      split
      · have suspended := ctx.extend (owner := .branches i v) trivial
        apply after_requests _ scope (hold (.branches i v) _) _ (cats .empty (i+1) _ suspended)
        intro x bytes
        apply after_requests
        · exact context_observe ctx (.altPush v bytes) x.next (v.pushPeak bytes) _
            (by intro h; cases h) rfl (bars (v.push bytes) x.next _ ctx)
        intro xs total
        exact context_done ctx .branchReturn i total _ (by intro h; cases h) trivial
      · exact context_done (ctx.extend (owner := .finalizing i v) trivial) .branchesEnd i
          v.retained _ (by intro h; cases h) ⟨v,scope.owners,rfl,rfl⟩
    · intro i scope ctx
      unfold alt
      apply after_requests _ scope (hold (.seed i) _) _ (cats .empty i _ (ctx.extend (owner := .seed i) trivial))
      intro x bytes
      apply after_requests
      · exact context_observe ctx (.initialize bytes) i (Pending.first bytes).live _
          (by intro h; cases h) rfl (bars (Pending.first bytes) x.next _ ctx)
      intro xs total
      exact context_done ctx .altReturn i total _ (by intro h; cases h) trivial

theorem run_owners (c : NestedParserStorage.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    EveryRequest (RequestOK room held (indexBytes text)) (OnlineParser.run c cfg text width room held) := by
  let im := ParserClassAllocation.classImage c.base
  let ready := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls text width
  let bracket := ClassLivePublicationRun.classPlan im cfg.policy ready
  have same : ready.state.input = text := by unfold ready; rw [ClassRoute.boot_exact] <;> rfl
  have classes : LeafOwners room held (indexBytes text) text bracket := by
    intro i scope ctx head
    dsimp only [bracket]
    rw [ClassLivePublicationRun.global_exact]
    exact OnlineOwnersClass.class_owners im cfg.policy ready i scope ctx (by simpa only [same] using head)
  have layer := layer_owners room held (indexBytes text) cfg.policy text bracket classes
    (6 * (text.toList.length + 1))
  unfold OnlineParser.run
  rw [OnlineParser.plan_exact]
  unfold OnlineParser.sourcePlan observe
  apply issued _ _ _ _ _ _
  · exact ⟨⟨rfl,by simp⟩,rfl,⟨rfl,rfl⟩⟩
  · have ctx := cursor_enter room held (indexBytes text)
    apply after_requests _ _ _ _ (layer.2.2.2 0 _ ctx)
    intro t bytes
    exact context_charge ctx .finish t.next bytes _ (by intro h; cases h) trivial

theorem run_totals (c : NestedParserStorage.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    EveryRequest (fun r : Request => r.scope.room = room ∧
      r.scope.held = held + (r.scope.owners.map OnlineCuts.Owner.bytes).sum)
      (OnlineParser.run c cfg text width room held) :=
  weaken (run_owners c cfg text width room held) (fun _ h => h.totals)

end RegexRel.SourceMatch.Trust.OnlineOwnersParser
