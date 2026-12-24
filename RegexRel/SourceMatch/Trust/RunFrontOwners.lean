module
public import RegexRel.SourceMatch.Trust.RunFront

/-! The paid construction events recover the owners passed to the next
stage. A published arena replaces the prior arena and any pending label. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Match42

open CompilerRefusal (Attempt Policy)
open LiveBuild (BuildCut Owner Plan Receipt treeOwner)
open MatchRelC2Compile.Trace (Storage)
open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)

variable {files : PublicPin.Files}

def FrontInventory (policy : Policy) (es : List LiveBuild.Event) : Front → Prop
  | .syntaxResult _ => es.foldl (LiveBuild.Event.applyOwners policy) [] = []
  | .sizeResult _ => ∃ tree, es.foldl (LiveBuild.Event.applyOwners policy) [] = [treeOwner policy tree]
  | .ready _ b => es.foldl (LiveBuild.Event.applyOwners policy) [] = [.arena b.graph.states,treeOwner policy b.tree]

private theorem erase_prefix (removed kept : List Owner) :
    removed.foldl List.erase (removed ++ kept) = kept := by
  induction removed with
  | nil => rfl
  | cons _ _ ih => simpa only [List.cons_append,List.foldl_cons,List.erase_cons_head] using ih

private theorem write_owners (p : Policy) (tree : Parsed) (a : Attempt rs) :
    (BuildCut.expand a).foldl BuildCut.applyOwners [.arena a.before.arena,treeOwner p tree] =
      [.arena a.after.arena,treeOwner p tree] := by
  change [Owner.arena a.after.arena] ++
    (LiveBuild.clone a.operation ++ [Owner.arena a.before.arena]).foldl List.erase
      (LiveBuild.clone a.operation ++ [Owner.arena a.before.arena,treeOwner p tree]) = _
  rw [show LiveBuild.clone a.operation ++ [Owner.arena a.before.arena,treeOwner p tree] =
    (LiveBuild.clone a.operation ++ [Owner.arena a.before.arena]) ++ [treeOwner p tree] by
    simp only [List.append_assoc,List.singleton_append],erase_prefix]
  rfl

private theorem completed_owners {p : Policy} {tree : Parsed} {finish : α → Storage rs}
    {s : Storage rs} {code : CompilerPrefix.Script rs α}
    (tracked : CompilerRollback.Tracks finish s code) {x : α} (completed : code.run p = .ok x) :
    (LiveBuild.plan code).reference.foldl BuildCut.applyOwners [.arena s.arena,treeOwner p tree] =
      [.arena (finish x).arena,treeOwner p tree] := by
  induction tracked with
  | absent s => cases completed
  | value v => cases completed; rfl
  | @step a next _ _ ih =>
    rw [CompilerPrefix.Script.run] at completed
    cases h : a.blocked p with
    | some reason => rw [h] at completed; cases completed
    | none =>
      rw [h] at completed
      rw [LiveBuild.plan,Plan.reference_walk,List.foldl_append,write_owners]
      exact ih completed

private theorem built_owners {p : Policy} {tree : Parsed} {xs : List (BuildCut (ArenaPlan.reserve tree))}
    {fragment : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve tree)}
    (h : LiveBuild.build p tree = ⟨xs,.ok fragment⟩) :
    xs.foldl BuildCut.applyOwners [.arena [],treeOwner p tree] =
      [.arena fragment.storage.arena,treeOwner p tree] := by
  have run := LiveBuild.build_output p tree
  rw [h] at run
  rw [(Plan.run_success h).1]
  exact completed_owners (CompilerRollback.for_tree_tracks tree) run.symm

private theorem parser_owners (p : Policy) (cuts : List ParserClassTimeline.Cut) :
    (cuts.map LiveBuild.Event.parse).foldl (LiveBuild.Event.applyOwners p) [] = [] := by
  induction cuts with
  | nil => rfl
  | cons cut cuts ih => exact ih

private theorem sized_owners (p : Policy) (size : SizeCheck.Program rows) (cap : Nat)
    (cuts : List ParserClassTimeline.Cut) (tree : Parsed) {es n fragment}
    (h : LiveBuild.continueSized size cap p cuts tree = ⟨es,.ok (n,fragment)⟩) :
    es.foldl (LiveBuild.Event.applyOwners p) [] = [.arena fragment.storage.arena,treeOwner p tree] := by
  cases count : Size.required tree.expr cap with
  | error reason => rw [LiveBuild.size_refused _ _ _ _ _ count] at h; cases h
  | ok result =>
    rw [LiveBuild.size_admitted _ _ _ _ _ count] at h
    cases built : LiveBuild.build p tree with
    | mk paid output =>
      rw [built] at h
      cases output with
      | error fault => cases fault <;> cases h
      | ok f =>
        cases h
        simp only [Receipt.map,Receipt.tag,List.foldl_append]
        rw [parser_owners]
        simp only [List.foldl_cons,List.foldl_nil,List.foldl_map,LiveBuild.Event.applyOwners]
        exact built_owners built

private theorem forward_owners (c : Live.Certificate files) (limits : ParserAllocation.Site → Nat)
    (bytes : Nat) (p : Policy) (cfg : NativeConfig) (text : String) {es : List LiveBuild.Event}
    {out : Live.Constructed} (h : Live.forward c.parser c.guards limits bytes p cfg text = ⟨es,.ok out⟩) :
    FrontInventory p es (Front.ofValue out) := by
  unfold Live.forward at h
  cases scan : c.guards.scan.run text with
  | error fault => rw [scan] at h; cases h; rfl
  | ok u =>
    cases u
    rw [scan] at h
    generalize (Live.enter c.parser limits bytes cfg text).journal = journal at h
    rcases journal with ⟨cuts,halt | (_ | r)⟩
    · cases h
    · cases h
    cases parsed : r.visible.result.output with
    | error fault =>
      simp only [LiveBuild.consumeSized,LiveBuild.consumeUsing,parsed] at h
      cases h
      exact parser_owners p cuts
    | ok tree =>
      rw [LiveBuild.consume_sized_tree _ _ _ _ _ parsed] at h
      cases sized : LiveBuild.continueSized c.guards.size cfg.cap.toNat p cuts tree with
      | mk paid result =>
        rw [sized] at h
        cases result with
        | error fault => cases h
        | ok value =>
          rcases value with ⟨n,fragment⟩
          cases h
          exact sized_owners p _ _ cuts tree sized

theorem front_handoff (c : Live.Certificate files) (limits : ParserAllocation.Site → Nat)
    (bytes : Nat) (policy : Policy) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) {es : List LiveBuild.Event} {v : Front}
    (h : front c limits bytes policy cfg text = ⟨es,.ok v⟩) : FrontInventory policy es v := by
  unfold front Live.prepare at h
  cases run : Live.forward c.parser c.guards limits bytes policy cfg text with
  | mk paid out =>
    rw [run] at h
    cases out with
    | ok value =>
      cases h
      exact forward_owners c limits bytes policy cfg text run
    | error fault =>
      cases fault with
      | invalidDomain => cases h
      | denied cut =>
        cases cut with
        | parse | tree | openArena | build => cases h
        | size cap count =>
          cases count with
          | ok n => cases h
          | error reason =>
            cases h
            have accounted := Live.live_owners c.parser c.guards limits bytes policy cfg text width
            rw [run] at accounted
            obtain ⟨tree,_,_,_,owned⟩ := accounted
            exact ⟨tree,by simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil,
              LiveBuild.Event.applyOwners] using owned⟩

end RegexRel.SourceMatch.Trust.Match42
