module

public import RegexRel.SourceRelation.Checked.FrontendStorage
public import RegexRel.SourceRelation.Checked.LiveStorage
public import RegexRel.SourceMatch.Trust.LiveBuildSize
public import RegexRel.SourceMatch.Size

/-! Builder payload from the input bytes and the G2 state counts. Both ASTs
remain resident. The right arena starts after the left arena has settled.
A write can also hold both buffers of a relocating vector and one owned
label. The strides and vector capacities are those of the forward builder. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Peak

open SourceMatch
open SourceMatch.Resource (scalarSlots retainedAstBytes retainedNodeAllowance retainedPatternBytes)
open SourceMatch.Trust
open SourceMatch.Resource
open MatchRelC1ReverseSeed (intervalBytes stateBytes usizeBytes transitionBytes)
open MatchRelC1NfaResource (requestCeiling)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (wordMax)
open MatchRelC2Compile.Trace (History Storage)
open RustParserRecursive (Parsed)
open RustNfaArena (Arena ArenaWF Nfa Resources edgeCount labelAdmitted)
open RustAstAdapter (CheckedSet)
open RustNfaCompile (stateCost edgeCost)
open Resource.LiveStorage (Growth)

/-- Pinned builder `Vec` capacity has a four-slot minimum and doubles on a push. -/
def builderGrowth : Growth := ⟨4,2⟩

/-- One finished arena, including labels and both vectors of every row. -/
def graphBytes (states : Nat) : Nat :=
  builderGrowth.frozen stateBytes states + Build.perRow * states + Build.perEdge * (2 * states)

/-- Both sides of a move and the temporary label of a transition. -/
def moveBytes (states : Nat) : Nat := 2 * graphBytes states + intervalBytes * 0x110000

/-- Retained heap for up to two ASTs. Each parse allows two extra nodes. -/
def builderTreesBytes (bytes : Nat) : Nat := retainedNodeAllowance * (bytes + 4)

/-- At most one arena is under construction at a time. For a unary request
one can use zero as the right state count. -/
def builderBytes (bytes left right : Nat) : Nat :=
  builderTreesBytes bytes + max (moveBytes left) (graphBytes left + moveBytes right)

theorem graphBytes_eq (n : Nat) : graphBytes n = 192 + 17826176 * n := by
  unfold graphBytes builderGrowth Growth.frozen Growth.slots Build.perRow Build.perEdge
    stateBytes usizeBytes transitionBytes intervalBytes
  dsimp only
  omega

theorem moveBytes_eq (n : Nat) : moveBytes n = 8913280 + 35652352 * n := by
  unfold moveBytes intervalBytes
  rw [graphBytes_eq]
  omega

theorem builderTreesBytes_eq (bytes : Nat) : builderTreesBytes bytes = 17826064 * (bytes + 4) := by
  rfl

theorem builderBytes_mono {b b' l l' r r' : Nat} (hb : b ≤ b') (hl : l ≤ l') (hr : r ≤ r') :
    builderBytes b l r ≤ builderBytes b' l' r' := by
  simp only [builderBytes,builderTreesBytes_eq,graphBytes_eq,moveBytes_eq]
  omega

theorem builderBytes_width {bytes l r : Nat} (input : bytes ≤ 2 * 2^20)
    (left : l ≤ 2^20) (right : r ≤ 2^20) : builderBytes bytes l r < 2^63 / 8 :=
  (builderBytes_mono input left right).trans_lt (by
    norm_num [builderBytes, builderTreesBytes_eq, moveBytes_eq, graphBytes_eq])

private theorem ceiling_le_builderGrowth (n : Nat) : requestCeiling 4 n ≤ builderGrowth.slots n := by
  change requestCeiling 4 n ≤ 4 + 2 * n
  unfold requestCeiling
  omega

/-- The old and fresh capacities of a vector are both charged while it moves. -/
theorem builder_vector_relocation (stride : Nat) {old fresh n : Nat} (ho : old ≤ n) (hf : fresh ≤ n) :
    stride * ArenaPlan.capacity old + stride * ArenaPlan.capacity fresh ≤ builderGrowth.resizing stride n :=
  builderGrowth.relocation_fits stride n _ _
    (((ArenaPlan.capacity_bounds old).2.trans (MatchRelC1NfaResource.request_ceiling_mono ho)).trans
      (ceiling_le_builderGrowth n))
    (((ArenaPlan.capacity_bounds fresh).2.trans (MatchRelC1NfaResource.request_ceiling_mono hf)).trans
      (ceiling_le_builderGrowth n))

theorem plannedBytes_le {rs : Resources} {tree : Parsed} {n : Nat}
    (states : stateCost rs.wordMax tree.expr ≤ n) : Build.plannedBytes rs tree ≤ graphBytes n := by
  have slots := (MatchRelC1NfaResource.request_ceiling_mono (minimum := 4) states).trans
    (ceiling_le_builderGrowth n)
  have edges := Size.edge_le rs.wordMax tree.expr states
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ slots) (Nat.mul_le_mul_left _ states))
    (Nat.mul_le_mul_left _ edges)

theorem peakBytes_le {rs : Resources} {tree : Parsed} {n : Nat}
    (states : stateCost rs.wordMax tree.expr ≤ n) : Build.peakBytes rs tree ≤ moveBytes n :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (plannedBytes_le states)) _

private theorem builder_rows_le {rs : Resources} {arena : Arena} {n : Nat}
    (wf : ArenaWF rs arena) (states : arena.length ≤ n) (edges : edgeCount arena ≤ 2 * n) :
    (arena.map Build.rowBytes).sum ≤ Build.perRow * n + Build.perEdge * (2 * n) :=
  (Build.rows_bytes_le arena wf.labels).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ states) (Nat.mul_le_mul_left _ edges))

private theorem add_move_payloads (states rows edges temporary : Nat) :
    2 * states + ((rows + edges) + (rows + edges) + temporary) =
      2 * (states + rows + edges) + temporary := by omega

/-- Bound coexistence of two snapshots. Row payloads include separate label
owners, and the pending label can coexist with both snapshots. -/
theorem builder_move_payload_le {rs : Resources} {old new : Arena} {label : CheckedSet} {n : Nat}
    (before : ArenaWF rs old) (after : ArenaWF rs new) (valid : labelAdmitted label = true)
    (lo : old.length ≤ n) (ln : new.length ≤ n)
    (eo : edgeCount old ≤ 2 * n) (en : edgeCount new ≤ 2 * n) :
    Build.payload old + Build.payload new + intervalBytes * label.val.length ≤ moveBytes n := by
  have hlo := (MatchRelC1NfaResource.request_ceiling_mono (minimum := 4) lo).trans (ceiling_le_builderGrowth n)
  have hln := (MatchRelC1NfaResource.request_ceiling_mono (minimum := 4) ln).trans (ceiling_le_builderGrowth n)
  have move := builderGrowth.relocation_fits stateBytes n _ _ hlo hln
  have older := builder_rows_le before lo eo
  have newer := builder_rows_le after ln en
  have pending := Nat.mul_le_mul_left intervalBytes
    (RustCostedBuilderPreflightBudget.unicode_label_length_bound label valid)
  calc
    Build.payload old + Build.payload new + intervalBytes * label.val.length =
        (stateBytes * requestCeiling 4 old.length + stateBytes * requestCeiling 4 new.length) +
          ((old.map Build.rowBytes).sum + (new.map Build.rowBytes).sum +
            intervalBytes * label.val.length) := by
      unfold Build.payload
      ac_rfl
    _ ≤ builderGrowth.resizing stateBytes n +
        ((Build.perRow * n + Build.perEdge * (2 * n)) +
          (Build.perRow * n + Build.perEdge * (2 * n)) + intervalBytes * 0x110000) :=
      Nat.add_le_add move (Nat.add_le_add (Nat.add_le_add older newer) pending)
    _ = moveBytes n := add_move_payloads (builderGrowth.frozen stateBytes n)
      (Build.perRow * n) (Build.perEdge * (2 * n)) (intervalBytes * 0x110000)

theorem builder_plan_during {owner : ArenaPlan.Owner} {rs : Resources} {s : String}
    {t : Parsed} {g : Nfa} {f : MatchRelC2Compile.Trace.Fragment rs} {prior budget : Nat}
    (plan : ArenaPlan.Plan owner rs t g f) (built : Build.Evidence rs s t g)
    (limit : prior + moveBytes g.states.length ≤ budget) : ArenaPlan.During f prior budget := by
  intro old ho new hn label valid
  have graph : f.storage.arena = g.states := congrArg Nfa.states plan.compiled
  have countEdges : edgeCount g.states ≤ 2 * g.states.length :=
    built.edges ▸ Size.edge_le rs.wordMax t.expr built.states.ge
  obtain ⟨lo,eo⟩ := f.storage.history.snapshot_counts old ho
  obtain ⟨ln,en⟩ := f.storage.history.snapshot_counts new hn
  rw [graph] at lo eo ln en
  have before := MatchRelC1NfaResource.builder_prefix_wf (f.storage.history.certifies_snapshots old ho)
  have after := MatchRelC1NfaResource.builder_prefix_wf (f.storage.history.certifies_snapshots new hn)
  exact (Nat.add_le_add_left (builder_move_payload_le before after valid lo ln
    (eo.trans countEdges) (en.trans countEdges)) _).trans limit

theorem graphSize_eq_required {rs : Resources} {s : String} {tree : Parsed} {g : Nfa} {cap n : Nat}
    (machine : rs.wordMax = wordMax) (ev : Build.Evidence rs s tree g)
    (counted : Size.required tree.expr cap = .ok n) : g.states.length = n := by
  rw [ev.states,machine,(Size.required_sound counted).1]

private theorem history_here {rs : Resources} {a : Arena} (h : History rs a) : a ∈ h.snapshots := by
  cases h <;> simp [History.snapshots]

theorem graph_payload_le {rs : Resources} {s : String} {tree : Parsed} {g : Nfa}
    (ev : Build.Evidence rs s tree g) : Build.payload g.states ≤ graphBytes g.states.length := by
  obtain ⟨f,_,same,space⟩ := ev.capacity
  have bound : Build.payload g.states ≤ Build.plannedBytes rs tree := by
    rw [← same]
    exact (space _ (history_here f.storage.history)).2
  exact bound.trans (plannedBytes_le ev.states.ge)

private theorem source_scalar_count (s : String) : scalarSlots s ≤ s.utf8ByteSize :=
  MatchRelB2MirSafety.scalar_count_input s

theorem builder_tree_bytes {cfg : NativeConfig} {s : String} {t : Parsed}
    (parsed : Parse.run cfg s = .ok t) : retainedAstBytes t.expr ≤ builderTreesBytes s.utf8ByteSize :=
  (FrontendStorage.retained_ast parsed).trans
    (Nat.mul_le_mul_left retainedNodeAllowance (show scalarSlots s + 2 ≤ s.utf8ByteSize + 4 from by
      have := source_scalar_count s
      omega))

theorem builder_trees_bytes {cfg : NativeConfig} {s u : String} {t v : Parsed}
    (left : Parse.run cfg s = .ok t) (right : Parse.run cfg u = .ok v) :
    retainedAstBytes t.expr + retainedAstBytes v.expr ≤ builderTreesBytes (s.utf8ByteSize + u.utf8ByteSize) := by
  have ht := FrontendStorage.retained_ast left
  have hv := FrontendStorage.retained_ast right
  refine (Nat.add_le_add ht hv).trans ?_
  rw [retainedPatternBytes,retainedPatternBytes,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hs := source_scalar_count s
  have hu := source_scalar_count u
  omega

theorem builder_left_fit {held bytes l r : Nat} (fit : held ≤ builderTreesBytes bytes) :
    held + moveBytes l ≤ builderBytes bytes l r :=
  Nat.add_le_add fit (Nat.le_max_left _ _)

theorem builder_right_fit {held trees graph bytes l r : Nat} (owned : held ≤ trees + graph)
    (ht : trees ≤ builderTreesBytes bytes) (hg : graph ≤ graphBytes l) :
    held + moveBytes r ≤ builderBytes bytes l r := by
  apply (Nat.add_le_add_right (owned.trans (Nat.add_le_add ht hg)) _).trans
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_max_right _ _) _

/-- A successful unary frontend can charge the actual construction history by
its input and graph size, even though its original quota used the build plan. -/
theorem builder_single {cfg : NativeConfig} {rs : Resources} {s : String} {t : Parsed} {g : Nfa}
    {owner : ArenaPlan.Owner} {budget : Nat} (parsed : Parse.run cfg s = .ok t)
    (built : FrontendStorage.Construct owner rs s t g (retainedAstBytes t.expr) budget) :
    ∃ f : MatchRelC2Compile.Trace.Fragment rs, ArenaPlan.Plan owner rs t g f ∧
      ArenaPlan.During f (retainedAstBytes t.expr) (builderBytes s.utf8ByteSize g.states.length 0) := by
  obtain ⟨f, plan, _⟩ := built.relocation
  exact ⟨f,plan,builder_plan_during plan built.evidence (builder_left_fit (builder_tree_bytes parsed))⟩

/-- Both syntax trees stay live for both builders. During the second build,
the first arena is also charged once at its retained size. -/
theorem builder_pair {cfg : NativeConfig} {rs ss : Resources} {s u : String} {t v : Parsed} {g h : Nfa}
    {budget : Nat} (ps : Parse.run cfg s = .ok t) (pu : Parse.run cfg u = .ok v)
    (l : FrontendStorage.Construct .left rs s t g (retainedAstBytes t.expr + retainedAstBytes v.expr) budget)
    (r : FrontendStorage.Construct .right ss u v h
      (retainedAstBytes t.expr + retainedAstBytes v.expr + Build.payload g.states) budget) :
    let trees := retainedAstBytes t.expr + retainedAstBytes v.expr
    let cap := builderBytes (s.utf8ByteSize + u.utf8ByteSize) g.states.length h.states.length
    (∃ f : MatchRelC2Compile.Trace.Fragment rs, ArenaPlan.Plan .left rs t g f ∧ ArenaPlan.During f trees cap) ∧
    (∃ f : MatchRelC2Compile.Trace.Fragment ss, ArenaPlan.Plan .right ss v h f ∧
      ArenaPlan.During f (trees + Build.payload g.states) cap) := by
  dsimp only
  have ht := builder_trees_bytes ps pu
  obtain ⟨f, left, _⟩ := l.relocation
  obtain ⟨k, right, _⟩ := r.relocation
  exact ⟨⟨f,left,builder_plan_during left l.evidence (builder_left_fit ht)⟩,
    ⟨k,right,builder_plan_during right r.evidence (builder_right_fit le_rfl ht (graph_payload_le l.evidence))⟩⟩

open LiveBuild (BuildCut Check Event Fault Plan Receipt)

/-- Before a write is admitted, the prior arena and the label clone can
coexist. The relocation cut charges the new arena plus the old buffer.
On a denial the requested payload bounds the still-owned inventory. -/
def builderCutBytes (p : CompilerRefusal.Policy) (cut : BuildCut rs) : Nat :=
  match cut.check with
  | .relocation => cut.attempt.relocation p
  | _ => cut.attempt.argument p

private theorem ordered_cuts {rs : Resources} {arena : Arena} (h : History rs arena)
    (tail : List (CompilerRefusal.Attempt rs)) (a : CompilerRefusal.Attempt rs)
    (found : a ∈ CompilerRefusal.ordered h tail) :
    a ∈ tail ∨ ∀ n ∈ FrontendLifetime.Compiler.event a.before.arena a.after.arena a.operation,
      n ∈ FrontendLifetime.Compiler.cuts h := by
  induction h generalizing tail with
  | start => exact Or.inl found
  | state prior id step ih
  | epsilon prior src dst step ih
  | transition prior src dst label step ih =>
    rw [CompilerRefusal.ordered] at found
    rcases ih _ found with recent | earlier
    · rcases List.mem_cons.mp recent with rfl | mem
      · exact Or.inr fun _ seen => List.mem_append.mpr (.inl seen)
      · exact Or.inl mem
    · exact Or.inr fun n seen => List.mem_append.mpr (.inr (earlier n seen))

theorem builder_cut_planned {rs : Resources} {tree : Parsed} {store : Storage rs}
    {cut : BuildCut rs} (p : CompilerRefusal.Policy)
    (found : cut.attempt ∈ CompilerRefusal.attempts store)
    (bounded : ∀ n ∈ FrontendLifetime.Compiler.cuts store.history, n ≤ Build.peakBytes rs tree) :
    builderCutBytes p cut ≤ p.held + Build.peakBytes rs tree := by
  have cuts := (ordered_cuts store.history [] _ found).resolve_left (by simp)
  obtain ⟨attempt,check⟩ := cut
  have left : attempt.argument p ≤ p.held + Build.peakBytes rs tree := by
    unfold CompilerRefusal.Attempt.argument
    exact Nat.add_le_add_left (bounded _ (cuts _ (by simp [FrontendLifetime.Compiler.event]))) _
  have right : attempt.relocation p ≤ p.held + Build.peakBytes rs tree := by
    unfold CompilerRefusal.Attempt.relocation
    exact Nat.add_le_add_left (bounded _ (cuts _ (by simp [FrontendLifetime.Compiler.event]))) _
  cases check <;> first | exact left | exact right

private theorem journal_visited_reference {Cut α : Type} (denied : Cut → Bool)
    (code : Plan Cut α) {cut : Cut}
    (seen : cut ∈ (code.run denied).paid ∨ (code.run denied).output = .error (.denied cut)) :
    cut ∈ code.reference := by
  induction code with
  | done out => cases out <;> simp [Plan.run] at seen
  | issue here resume ih =>
    cases rejected : denied here with
    | true =>
      simp [Plan.run,rejected] at seen
      simp [Plan.reference,seen]
    | false =>
      simp only [Plan.run,rejected,Bool.false_eq_true,↓reduceIte,Receipt.prepend,
        List.singleton_append,List.mem_cons] at seen
      change cut ∈ here :: (resume ()).reference
      rcases seen with (rfl | later) | stopped
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih () (.inl later))
      · exact List.mem_cons_of_mem _ (ih () (.inr stopped))

private theorem reserve_builder_space {t : Parsed} {cap n : Nat} (counted : Size.required t.expr cap = .ok n)
    (small : cap ≤ 2^20) : ArenaPlan.space (ArenaPlan.reserve t) t = true := by
  have space := Size.space (tree := t) counted small
  exact (ArenaPlan.space_iff ..).mpr ⟨rfl,⟨le_rfl,space.1.2.1,le_rfl⟩,space.2⟩

/-- Every paid or refused construction cut uses the actual G2 count in its
allocation envelope. Compiler refusal can stop at any of the five checks. -/
theorem builder_journal {cfg : NativeConfig} {s : String} {t : Parsed} {cap n : Nat}
    (parsed : Parse.run cfg s = .ok t) (counted : Size.required t.expr cap = .ok n) (small : cap ≤ 2^20)
    (p : CompilerRefusal.Policy) {cut : BuildCut (ArenaPlan.reserve t)}
    (seen : cut ∈ (LiveBuild.build p t).paid ∨ (LiveBuild.build p t).output = .error (.denied cut)) :
    builderCutBytes p cut ≤ p.held + moveBytes n := by
  obtain ⟨fragment, collected, _, _, bounded⟩ :=
    FrontendLifetime.Compiler.planned_cuts parsed (reserve_builder_space counted small)
  have reference := journal_visited_reference _ (LiveBuild.plan (CompilerPrefix.forTree t)) seen
  rw [LiveBuild.plan_reference,CompilerPrefix.for_tree_schedule t collected] at reference
  obtain ⟨a,inTrace,expanded⟩ := List.mem_flatMap.mp reference
  have same : a = cut.attempt := by
    obtain ⟨c,_,eq⟩ := List.mem_map.mp (show cut ∈ LiveBuild.checks.map (⟨a,·⟩) from expanded)
    exact congrArg LiveBuild.BuildCut.attempt eq
  have states : stateCost (ArenaPlan.reserve t).wordMax t.expr ≤ n := (Size.required_sound counted).1.ge
  exact (builder_cut_planned p (same ▸ inTrace) bounded).trans
    (Nat.add_le_add_left (peakBytes_le states) _)

private theorem sized_builder_visited {rows : List String} (size : SizeCheck.Program rows)
    {t : Parsed} {cap n : Nat} (counted : Size.required t.expr cap = .ok n)
    (p : CompilerRefusal.Policy) (parse : List ParserClassTimeline.Cut) {cut : BuildCut (ArenaPlan.reserve t)}
    (seen : .build t cut ∈ (LiveBuild.continueSized size cap p parse t).paid ∨
      (LiveBuild.continueSized size cap p parse t).output = .error (.denied (.build t cut))) :
    cut ∈ (LiveBuild.build p t).paid ∨ (LiveBuild.build p t).output = .error (.denied cut) := by
  rw [LiveBuild.size_admitted size cap p parse t counted] at seen
  rcases seen with paid | stopped
  · left
    rcases List.mem_append.mp paid with front | body
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at front
      rcases front with scanned | transferred | countedSite | ready
      · obtain ⟨_,_,bad⟩ := List.mem_map.mp scanned
        cases bad
      · cases transferred
      · cases countedSite
      · cases ready
    · obtain ⟨prior,inBuild,same⟩ := List.mem_map.mp body
      cases same
      exact inBuild
  · right
    cases result : (LiveBuild.build p t).output with
    | ok fragment => simp [Receipt.prepend,Receipt.map,Receipt.tag,result,Except.map,Except.mapError] at stopped
    | error f =>
      cases f with
      | invalidDomain =>
        simp [Receipt.prepend,Receipt.map,Receipt.tag,result,Except.map,Except.mapError,Fault.map] at stopped
      | denied refused =>
        simp only [Receipt.prepend,Receipt.map,Receipt.tag,result,Except.mapError,Except.map,Fault.map,
          Except.error.injEq,Fault.denied.injEq] at stopped
        cases stopped
        rfl

/-- The builder part of the M18 parser/size/build journal, including the
first refused cut, is bounded by the counted graph size. -/
theorem builder_sized_journal {rows : List String} (size : SizeCheck.Program rows)
    {cfg : NativeConfig} {s : String} {t : Parsed} {cap n : Nat}
    (parsed : Parse.run cfg s = .ok t) (counted : Size.required t.expr cap = .ok n)
    (small : cap ≤ 2^20) (p : CompilerRefusal.Policy) (parse : List ParserClassTimeline.Cut)
    {cut : BuildCut (ArenaPlan.reserve t)}
    (seen : .build t cut ∈ (LiveBuild.continueSized size cap p parse t).paid ∨
      (LiveBuild.continueSized size cap p parse t).output = .error (.denied (.build t cut))) :
    builderCutBytes p cut ≤ p.held + moveBytes n :=
  builder_journal parsed counted small p (sized_builder_visited size counted p parse seen)

end RegexRel.SourceRelation.Checked.Peak
