import RegexRel.OneReader.RelocateLibrary
import RegexRel.OneReader.RelocateSolidValue
import RegexRel.OneReader.RelocateCursorTrace

/-! Relocate the cursor operations from the copied-owner interpreter to the
installed borrowed frame, retaining the old execution's result and budget. -/
namespace RegexRel.OneReader.Relocate
open ClosedStack ValueMemory RustParserStream
open ParserGroup (Owner execute identify fixed service world)
set_option maxRecDepth 30000

structure CursorServices (W : World) : Prop where
  tags : W.tagNumber = ParserGroup.tags
  constants : ∀ name v, ParserGroup.constants {} name = some v → W.const name = some v
  table : ∀ name args s v t, identify name = none →
    service fixed {} name args s = some (v,t) → W.call name args s = some (v,t)

/-- Old library failures impose no restriction on the installed world. -/
theorem group_library_of_success {W : World} {k : Nat} {invoke : Invoke}
    (room : 200 < k) (table : ∀ name args s v t, identify name = none →
      service fixed {} name args s = some (v,t) → W.call name args s = some (v,t)) :
    Library k (world fixed {} invoke) W := by
  intro c at_ d way r named old VS S args rel
  have published : service fixed {} r.name r.args r.caller = some (r.result,r.returned) := by
    simpa [CallRecord.Exact, world, named] using old
  obtain ⟨V,T,actual,same,holds,kept⟩ := service_moves (ownerMap_fit room) rel
    (Or.inl ⟨Or.inr rfl,rfl,rfl⟩) args published
  exact ⟨V,T,table _ _ _ _ _ named actual,same,holds,kept⟩

theorem group_ops_of_constants {W : World} {k : Nat} {invoke : Invoke}
    (tags : W.tagNumber = ParserGroup.tags)
    (const : ∀ name v, ParserGroup.constants {} name = some v → W.const name = some v) :
    ∀ c at_ d way, Ops (ownerMap k c at_ d way) (world fixed {} invoke) W := by
  intro c at_ d way
  have base := group_ops (invoke := invoke) (W := { W with const := ParserGroup.constants {} })
    (k := k) tags rfl c at_ d way
  refine ⟨base.tag, fun name v old => ?_⟩
  obtain ⟨V, seen, same⟩ := base.const name v old
  exact ⟨V, const name V seen, same⟩

/-- The reached peek call borrows the owner and preserves the caller store. -/
def PeekOn (call : Call) (input : String) (pos : Nat) : Prop :=
  ∀ S c at_ d way, sub (S c) at_ = some (Owner input pos (.ref d way)) →
    call "Parser::<'_>::peek" [.ref c at_] S = some (Cursor.result (peek input pos),S)

private theorem peek_exact {input : String} {pos blocks depth : Nat} {config v next : Val}
    (old : execute fixed {} blocks depth .peek (Owner input pos config) = some (v,next)) :
    v = Cursor.result (peek input pos) ∧ next = Owner input pos config := by
  obtain ⟨d,b,ran⟩ := (ParserGroup.peekRun input pos config).at_least
  have known := ran (max depth d) (max blocks b) (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have actual := ParserGroup.execute_ext fixed {} (Nat.le_max_left blocks b) (Nat.le_max_left depth d)
    _ _ _ _ old
  exact Prod.mk.inj (Option.some.inj (actual.symm.trans known))

private theorem cursor_child_carries {W : World} {id : ParserGroup.Id} {input : String}
    {pos blocks depth : Nat} (peekOn : id ≠ .peek → PeekOn W.call input pos) :
    Carries (cursorChild id (Owner input pos token) (execute fixed {} blocks depth)) W.call := by
  intro name calledId named o v next called
  simp only [cursorChild] at called
  split at called
  · rename_i enabled
    simp only [Bool.and_eq_true, decide_eq_true_eq, ValueEquality.same_iff] at enabled
    obtain ⟨⟨needs,rfl⟩,rfl⟩ := enabled
    obtain ⟨rfl,rfl⟩ := peek_exact called
    refine ⟨.str input,charList input,pos,pos,rfl,rfl,rfl,charList_solid input,cursorResult_solid _,?_⟩
    intro S c at_ d way held
    have nameEq : name = "Parser::<'_>::peek" := by
      unfold ParserGroup.identify at named
      split at named <;> simp_all
    have same : S.set c (S c) = S := by
      funext n
      by_cases h : n = c <;> simp [Store.set, h]
    refine ⟨S c,put_same held,?_⟩
    rw [nameEq, peekOn needs S c at_ d way held, same]
  · contradiction

private theorem cursor_installed {W : World} {k blocks depth : Nat} {id : ParserGroup.Id}
    {input : String} {pos stop : Nat} {v : Val} (cursor : CursorBody id) (room : 200 < k)
    (services : CursorServices W) (peekOn : id ≠ .peek → PeekOn W.call input pos)
    (value : solid v = true)
    (old : execute fixed {} blocks depth id (Owner input pos token) = some (v,Owner input stop token)) :
    Installed W k (fixed.main id) blocks input pos stop v := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    let f := execute fixed {} blocks depth
    change (run (world fixed {} f) (fixed.main id) blocks 0
      (ParserGroup.frame (Owner input pos token))).bind (fun t => some (t 0,t ParserGroup.parserOwner)) = _ at old
    obtain ⟨t,ran,ret⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨result,next⟩ := Prod.mk.inj (Option.some.inj ret)
    have restricted := cursor_run_restrict cursor f (Owner input pos token) ran
    have checked : low (fixed.main id) = true := by
      rcases cursor with rfl | rfl | rfl <;> decide
    intro more S c at_ d way held
    simpa only [result, owner_eq] using (cursor_child_carries (depth := depth) (blocks := blocks) peekOn).step
      (i := .str input) (cs := charList input) (pos := pos) (stop := stop) (group_nested _) (group_library_of_success room services.table) room
      (group_ops_of_constants services.tags services.constants) checked rfl (charList_solid input)
      (show solid (t 0) = true by rwa [result]) restricted next more S c at_ d way held

theorem peek_installed {W : World} {k blocks depth : Nat} {input : String} {pos : Nat}
    (room : 200 < k) (services : CursorServices W)
    (old : execute fixed {} blocks depth .peek (Owner input pos token) =
      some (Cursor.result (peek input pos),Owner input pos token)) :
    Installed W k (fixed.main .peek) blocks input pos pos (Cursor.result (peek input pos)) :=
  cursor_installed (Or.inl rfl) room services (fun h => (h rfl).elim) (cursorResult_solid _) old

theorem offset_installed {W : World} {k blocks depth : Nat} {input : String} {pos : Nat}
    (room : 200 < k) (services : CursorServices W) (peekOn : PeekOn W.call input pos)
    (old : execute fixed {} blocks depth .offset (Owner input pos token) =
      some (.nat (currentOffset input pos),Owner input pos token)) :
    Installed W k (fixed.main .offset) blocks input pos pos (.nat (currentOffset input pos)) :=
  cursor_installed (Or.inr (Or.inl rfl)) room services (fun _ => peekOn) rfl old

theorem bump_installed {W : World} {k blocks depth : Nat} {input : String} {pos : Nat}
    (room : 200 < k) (services : CursorServices W) (peekOn : PeekOn W.call input pos)
    (old : execute fixed {} blocks depth .bump (Owner input pos token) =
      some (Cursor.result (bump input pos).1,Owner input (bump input pos).2 token)) :
    Installed W k (fixed.main .bump) blocks input pos (bump input pos).2 (Cursor.result (bump input pos).1) :=
  cursor_installed (Or.inr (Or.inr rfl)) room services (fun _ => peekOn) (cursorResult_solid _) old

end RegexRel.OneReader.Relocate
