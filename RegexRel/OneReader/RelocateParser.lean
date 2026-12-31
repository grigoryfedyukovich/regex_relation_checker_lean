import RegexRel.OneReader.RelocateFrame
import RegexRel.OneReader.GroupSccNextRankCompose

/-! The relocation theorem applied to three real parser bodies.

`parse_alt`, `parse_concat` and `parse_repeat` were proved on copied owners, for
every configuration value. Here each of them runs in the installed frame, on
the caller's own parser and with a borrowed configuration. Nothing about the
three bodies is proved again: `low` checks the numbers of their locals. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedStack
open ParserGroup (Owner)
set_option maxRecDepth 30000

def charList (input : String) : Val :=
  match (Cursor.parser input 0 token).encoded with
  | .node _ (_::cs::_) => cs
  | _ => .released

theorem owner_eq (input : String) (pos : Nat) (config : Val) :
    Owner input pos config = owner (.str input) (charList input) pos config := rfl

theorem charList_solid (input : String) : solid (charList input) = true := by
  have list : ∀ xs : List RustParserStream.Entry, solidList (xs.map Cursor.entry) = true := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [solidList,Cursor.entry,solid,ih]
  simpa [charList,Cursor.parser,LinkedBodies.ParserState.encoded,solid] using list _

theorem alt_low : low (ParserGroup.fixed.main .alt) = true := by decide
theorem concat_low : low (ParserGroup.fixed.main .concat) = true := by decide
theorem repeat_low : low (ParserGroup.fixed.main .repeat) = true := by decide

theorem group_nested (invoke : Invoke) : Nested (ParserGroup.world ParserGroup.fixed {} invoke) invoke := by
  intro name id named args s
  simp [ParserGroup.world,named]

theorem repeat_nested (img : Array String) (invoke : Invoke) (brace : ParserGroup.BraceCall) :
    Nested (ParserGroup.repeatWorld img invoke brace) invoke := by
  intro name id named args s
  unfold ParserGroup.repeatWorld
  dsimp only
  split <;> first
    | exact group_nested invoke _ id named _ _
    | (exact absurd named (by simp [ParserGroup.identify]))

/-- What the installed frame does with a body `g`, for a parser that the caller
keeps in the field `at_` of cell `c` and a configuration that it keeps at `way`
in cell `d`. -/
def Installed (W : World) (k : Nat) (g : List Code) (blocks : Nat) (input : String) (pos stop : Nat) (v : Val) : Prop :=
  ∀ more S c at_ d way, sub (S c) at_ = some (Owner input pos (.ref d way)) →
    ∃ Y, put (Owner input stop (.ref d way)) (S c) at_ = some Y ∧
      (run W g (blocks+more) 0 (enter k [.ref c at_] S)).bind (finish k) = some (v,S.set c Y)

/-- Keep exact fuel and the parser written back, so both interfaces can
use the same inversion of a copied-owner execution. -/
def Copied (w : World) (g : List Code) (blocks : Nat) (input : String) (pos stop : Nat) (v : Val) : Prop :=
  ∃ t, run w g blocks 0 (ParserGroup.frame (Owner input pos token)) = some t ∧
    t 0 = v ∧ t ParserGroup.parserOwner = Owner input stop token

section Bodies
variable {img : Array String} {invoke : Invoke} {W : World} {k : Nat} {input : String} {pos stop blocks : Nat} {v : Val}

theorem alt_copied
    (old : ParserGroup.checkedAltWithInvoke img invoke blocks (Owner input pos token) =
      some (v,Owner input stop token)) :
    Copied (ParserGroup.world ParserGroup.fixed {} invoke) (ParserGroup.fixed.main .alt) blocks input pos stop v := by
  simp only [ParserGroup.checkedAltWithInvoke,guard] at old
  split at old
  · rename_i gate
    have lower := (Bool.and_eq_true_iff.mp gate).2
    simp only [ParserGroup.exactLowering,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at lower
    simp only [lower.1,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at old
    obtain ⟨_,_,g,rfl,t,ran,rfl,next⟩ := old
    exact ⟨t,ran,rfl,next⟩
  · cases old

theorem alt_installed (child : Carries invoke W.call) (room : 200 < k)
    (library : Library k (ParserGroup.world ParserGroup.fixed {} invoke) W)
    (ops : ∀ c at_ d way, Ops (ownerMap k c at_ d way) (ParserGroup.world ParserGroup.fixed {} invoke) W)
    (value : solid v = true)
    (old : ParserGroup.checkedAltWithInvoke img invoke blocks (Owner input pos token) =
      some (v,Owner input stop token)) :
    Installed W k (ParserGroup.fixed.main .alt) blocks input pos stop v := by
  obtain ⟨t,ran,rfl,next⟩ := alt_copied old
  exact fun more S c at_ d way held => child.step (group_nested invoke) library room ops alt_low rfl
      (charList_solid input) value ran next more S c at_ d way held

theorem concat_copied
    (old : ParserGroup.checkedConcatWithInvoke img invoke blocks (Owner input pos token) =
      some (v,Owner input stop token)) :
    Copied (ParserGroup.world ParserGroup.fixed {} invoke) (ParserGroup.fixed.main .concat) blocks input pos stop v := by
  simp only [ParserGroup.checkedConcatWithInvoke,guard] at old
  split at old
  · rename_i gate
    have lower := (Bool.and_eq_true_iff.mp gate).2
    simp only [ParserGroup.exactLowering,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at lower
    simp only [lower.2.1,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at old
    obtain ⟨_,_,g,rfl,t,ran,rfl,next⟩ := old
    exact ⟨t,ran,rfl,next⟩
  · cases old

theorem concat_installed (child : Carries invoke W.call) (room : 200 < k)
    (library : Library k (ParserGroup.world ParserGroup.fixed {} invoke) W)
    (ops : ∀ c at_ d way, Ops (ownerMap k c at_ d way) (ParserGroup.world ParserGroup.fixed {} invoke) W)
    (value : solid v = true)
    (old : ParserGroup.checkedConcatWithInvoke img invoke blocks (Owner input pos token) =
      some (v,Owner input stop token)) :
    Installed W k (ParserGroup.fixed.main .concat) blocks input pos stop v := by
  obtain ⟨t,ran,rfl,next⟩ := concat_copied old
  exact fun more S c at_ d way held => child.step (group_nested invoke) library room ops concat_low rfl
      (charList_solid input) value ran next more S c at_ d way held

theorem repeat_copied {brace : ParserGroup.BraceCall}
    (old : ParserGroup.checkedRepeat img invoke brace blocks (Owner input pos token) =
      some (v,Owner input stop token)) :
    Copied (ParserGroup.repeatWorld img invoke brace) (ParserGroup.fixed.main .repeat) blocks input pos stop v := by
  simp only [ParserGroup.checkedRepeat,guard] at old
  split at old
  · rename_i gate
    have fixed_ : ParserGroup.checkFixed img = true := by
      simp only [ParserGroup.repeatGate,Bool.and_eq_true] at gate
      exact gate.1.1.1.1.1
    have lower := (Bool.and_eq_true_iff.mp fixed_).2
    simp only [ParserGroup.exactLowering,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at lower
    simp only [lower.2.2.1,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at old
    obtain ⟨_,_,g,rfl,t,ran,rfl,next⟩ := old
    exact ⟨t,ran,rfl,next⟩
  · cases old

theorem repeat_installed {brace : ParserGroup.BraceCall} (child : Carries invoke W.call) (room : 200 < k)
    (library : Library k (ParserGroup.repeatWorld img invoke brace) W)
    (ops : ∀ c at_ d way, Ops (ownerMap k c at_ d way) (ParserGroup.repeatWorld img invoke brace) W)
    (value : solid v = true)
    (old : ParserGroup.checkedRepeat img invoke brace blocks (Owner input pos token) =
      some (v,Owner input stop token)) :
    Installed W k (ParserGroup.fixed.main .repeat) blocks input pos stop v := by
  obtain ⟨t,ran,rfl,next⟩ := repeat_copied old
  exact fun more S c at_ d way held => child.step (repeat_nested img invoke brace) library room ops repeat_low rfl
      (charList_solid input) value ran next more S c at_ d way held
end Bodies

#print axioms alt_installed
#print axioms concat_installed
#print axioms repeat_installed
end RegexRel.OneReader.Relocate
