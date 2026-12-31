import RegexRel.OneReader.RelocateBorrow

/-! Carry the three composite parser bodies under the invariant that a
separate caller location holds the concrete configuration. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedStack
open ParserGroup (Owner)
set_option maxRecDepth 30000

def InstalledAt (cfg : Val) (W : World) (k : Nat) (g : List Code) (blocks : Nat)
    (input : String) (pos stop : Nat) (v : Val) : Prop :=
  ∀ more S c at_ d way, Borrow cfg S c d way →
    sub (S c) at_ = some (Owner input pos (.ref d way)) →
    ∃ Y, put (Owner input stop (.ref d way)) (S c) at_ = some Y ∧
      (run W g (blocks+more) 0 (enter k [.ref c at_] S)).bind (finish k) = some (v,S.set c Y)

variable {cfg : Val} {img : Array String} {invoke : Invoke} {W : World} {k : Nat}
  {input : String} {pos stop blocks : Nat} {v : Val}

theorem Copied.install {w : World} {g : List Code}
    (h : Copied w g blocks input pos stop v)
    (child : CarriesAt cfg invoke W.call) (nested : Nested w invoke)
    (library : LibraryAt cfg k w W) (room : 200 < k)
    (ops : ∀ c at_ d way, Ops (ownerMap k c at_ d way) w W)
    (checked : low g = true) (value : solid v = true) (flat : solid cfg = true) :
    InstalledAt cfg W k g blocks input pos stop v := by
  obtain ⟨t,ran,rfl,next⟩ := h
  exact fun more S c at_ d way borrow held =>
    child.step nested library room ops checked rfl (charList_solid input)
      value ran next more S c at_ d way flat borrow held

theorem alt_at (child : CarriesAt cfg invoke W.call) (room : 200 < k)
    (library : LibraryAt cfg k (ParserGroup.world ParserGroup.fixed {} invoke) W)
    (ops : ∀ c at_ d way, Ops (ownerMap k c at_ d way) (ParserGroup.world ParserGroup.fixed {} invoke) W)
    (flat : solid cfg = true) (value : solid v = true)
    (old : ParserGroup.checkedAltWithInvoke img invoke blocks (Owner input pos token) =
      some (v,Owner input stop token)) :
    InstalledAt cfg W k (ParserGroup.fixed.main .alt) blocks input pos stop v := by
  exact (alt_copied old).install child (group_nested invoke) library room ops alt_low value flat

theorem concat_at (child : CarriesAt cfg invoke W.call) (room : 200 < k)
    (library : LibraryAt cfg k (ParserGroup.world ParserGroup.fixed {} invoke) W)
    (ops : ∀ c at_ d way, Ops (ownerMap k c at_ d way) (ParserGroup.world ParserGroup.fixed {} invoke) W)
    (flat : solid cfg = true) (value : solid v = true)
    (old : ParserGroup.checkedConcatWithInvoke img invoke blocks (Owner input pos token) =
      some (v,Owner input stop token)) :
    InstalledAt cfg W k (ParserGroup.fixed.main .concat) blocks input pos stop v := by
  exact (concat_copied old).install child (group_nested invoke) library room ops concat_low value flat

theorem repeat_at {brace : ParserGroup.BraceCall} (child : CarriesAt cfg invoke W.call) (room : 200 < k)
    (library : LibraryAt cfg k (ParserGroup.repeatWorld img invoke brace) W)
    (ops : ∀ c at_ d way, Ops (ownerMap k c at_ d way) (ParserGroup.repeatWorld img invoke brace) W)
    (flat : solid cfg = true) (value : solid v = true)
    (old : ParserGroup.checkedRepeat img invoke brace blocks (Owner input pos token) =
      some (v,Owner input stop token)) :
    InstalledAt cfg W k (ParserGroup.fixed.main .repeat) blocks input pos stop v := by
  exact (repeat_copied old).install child (repeat_nested img invoke brace) library room ops repeat_low value flat

#print axioms repeat_at
end RegexRel.OneReader.Relocate
