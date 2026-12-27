module

public import RegexRel.SourceMatch.Trust.MirClassCursor14

/-! The two class endpoints and intermediate hyphen are now calls on
one mutable parser owner. The actual probe decides whether the hyphen
is consumed, not a separately supplied Boolean. Successful results
carry the syntax item and the final live parser. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirClassItem14

open MirBorrow14 (Cell Ref read active)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related updated advance)
open MirClassCursor14
open RegexSourceLanguage (ClassItem ClassToken)

structure ItemResult (cfg : Type) where
  cell : Cell (Cursor cfg)
  item : ClassItem
  next : Nat

def item {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (c : Cell (Cursor cfg)) (r : Ref)
    (seen : Bool) : Option (ItemResult cfg) := do
  guard (route.program.firstAtom = 28)
  let first ← token i route esc c r seen
  let checked ← look i route first.cell r
  if checked.chosen then
    guard (route.program.dashBump = 45 ∧ route.program.dashExpect = 46 ∧ route.program.secondAtom = 47)
    let dash ← take checked.cell r
    let last ← token i route esc dash.cell r true
    return ⟨last.cell,.range first.item last.item,last.next⟩
  else return ⟨checked.cell,.unit first.item,first.next⟩

def finalCell (c : Cell (Cursor cfg)) (s : Cursor cfg) (n pos : Nat) : Cell (Cursor cfg) :=
  {c with next := c.next+n,contents := some {s with pos := pos}}

theorem read_final (c : Cell (Cursor cfg)) (r : Ref) (s : Cursor cfg) (n pos : Nat)
    (live : read c r = some s) : read (finalCell c s n pos) r = some {s with pos := pos} := by
  have issued : active c r = true := by
    unfold MirBorrow14.read at live
    split at live <;> [assumption; contradiction]
  rw [MirBorrow14.read,show active (finalCell c s n pos) r = active c r from rfl,issued]
  rfl

def tokenCost : ClassToken → Nat
  | .raw _ => 1
  | .escaped _ => 2

theorem token_cell (c : Cell (Cursor cfg)) (s : Cursor cfg) (tok : ClassToken) (pos : Nat) :
    tokenCell c s tok pos = finalCell c s (tokenCost tok) pos := by cases tok <;> rfl

/-- The complete two-endpoint caller refines the admitted syntax item.
The existential is only the number of fresh child-loan slots consumed;
the new parser contents and item are uniquely specified. -/
theorem item_exact {mir : String} (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (esc : EscapeCursor13.Image (Artifact.rows mir)) (c : Cell (Cursor cfg)) (r : Ref)
    (s : Cursor cfg) (seen : Bool) (live : read c r = some s) (exclusive : r.loan.kind = .exclusive)
    (related : Related s) (width : s.input.utf8ByteSize < 2^64) :
    ∃ n, item i route esc c r seen =
      (ClassLoop.item ClassLoop.control s.input seen s.pos).map
        (fun (tok,j) => ⟨finalCell c s n j,tok,j⟩) := by
  unfold item ClassLoop.item
  simp only [show ClassLoop.control.atom = ClassLoop.atomControl from rfl,
    show ClassLoop.control.range = ClassLoop.rangeControl from rfl]
  rw [token_exact i route esc c r s seen live exclusive related width,route.expected]
  cases first : ClassLoop.token ClassLoop.atomControl s.input seen s.pos with
  | none => exact ⟨0,rfl⟩
  | some pair =>
    obtain ⟨tok,j⟩ := pair
    let one := tokenCell c s tok j
    let sj := {s with pos := j}
    have liveOne : read one r = some sj := read_tokenCell c r s tok j live
    obtain ⟨n,_,_,ran⟩ := look_exact i route one r sj liveOne exclusive related width
    simp only [Option.map_some,Bind.bind,Option.bind_some]
    change ∃ k, (do
      let checked ← look i route one r
      if checked.chosen then
        guard (ClassRoute.canonical.dashBump = 45 ∧ ClassRoute.canonical.dashExpect = 46 ∧ ClassRoute.canonical.secondAtom = 47)
        let dash ← take checked.cell r
        let last ← token i route esc dash.cell r true
        return (⟨last.cell,.range tok last.item,last.next⟩ : ItemResult cfg)
      else return ⟨checked.cell,.unit tok,j⟩) = _
    rw [ran]
    let looked := {one with next := one.next+n}
    have readLook : read looked r = some sj := liveOne
    change ∃ k, (if ClassLoop.look ClassLoop.rangeControl s.input j then
      (do
        guard (ClassRoute.canonical.dashBump = 45 ∧ ClassRoute.canonical.dashExpect = 46 ∧ ClassRoute.canonical.secondAtom = 47)
        let dash ← take looked r
        let last ← token i route esc dash.cell r true
        return (⟨last.cell,.range tok last.item,last.next⟩ : ItemResult cfg))
      else some ⟨looked,.unit tok,j⟩) = _
    by_cases chosen : ClassLoop.look ClassLoop.rangeControl s.input j = true
    · rw [if_pos chosen]
      obtain ⟨e,found,_⟩ := probe_has_dash s.input j chosen
      have got := take_exact looked r sj readLook exclusive related width
      change take looked r = (RustParserStream.peek s.input j).map _ at got
      rw [found] at got
      have next : advance sj = {s with pos := j+1} := by
        simp [advance,RustParserStream.bump,sj,found]
      have after := token_exact i route esc (updated looked sj) r (advance sj) true
        (MirCursorModel14.read_updated looked r sj readLook) exclusive related width
      rw [next] at after
      have transfer := after
      change token i route esc (updated looked sj) r true =
        (ClassLoop.token ClassLoop.atomControl s.input true (j+1)).map _ at transfer
      simp only [ClassRoute.canonical,decide_true,guard,Option.bind_some,Bind.bind]
      rw [got]
      simp only [Option.map_some,Option.bind_some]
      rw [transfer]
      cases last : ClassLoop.token ClassLoop.atomControl s.input true (j+1) with
      | none => exact ⟨0,by simp [chosen,last]⟩
      | some pair =>
        obtain ⟨tok2,k⟩ := pair
        refine ⟨tokenCost tok+n+1+tokenCost tok2,?_⟩
        simp [chosen,last,token_cell,finalCell,updated,one,looked,sj,Nat.add_assoc]
    · refine ⟨tokenCost tok+n,?_⟩
      simp [chosen,looked,one,token_cell,finalCell,Nat.add_assoc]

end RegexRel.SourceMatch.Trust.MirClassItem14
