module

public import RegexRel.SourceMatch.GraphStorage

@[expose] public section
namespace RegexRel.SourceMatch.Graph

open RustNfaArena (Nfa)
open RustNfaSubset (Canonical)
open MatchRelC1NfaResource
open MatchRelA4Matches (Methods Frame evalAt pinnedMatches run loopFuel)

/-- The backing array, scalar-word clone and the dereferenced slice have
the same indexing. A consumer of a clone needs only the new allocation. -/
structure KeySafe (g : Nfa) (ids : List Nat) : Prop where
  canonical : Canonical g.states.length ids
  size : ids.length ≤ g.states.length
  fit : FitsLayout 8 (requestCeiling 4 ids.length)
  clone : (Seen.copyWords ids).toList.map UInt64.toNat = ids
  cloneSize : (Seen.copyWords ids).size = ids.length
  cloneFit : FitsLayout 8 (Seen.copyWords ids).size
  slot : ∀ i id, ids[i]? = some id → Cell 8 ids.length i ∧
    ids.toArray[i]? = some id ∧ ((Seen.copyWords ids)[i]?).map UInt64.toNat = some id ∧
    Cell 48 g.states.length id

theorem key_safe {g : Nfa} (layouts : ArenaLayouts g.states) {ids : List Nat}
    (canonical : Canonical g.states.length ids) : KeySafe g ids := by
  have width := MatchRelA4ArrayReach.vector_fits (canonical.1.imp Nat.ne_of_lt) canonical.2
  have fit := layout_mono (request_ceiling_mono width) layouts.subsets
  have room : FitsLayout 8 g.states.length :=
    layout_mono (exact_request_le_ceiling 4 _) layouts.subsets
  obtain ⟨words, count, bytes⟩ := Seen.copyWords_exact canonical
    (layout_capacity_word (by decide) room) room
  rw [Seen.copyVec_eq] at words
  refine ⟨canonical, width, fit, words, count, bytes, ?_⟩
  intro i id read
  obtain ⟨index, array⟩ := vector_cell (stride := 8) (by decide) fit read
  refine ⟨index, array, ?_, cell (by decide) layouts.states
    (canonical.2 _ (List.mem_of_getElem? read))⟩
  rw [← Array.getElem?_toList, ← List.getElem?_map, words, read]

/-- Blocks 7, 9, 10 and 11 in the validator. The dereference borrows the
live old vector. The old owner remains live across the step. The new
owner moves into its place only after the drop, clearing the temporary. -/
theorem step_borrow (m : Methods) (g : Nfa) (slots : Nat) (s : Frame)
    (ids next : List Nat) (ch : Scalar) (graph : s.regs 1 = some .receiver)
    (current : s.regs 3 = some (.vector ids))
    (scalar : s.regs 7 = some (.charOption (some ch)))
    (advance : m.advance g slots ids ch = some next) :
    ∃ a b c d,
      evalAt pinnedMatches m g slots 7 s = some (.go 9 a) ∧
      a.regs 12 = some (.slice ids) ∧ a.regs 3 = some (.vector ids) ∧
      evalAt pinnedMatches m g slots 9 a = some (.go 10 b) ∧
      b.regs 3 = some (.vector ids) ∧ b.regs 11 = some (.vector next) ∧
      evalAt pinnedMatches m g slots 10 b = some (.go 11 c) ∧
      c.regs 3 = none ∧ c.regs 11 = some (.vector next) ∧
      evalAt pinnedMatches m g slots 11 c = some (.go 12 d) ∧
      d.regs 3 = some (.vector next) ∧ d.regs 11 = none ∧
      d.regs 14 = some (.bool next.isEmpty) := by
  let a := ((s.write 10 (.scalar ch)).write 13 (.reference 3 false)).write 12 (.slice ids)
  let b := a.write 11 (.vector next)
  let c := b.clear 3
  let d := ((((c.clear 11).write 3 (.vector next)).write 15 (.reference 3 false)).clear
    15).write 14 (.bool next.isEmpty)
  refine ⟨a,b,c,d,?_⟩
  open MatchRelA4Matches in
    simp [evalAt, evalBlock, evalAssignments, evalAssignment, evalTerminator, evalOperands,
      evalOperand, evalCall, a, b, c, d, graph, current, scalar, advance]

/-- At a loop back edge, no reference or slice from a previous owner can
affect execution. All old temporaries may be arbitrary. -/
theorem no_stale_slice (m : Methods) (g : Nfa) (slots : Nat) (s t : Frame)
    (ids : List Nat) (word : List Scalar)
    (sg : s.regs 1 = some .receiver) (tg : t.regs 1 = some .receiver)
    (si : s.regs 3 = some (.vector ids)) (ti : t.regs 3 = some (.vector ids))
    (sw : s.regs 6 = some (.chars word)) (tw : t.regs 6 = some (.chars word))
    (v : s.visits = t.visits) :
    run pinnedMatches m g slots (loopFuel word) 4 s =
      run pinnedMatches m g slots (loopFuel word) 4 t := by
  rw [MatchRelA4Matches.run_matches_loop m g slots word s ids sg si sw,
    MatchRelA4Matches.run_matches_loop m g slots word t ids tg ti tw, v]

/-- Blocks 8, 14, 15 and 16. The acceptance call consumes its slice
before the vector drops. The return uses the scalar result alone. -/
theorem final_borrow (m : Methods) (g : Nfa) (slots : Nat) (s : Frame)
    (ids : List Nat) (answer : Bool) (graph : s.regs 1 = some .receiver)
    (current : s.regs 3 = some (.vector ids))
    (accept : m.accept g ids = some answer) :
    ∃ a b c,
      evalAt pinnedMatches m g slots 8 s = some (.go 14 a) ∧
      a.regs 16 = some (.slice ids) ∧ a.regs 3 = some (.vector ids) ∧
      evalAt pinnedMatches m g slots 14 a = some (.go 15 b) ∧
      b.regs 3 = some (.vector ids) ∧ b.regs 0 = some (.bool answer) ∧
      evalAt pinnedMatches m g slots 15 b = some (.go 16 c) ∧
      c.regs 3 = none ∧ evalAt pinnedMatches m g slots 16 c =
        some (.done ⟨answer, .acceptance, s.visits⟩) := by
  let a := (s.write 17 (.reference 3 false)).write 16 (.slice ids)
  let b := (a.write 0 (.bool answer)).setOrigin .acceptance
  let c := b.clear 3
  refine ⟨a,b,c,?_⟩
  open MatchRelA4Matches in
    simp [evalAt, evalBlock, evalAssignments, evalAssignment, evalTerminator, evalOperands,
      evalOperand, evalCall, Frame.writeResult, a, b, c, graph, current, accept]

end RegexRel.SourceMatch.Graph
