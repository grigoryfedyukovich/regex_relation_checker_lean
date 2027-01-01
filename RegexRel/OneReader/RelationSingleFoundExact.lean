import RegexRel.OneReader.RelationSingleFoundSteps
import RegexRel.OneReader.RelationSingleTerminalDrops
import RegexRel.OneReader.RelationProductFoundExact
import RegexRel.OneReader.RelationSingleAttemptPath

/-! Whole native Found suffix from bb21 to return. Reconstruction, both
clocked phase durations, the raw BackendResult structure, and all three
final owner drops are actual interpreter execution. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (singleCode)
open MatchReport (RawResult)
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

structure SingleFoundFrame (g : Nfa) (st : State (.single g))
    (parent : Nat) (old i : Nat) (log drops : List Val) (s : Store) : Prop where
  state : stateMatches g st s
  popped : s 23 = .nat parent
  started : s 3 = .nat old
  cursor : s cursorSlot = .nat i
  clockLog : s clockSlot = .node "Clock" log
  dropLog : s dropSlot = .node "Drops" drops

def singleFoundResult {g : Nfa} (svc : Services) (st : State (.single g))
    (word : List Scalar) (old i : Nat) : RawResult :=
  productFoundRaw (RustSearchWitness.encode word) "in_language" st.store.nodes.length st.generated
    ((svc.now i-old)/1000000) ((svc.now (i+2)-svc.now (i+1))/1000000)

theorem singleFound_exact {img g svc st parent old i log drops s word}
    (frame : SingleFoundFrame g st parent old i log drops s)
    (gate : RelationReconstruct.body.check img = true) (source : RustSearchWitness.reconstruct st.store parent = some word)
    (enough : 4*st.store.nodes.length+4 ≤ svc.reconstructFuel)
    (mono : old ≤ svc.now i) (monoExtract : svc.now (i+1) ≤ svc.now (i+2)) :
    Returns (proofWorld img (.single g) svc) singleCode 21 s
      (TerminalReturn (singleFoundResult svc st word old i) (i+3) (foundClockLog svc old i log)
        (drops++[directDrop s 17,directDrop s 14,directDrop s 8]) [17,14,8]) := by
  obtain ⟨state,head,started,cursor,journal,drop⟩ := frame
  obtain ⟨nodes,keys,fifo,generated⟩ := state
  change s 502 = .node "Drops" drops at drop
  let elapsed := svc.now i-old
  let xStart := svc.now (i+1)
  let xElapsed := svc.now (i+2)-xStart
  let log1 := log++[elapsedEvent old (svc.now i)]
  let log2 := log1++[nowEvent xStart]
  let log3 := log2++[elapsedEvent xStart (svc.now (i+2))]
  let s22 := singleFoundStore22 s old (svc.now i) i log
  let s23 := singleFoundStore23 s22 elapsed
  let s24 := singleFoundStore24 s23 (i+1) xStart log1
  let s25 := singleFoundStore25 s24
  let s26 := s25.set 43 (.str (RustSearchWitness.encode word))
  let s27 := singleFoundStore27 s26 xStart (svc.now (i+2)) (i+2) log2
  let s28 := singleFoundStore28 s27 xElapsed
  let s29 := singleFoundStore29 s28 (RustSearchWitness.encode word)
  let s30 := singleFoundStore30 s29 "in_language" st.store.nodes.length
  let s72 := singleFoundStore72 s30 (RustSearchWitness.encode word) "in_language" st.store.nodes.length st.generated
    (elapsed/1000000) (xElapsed/1000000)
  have el27 : s22 40 = .nat elapsed := by simp [s22,singleFoundStore22,Store.set,elapsed]
  have cur28 : s23 cursorSlot = .nat (i+1) := by
    simp [s23,s22,singleFoundStore23,singleFoundStore22,terminalClock,Store.set,cursorSlot,clockSlot]
  have log28 : s23 clockSlot = .node "Clock" log1 := by
    simp [s23,s22,singleFoundStore23,singleFoundStore22,terminalClock,Store.set,clockSlot,cursorSlot,log1]
  have read30 : s25 8 = actualNodes (.single g) st.store := by
    simp [s25,s24,s23,s22,singleFoundStore25,singleFoundStore24,singleFoundStore23,singleFoundStore22,terminalClock,Store.set,cursorSlot,clockSlot,nodes]
  have parent30 : s25 23 = .nat parent := by
    simp [s25,s24,s23,s22,singleFoundStore25,singleFoundStore24,singleFoundStore23,singleFoundStore22,terminalClock,Store.set,cursorSlot,clockSlot,head]
  have ref30 : s25 44 = .ref 8 [] := by simp [s25,singleFoundStore25,Store.set]
  have started31 : s26 42 = .nat xStart := by simp [s26,s25,s24,singleFoundStore25,singleFoundStore24,Store.set]
  have cur31 : s26 cursorSlot = .nat (i+2) := by
    simp [s26,s25,s24,singleFoundStore25,singleFoundStore24,terminalClock,Store.set,cursorSlot,clockSlot]
  have log31 : s26 clockSlot = .node "Clock" log2 := by
    simp [s26,s25,s24,singleFoundStore25,singleFoundStore24,terminalClock,Store.set,cursorSlot,clockSlot,log2]
  have elapsed32 : s27 48 = .nat xElapsed := by simp [s27,singleFoundStore27,Store.set,xElapsed]
  have word33 : s28 43 = .str (RustSearchWitness.encode word) := by
    simp [s28,s27,s26,singleFoundStore28,singleFoundStore27,terminalClock,Store.set,cursorSlot,clockSlot]
  have label34 : s29 53 = .str "in_language" := by simp [s29,singleFoundStore29,Store.set]
  have nodes34 : s29 8 = actualNodes (.single g) st.store := by
    simp [s29,s28,s27,s26,s25,singleFoundStore29,singleFoundStore28,singleFoundStore27,terminalClock,Store.set,cursorSlot,clockSlot,read30]
  have status35 : s30 50 = .node "Found" [] := by simp [s30,s29,singleFoundStore30,singleFoundStore29,Store.set]
  have word35 : s30 51 = .node "Some" [.str (RustSearchWitness.encode word)] := by simp [s30,s29,singleFoundStore30,singleFoundStore29,Store.set]
  have label35 : s30 52 = .node "Some" [.str "in_language"] := by simp [s30,singleFoundStore30,Store.set]
  have count35 : s30 55 = .nat st.store.nodes.length := by simp [s30,singleFoundStore30,Store.set]
  have gen35 : s30 19 = .nat st.generated := by
    simp [s30,s29,s28,s27,s26,s25,s24,s23,s22,singleFoundStore30,singleFoundStore29,singleFoundStore28,singleFoundStore27,singleFoundStore25,singleFoundStore24,singleFoundStore23,singleFoundStore22,
      terminalClock,Store.set,cursorSlot,clockSlot,generated]
  have analysis35 : s30 38 = .nat (elapsed/1000000) := by
    simp [s30,s29,s28,s27,s26,s25,s24,s23,singleFoundStore30,singleFoundStore29,singleFoundStore28,singleFoundStore27,singleFoundStore25,singleFoundStore24,singleFoundStore23,terminalClock,Store.set,cursorSlot,clockSlot]
  have extraction35 : s30 46 = .nat (xElapsed/1000000) := by simp [s30,s29,s28,singleFoundStore30,singleFoundStore29,singleFoundStore28,Store.set]
  have pack84 : s72 0 = BaseReport.outcomeValue (singleFoundResult svc st word old i) := by
    simp [s72,singleFoundStore72,singleFoundResult,Store.set,elapsed,xElapsed,xStart]
  have cur84 : s72 cursorSlot = .nat (i+3) := by
    simp [s72,s30,s29,s28,s27,singleFoundStore72,singleFoundStore30,singleFoundStore29,singleFoundStore28,singleFoundStore27,terminalClock,Store.set,cursorSlot,clockSlot]
  have log84 : s72 clockSlot = .node "Clock" (foundClockLog svc old i log) := by
    simp [s72,s30,s29,s28,s27,singleFoundStore72,singleFoundStore30,singleFoundStore29,singleFoundStore28,singleFoundStore27,terminalClock,Store.set,cursorSlot,clockSlot,log2,log1,xStart,foundClockLog,List.append_assoc]
  have drop84 : s72 dropSlot = .node "Drops" drops := by
    simp [s72,s30,s29,s28,s27,s26,s25,s24,s23,s22,singleFoundStore72,singleFoundStore30,singleFoundStore29,singleFoundStore28,singleFoundStore27,singleFoundStore25,singleFoundStore24,singleFoundStore23,singleFoundStore22,
      terminalClock,Store.set,cursorSlot,clockSlot,dropSlot,drop]
  have vals : ([17,14,8] : List Nat).map (directDrop s72) = [directDrop s 17,directDrop s 14,directDrop s 8] := by
    simp [directDrop,s72,s30,s29,s28,s27,s26,s25,s24,s23,s22,singleFoundStore72,singleFoundStore30,singleFoundStore29,singleFoundStore28,singleFoundStore27,singleFoundStore25,singleFoundStore24,singleFoundStore23,singleFoundStore22,
      terminalClock,Store.set,cursorSlot,clockSlot]
  have tail := terminalReturn_exact (img:=img) (q:=.single g) (svc:=svc) singleDrop72 (by decide) (by decide) (by decide) (by decide) (by decide)
    pack84 cur84 log84 drop84
  rw [vals] at tail
  apply Returns.back (by rfl) (by decide) (singleFound21 started cursor journal mono)
  apply Returns.back (by rfl) (by decide) (singleFound22 el27)
  apply Returns.back (by rfl) (by decide) (singleFound23 cur28 log28)
  apply Returns.back (by rfl) (by decide) (singleFound24 img g svc s24)
  apply Returns.back (by rfl) (by decide) (singleFound25 st.store parent word gate source read30 parent30 ref30 enough)
  apply Returns.back (by rfl) (by decide) (singleFound26 started31 cur31 log31 monoExtract)
  apply Returns.back (by rfl) (by decide) (singleFound27 elapsed32)
  apply Returns.back (by rfl) (by decide) (singleFound28 word33)
  apply Returns.back (by rfl) (by decide) (singleFound29 st.store label34 nodes34)
  apply Returns.back (by rfl) (by decide) (singleFound30 status35 word35 label35 count35 gen35 analysis35 extraction35)
  exact tail

/-- ParentWF and the actual head bound derive reconstruction success, rather
than assume a word supplied by the caller. -/
theorem singleFound_total {img g svc st parent old i log drops s}
    (frame : SingleFoundFrame g st parent old i log drops s)
    (gate : RelationReconstruct.body.check img = true) (parents : RustSearchWitness.ParentWF st.store)
    (inside : parent < st.store.nodes.length) (enough : 4*st.store.nodes.length+4 ≤ svc.reconstructFuel)
    (mono : old ≤ svc.now i) (monoExtract : svc.now (i+1) ≤ svc.now (i+2)) :
    ∃ word, RustSearchWitness.reconstruct st.store parent = some word ∧ RustSearchWitness.Chain st.store parent word ∧
      Returns (proofWorld img (.single g) svc) singleCode 21 s
        (TerminalReturn (singleFoundResult svc st word old i) (i+3) (foundClockLog svc old i log)
          (drops++[directDrop s 17,directDrop s 14,directDrop s 8]) [17,14,8]) := by
  obtain ⟨word,source,chain,_⟩ := RustSearchWitness.reconstruct_admitted st.store parents parent inside
  exact ⟨word,source,chain,singleFound_exact frame gate source enough mono monoExtract⟩

end RegexRel.OneReader.RelationSearch
