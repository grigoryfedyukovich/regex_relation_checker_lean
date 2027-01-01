import RegexRel.OneReader.RelationProductFoundSteps
import RegexRel.OneReader.RelationProductTerminalDrops

/-! Whole native Found suffix from bb26 to return. Reconstruction, both
clocked phase durations, the raw BackendResult structure, and all three
final owner drops are actual interpreter execution. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (productCode)
open MatchReport (RawResult)
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

structure ProductFoundFrame (k : ProductQuery) (l r : Nfa) (st : State (.product k l r))
    (parent : Nat) (label : String) (old i : Nat) (log drops : List Val) (s : Store) : Prop where
  state : pStateMatches k l r st s
  popped : s 26 = .nat parent
  classified : s 46 = .node "Some" [.str label]
  started : s 5 = .nat old
  cursor : s cursorSlot = .nat i
  clockLog : s clockSlot = .node "Clock" log
  dropLog : s dropSlot = .node "Drops" drops

def foundClockLog (svc : Services) (old i : Nat) (log : List Val) : List Val :=
  log++[elapsedEvent old (svc.now i),nowEvent (svc.now (i+1)),elapsedEvent (svc.now (i+1)) (svc.now (i+2))]

def productFoundResult {k : ProductQuery} {l r : Nfa} (svc : Services) (st : State (.product k l r))
    (word : List Scalar) (label : String) (old i : Nat) : RawResult :=
  productFoundRaw (RustSearchWitness.encode word) label st.store.nodes.length st.generated
    ((svc.now i-old)/1000000) ((svc.now (i+2)-svc.now (i+1))/1000000)

theorem productFound_exact {img k l r svc st parent label old i log drops s word}
    (frame : ProductFoundFrame k l r st parent label old i log drops s)
    (gate : RelationReconstruct.body.check img = true) (source : RustSearchWitness.reconstruct st.store parent = some word)
    (enough : 4*st.store.nodes.length+4 ≤ svc.reconstructFuel)
    (mono : old ≤ svc.now i) (monoExtract : svc.now (i+1) ≤ svc.now (i+2)) :
    Returns (proofWorld img (.product k l r) svc) productCode 26 s
      (TerminalReturn (productFoundResult svc st word label old i) (i+3) (foundClockLog svc old i log)
        (drops++[directDrop s 20,directDrop s 17,directDrop s 11]) [20,17,11]) := by
  obtain ⟨state,head,classified,started,cursor,journal,drop⟩ := frame
  obtain ⟨nodes,keys,fifo,generated⟩ := state
  change s 502 = .node "Drops" drops at drop
  let elapsed := svc.now i-old
  let xStart := svc.now (i+1)
  let xElapsed := svc.now (i+2)-xStart
  let log1 := log++[elapsedEvent old (svc.now i)]
  let log2 := log1++[nowEvent xStart]
  let log3 := log2++[elapsedEvent xStart (svc.now (i+2))]
  let s27 := found27 s label old (svc.now i) i log
  let s28 := found28 s27 elapsed
  let s29 := found29 s28 (i+1) xStart log1
  let s30 := found30 s29
  let s31 := s30.set 54 (.str (RustSearchWitness.encode word))
  let s32 := found32 s31 xStart (svc.now (i+2)) (i+2) log2
  let s33 := found33 s32 xElapsed
  let s34 := found34 s33 (RustSearchWitness.encode word) label
  let s35 := found35 s34 label st.store.nodes.length
  let s84 := found84 s35 (RustSearchWitness.encode word) label st.store.nodes.length st.generated
    (elapsed/1000000) (xElapsed/1000000)
  have el27 : s27 51 = .nat elapsed := by simp [s27,found27,Store.set,elapsed]
  have cur28 : s28 cursorSlot = .nat (i+1) := by
    simp [s28,s27,found28,found27,terminalClock,Store.set,cursorSlot,clockSlot]
  have log28 : s28 clockSlot = .node "Clock" log1 := by
    simp [s28,s27,found28,found27,terminalClock,Store.set,clockSlot,cursorSlot,log1]
  have read30 : s30 11 = productNodes (.product k l r) st.store := by
    simp [s30,s29,s28,s27,found30,found29,found28,found27,found26Prep,terminalClock,Store.set,cursorSlot,clockSlot,nodes]
  have parent30 : s30 26 = .nat parent := by
    simp [s30,s29,s28,s27,found30,found29,found28,found27,found26Prep,terminalClock,Store.set,cursorSlot,clockSlot,head]
  have ref30 : s30 55 = .ref 11 [] := by simp [s30,found30,Store.set]
  have started31 : s31 53 = .nat xStart := by simp [s31,s30,s29,found30,found29,Store.set]
  have cur31 : s31 cursorSlot = .nat (i+2) := by
    simp [s31,s30,s29,found30,found29,terminalClock,Store.set,cursorSlot,clockSlot]
  have log31 : s31 clockSlot = .node "Clock" log2 := by
    simp [s31,s30,s29,found30,found29,terminalClock,Store.set,cursorSlot,clockSlot,log2]
  have elapsed32 : s32 59 = .nat xElapsed := by simp [s32,found32,Store.set,xElapsed]
  have word33 : s33 54 = .str (RustSearchWitness.encode word) := by
    simp [s33,s32,s31,found33,found32,terminalClock,Store.set,cursorSlot,clockSlot]
  have label33 : s33 48 = .str label := by
    simp [s33,s32,s31,s30,s29,s28,s27,found33,found32,found30,found29,found28,found27,found26Prep,terminalClock,Store.set,cursorSlot,clockSlot]
  have label34 : s34 64 = .str label := by simp [s34,found34,Store.set]
  have nodes34 : s34 11 = productNodes (.product k l r) st.store := by
    simp [s34,s33,s32,s31,s30,found34,found33,found32,terminalClock,Store.set,cursorSlot,clockSlot,read30]
  have status35 : s35 61 = .node "Found" [] := by simp [s35,s34,found35,found34,Store.set]
  have word35 : s35 62 = .node "Some" [.str (RustSearchWitness.encode word)] := by simp [s35,s34,found35,found34,Store.set]
  have label35 : s35 63 = .node "Some" [.str label] := by simp [s35,found35,Store.set]
  have count35 : s35 65 = .nat st.store.nodes.length := by simp [s35,found35,Store.set]
  have gen35 : s35 22 = .nat st.generated := by
    simp [s35,s34,s33,s32,s31,s30,s29,s28,s27,found35,found34,found33,found32,found30,found29,found28,found27,found26Prep,
      terminalClock,Store.set,cursorSlot,clockSlot,generated]
  have analysis35 : s35 49 = .nat (elapsed/1000000) := by
    simp [s35,s34,s33,s32,s31,s30,s29,s28,found35,found34,found33,found32,found30,found29,found28,terminalClock,Store.set,cursorSlot,clockSlot]
  have extraction35 : s35 57 = .nat (xElapsed/1000000) := by simp [s35,s34,s33,found35,found34,found33,Store.set]
  have pack84 : s84 0 = BaseReport.outcomeValue (productFoundResult svc st word label old i) := by
    simp [s84,found84,productFoundResult,Store.set,elapsed,xElapsed,xStart]
  have cur84 : s84 cursorSlot = .nat (i+3) := by
    simp [s84,s35,s34,s33,s32,found84,found35,found34,found33,found32,terminalClock,Store.set,cursorSlot,clockSlot]
  have log84 : s84 clockSlot = .node "Clock" (foundClockLog svc old i log) := by
    simp [s84,s35,s34,s33,s32,found84,found35,found34,found33,found32,terminalClock,Store.set,cursorSlot,clockSlot,log2,log1,xStart,foundClockLog,List.append_assoc]
  have drop84 : s84 dropSlot = .node "Drops" drops := by
    simp [s84,s35,s34,s33,s32,s31,s30,s29,s28,s27,found84,found35,found34,found33,found32,found30,found29,found28,found27,found26Prep,
      terminalClock,Store.set,cursorSlot,clockSlot,dropSlot,drop]
  have vals : ([20,17,11] : List Nat).map (directDrop s84) = [directDrop s 20,directDrop s 17,directDrop s 11] := by
    simp [directDrop,s84,s35,s34,s33,s32,s31,s30,s29,s28,s27,found84,found35,found34,found33,found32,found30,found29,found28,found27,found26Prep,
      terminalClock,Store.set,cursorSlot,clockSlot]
  have tail := terminalReturn_exact (img:=img) (q:=.product k l r) (svc:=svc) productDrop84 (by decide) (by decide) (by decide) (by decide) (by decide)
    pack84 cur84 log84 drop84
  rw [vals] at tail
  apply Returns.back (by rfl) (by decide) (productFound26 classified started cursor journal mono)
  apply Returns.back (by rfl) (by decide) (productFound27 el27)
  apply Returns.back (by rfl) (by decide) (productFound28 cur28 log28)
  apply Returns.back (by rfl) (by decide) (productFound29 img k l r svc s29)
  apply Returns.back (by rfl) (by decide) (productFound30 st.store parent word gate source read30 parent30 ref30 enough)
  apply Returns.back (by rfl) (by decide) (productFound31 started31 cur31 log31 monoExtract)
  apply Returns.back (by rfl) (by decide) (productFound32 elapsed32)
  apply Returns.back (by rfl) (by decide) (productFound33 word33 label33)
  apply Returns.back (by rfl) (by decide) (productFound34 st.store label34 nodes34)
  apply Returns.back (by rfl) (by decide) (productFound35 status35 word35 label35 count35 gen35 analysis35 extraction35)
  exact tail

/-- ParentWF and the actual head bound derive reconstruction success, rather
than assume a word supplied by the caller. -/
theorem productFound_total {img k l r svc st parent label old i log drops s}
    (frame : ProductFoundFrame k l r st parent label old i log drops s)
    (gate : RelationReconstruct.body.check img = true) (parents : RustSearchWitness.ParentWF st.store)
    (inside : parent < st.store.nodes.length) (enough : 4*st.store.nodes.length+4 ≤ svc.reconstructFuel)
    (mono : old ≤ svc.now i) (monoExtract : svc.now (i+1) ≤ svc.now (i+2)) :
    ∃ word, RustSearchWitness.reconstruct st.store parent = some word ∧ RustSearchWitness.Chain st.store parent word ∧
      Returns (proofWorld img (.product k l r) svc) productCode 26 s
        (TerminalReturn (productFoundResult svc st word label old i) (i+3) (foundClockLog svc old i log)
          (drops++[directDrop s 20,directDrop s 17,directDrop s 11]) [20,17,11]) := by
  obtain ⟨word,source,chain,_⟩ := RustSearchWitness.reconstruct_admitted st.store parents parent inside
  exact ⟨word,source,chain,productFound_exact frame gate source enough mono monoExtract⟩

end RegexRel.OneReader.RelationSearch
