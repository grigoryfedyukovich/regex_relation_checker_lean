import RegexRel.OneReader.RelationProductFoundSteps
import RegexRel.OneReader.RelationSingleAttemptBase

/-! The entire original singleton Found arm. The label is the captured scalar IN_LANGUAGE constant, and the witness is rebuilt by the actual parent
walker. The two measured phases use the original distinct clock calls. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (singleCode)
open MatchReport (RawResult)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false


def singleFoundStore22 (s : Store) (old current i : Nat) (log : List Val) : Store :=
  (terminalClock (s.set 41 (.ref 3 [])) i log (elapsedEvent old current)).set 40 (.nat (current-old))

theorem singleFound21 {img g svc s old i log}
    (started : s 3 = .nat old) (cursor : s cursorSlot = .nat i) (journal : s clockSlot = .node "Clock" log)
    (mono : old ≤ svc.now i) :
    advance (proofWorld img (.single g) svc) singleCode[21] s = some (22,singleFoundStore22 s old (svc.now i) i log) := by
  let t := s.set 41 (.ref 3 [])
  have read : deref t (.ref 3 []) = some (.nat old) := by simp [t,deref,sub,Store.set,started]
  change s 500 = .nat i at cursor
  change s 501 = .node "Clock" log at journal
  have c : t cursorSlot = .nat i := by simp [t,Store.set,cursorSlot,cursor]
  have j : t clockSlot = .node "Clock" log := by simp [t,Store.set,clockSlot,journal]
  have called := terminalElapsedCall (img:=img) (q:=.single g) read c j mono
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[21].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have a : t 41 = .ref 3 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,singleFoundStore22,t]

def singleFoundStore23 (s : Store) (ns : Nat) : Store := (s.set 39 (.ref 40 [])).set 38 (.nat (ns/1000000))

theorem singleFound22 {img g svc s ns} (h : s 40 = .nat ns) :
    advance (proofWorld img (.single g) svc) singleCode[22] s = some (23,singleFoundStore23 s ns) := by
  let t := s.set 39 (.ref 40 [])
  have read : deref t (.ref 40 []) = some (.nat ns) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.single g) svc).call "Duration::as_millis" [.ref 40 []] t = some (.nat (ns/1000000),t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_millis _ _ _ _ _ _ read]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[22].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have a : t 39 = .ref 40 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,singleFoundStore23,t]

def singleFoundStore24 (s : Store) (i now : Nat) (log : List Val) : Store := (terminalClock s i log (nowEvent now)).set 42 (.nat now)

theorem singleFound23 {img g svc s i log} (cursor : s cursorSlot = .nat i) (journal : s clockSlot = .node "Clock" log) :
    advance (proofWorld img (.single g) svc) singleCode[23] s = some (24,singleFoundStore24 s i (svc.now i) log) := by
  have called := terminalNowCall (img:=img) (q:=.single g) (svc:=svc) cursor journal
  simp [advance,singleCode,assignAll,End.next,store,locate,walk,put,called,singleFoundStore24]

def singleFoundStore25 (s : Store) : Store := (s.set 45 (.ref 8 [])).set 44 (.ref 8 [])

theorem singleFound24 (img : Array String) (g : Nfa) (svc : Services) (s : Store) :
    advance (proofWorld img (.single g) svc) singleCode[24] s = some (25,singleFoundStore25 s) := by
  let t := s.set 45 (.ref 8 [])
  have called : (proofWorld img (.single g) svc).call "<Vec<analysis::SearchNode<SubsetKey>> as Deref>::deref" [.ref 8 []] t = some (.ref 8 [],t) :=
    terminalNodesDeref img (.single g) svc t (.ref 8 [])
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[24].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,store,locate,walk,put,t]
  rw [advance,assigned]
  have a : t 45 = .ref 8 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,singleFoundStore25,t]

theorem singleFound25 {img g svc s} (st : RustSearchStorage.Store (.single g))
    (parent : Nat) (word : List Scalar) (gate : RelationReconstruct.body.check img = true)
    (source : RustSearchWitness.reconstruct st parent = some word) (nodes : s 8 = actualNodes (.single g) st)
    (head : s 23 = .nat parent) (ref : s 44 = .ref 8 []) (enough : 4*st.nodes.length+4 ≤ svc.reconstructFuel) :
    advance (proofWorld img (.single g) svc) singleCode[25] s = some (26,s.set 43 (.str (RustSearchWitness.encode word))) := by
  have read : deref s (.ref 8 []) = some (RelationActualNodes.nodesVal (RelationKeys.encode (.single g)) st) := by
    simp [deref,sub,nodes,actualNodes]
  have called : (proofWorld img (.single g) svc).call "analysis::reconstruct::<SubsetKey>" [.ref 8 [],.nat parent] s =
      some (.str (RustSearchWitness.encode word),s) := terminalReconstructCall gate st source read enough
  simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,ref,head,called]

def singleFoundStore27 (s : Store) (old current i : Nat) (log : List Val) : Store :=
  (terminalClock (s.set 49 (.ref 42 [])) i log (elapsedEvent old current)).set 48 (.nat (current-old))

theorem singleFound26 {img g svc s old i log} (started : s 42 = .nat old)
    (cursor : s cursorSlot = .nat i) (journal : s clockSlot = .node "Clock" log) (mono : old ≤ svc.now i) :
    advance (proofWorld img (.single g) svc) singleCode[26] s = some (27,singleFoundStore27 s old (svc.now i) i log) := by
  let t := s.set 49 (.ref 42 [])
  have read : deref t (.ref 42 []) = some (.nat old) := by simp [t,deref,sub,Store.set,started]
  change s 500 = .nat i at cursor
  change s 501 = .node "Clock" log at journal
  have c : t cursorSlot = .nat i := by simp [t,Store.set,cursorSlot,cursor]
  have j : t clockSlot = .node "Clock" log := by simp [t,Store.set,clockSlot,journal]
  have called := terminalElapsedCall (img:=img) (q:=.single g) read c j mono
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[26].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have a : t 49 = .ref 42 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,singleFoundStore27,t]

def singleFoundStore28 (s : Store) (ns : Nat) : Store := (s.set 47 (.ref 48 [])).set 46 (.nat (ns/1000000))

theorem singleFound27 {img g svc s ns} (h : s 48 = .nat ns) :
    advance (proofWorld img (.single g) svc) singleCode[27] s = some (28,singleFoundStore28 s ns) := by
  let t := s.set 47 (.ref 48 [])
  have read : deref t (.ref 48 []) = some (.nat ns) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.single g) svc).call "Duration::as_millis" [.ref 48 []] t = some (.nat (ns/1000000),t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_millis _ _ _ _ _ _ read]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[27].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have a : t 47 = .ref 48 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,singleFoundStore28,t]


def singleFoundStore29 (s : Store) (word : String) : Store :=
  (((s.set 50 (.node "Found" [])).set 51 (.node "Some" [.str word])).set 54 (.str "in_language")).set 53 (.str "in_language")

theorem singleFound28 {img g svc s word} (w : s 43 = .str word) :
    advance (proofWorld img (.single g) svc) singleCode[28] s = some (29,singleFoundStore29 s word) := by
  let t := ((s.set 50 (.node "Found" [])).set 51 (.node "Some" [.str word])).set 54 (.str "in_language")
  have called : (proofWorld img (.single g) svc).call "<str as ToOwned>::to_owned" [.str "in_language"] t = some (.str "in_language",t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]; rfl
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[28].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,w,Store.set]
    rfl
  rw [advance,assigned]
  have a : t 54 = .str "in_language" := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,singleFoundStore29,t]

def singleFoundStore30 (s : Store) (label : String) (n : Nat) : Store :=
  ((s.set 52 (.node "Some" [.str label])).set 56 (.ref 8 [])).set 55 (.nat n)

theorem singleFound29 {img g svc s label} (st : RustSearchStorage.Store (.single g))
    (lab : s 53 = .str label) (nodes : s 8 = actualNodes (.single g) st) :
    advance (proofWorld img (.single g) svc) singleCode[29] s = some (30,singleFoundStore30 s label st.nodes.length) := by
  let t := (s.set 52 (.node "Some" [.str label])).set 56 (.ref 8 [])
  have read : deref t (.ref 8 []) = some (RelationActualNodes.nodesVal (RelationKeys.encode (.single g)) st) := by
    simp [t,deref,sub,Store.set,nodes,actualNodes]
  have called : (proofWorld img (.single g) svc).call "Vec::<analysis::SearchNode<SubsetKey>>::len" [.ref 8 []] t =
      some (.nat st.nodes.length,t) := terminalNodesLength st read
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[29].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,lab,Store.set]
  rw [advance,assigned]
  have a : t 56 = .ref 8 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,singleFoundStore30,t]

def singleFoundStore72 (s : Store) (word label : String) (vis gen analysis extraction : Nat) : Store :=
  (s.set 57 (.nat gen)).set 0 (BaseReport.outcomeValue (productFoundRaw word label vis gen analysis extraction))

theorem singleFound30 {img g svc s word label vis gen analysis extraction}
    (h1 : s 50 = .node "Found" []) (h2 : s 51 = .node "Some" [.str word]) (h3 : s 52 = .node "Some" [.str label])
    (h4 : s 55 = .nat vis) (h5 : s 19 = .nat gen) (h6 : s 38 = .nat analysis) (h7 : s 46 = .nat extraction) :
    advance (proofWorld img (.single g) svc) singleCode[30] s = some (72,singleFoundStore72 s word label vis gen analysis extraction) := by
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,Store.set,
    h1,h2,h3,h4,h5,h6,h7,singleFoundStore72,productFoundRaw,BaseReport.outcomeValue,BaseReport.statusValue,BaseReport.optionValue]


end RegexRel.OneReader.RelationSearch
