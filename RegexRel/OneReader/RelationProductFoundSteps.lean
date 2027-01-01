import RegexRel.OneReader.RelationTerminalNodes
import RegexRel.OneReader.RelationDispatchProductAttemptPath

/-! The entire original product Found arm. The label comes from the live
classification result, and the witness is rebuilt by the actual parent
walker. The two measured phases use the original distinct clock calls. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (productCode)
open MatchReport (RawResult)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def found26Prep (s : Store) (label : String) : Store := (s.set 48 (.str label)).set 52 (.ref 5 [])
def found27 (s : Store) (label : String) (old current i : Nat) (log : List Val) : Store :=
  (terminalClock (found26Prep s label) i log (elapsedEvent old current)).set 51 (.nat (current-old))

theorem productFound26 {img k l r svc s label old i log}
    (classified : s 46 = .node "Some" [.str label]) (started : s 5 = .nat old)
    (cursor : s cursorSlot = .nat i) (journal : s clockSlot = .node "Clock" log) (mono : old ≤ svc.now i) :
    advance (proofWorld img (.product k l r) svc) productCode[26] s = some (27,found27 s label old (svc.now i) i log) := by
  let t := found26Prep s label
  have read : deref t (.ref 5 []) = some (.nat old) := by simp [t,found26Prep,deref,sub,Store.set,started]
  change s 500 = .nat i at cursor
  change s 501 = .node "Clock" log at journal
  have c : t cursorSlot = .nat i := by simp [t,found26Prep,Store.set,cursorSlot,cursor]
  have j : t clockSlot = .node "Clock" log := by simp [t,found26Prep,Store.set,clockSlot,journal]
  have called := terminalElapsedCall (img:=img) (q:=.product k l r) read c j mono
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[26].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,classified,t,found26Prep]
  rw [advance,assigned]
  have a : t 52 = .ref 5 [] := by simp [t,found26Prep,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,found27,t]

def found28 (s : Store) (ns : Nat) : Store := (s.set 50 (.ref 51 [])).set 49 (.nat (ns/1000000))

theorem productFound27 {img k l r svc s ns} (h : s 51 = .nat ns) :
    advance (proofWorld img (.product k l r) svc) productCode[27] s = some (28,found28 s ns) := by
  let t := s.set 50 (.ref 51 [])
  have read : deref t (.ref 51 []) = some (.nat ns) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.product k l r) svc).call "Duration::as_millis" [.ref 51 []] t = some (.nat (ns/1000000),t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_millis _ _ _ _ _ _ read]
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[27].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have a : t 50 = .ref 51 [] := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,found28,t]

def found29 (s : Store) (i now : Nat) (log : List Val) : Store := (terminalClock s i log (nowEvent now)).set 53 (.nat now)

theorem productFound28 {img k l r svc s i log} (cursor : s cursorSlot = .nat i) (journal : s clockSlot = .node "Clock" log) :
    advance (proofWorld img (.product k l r) svc) productCode[28] s = some (29,found29 s i (svc.now i) log) := by
  have called := terminalNowCall (img:=img) (q:=.product k l r) (svc:=svc) cursor journal
  simp [advance,productCode,assignAll,End.next,store,locate,walk,put,called,found29]

def found30 (s : Store) : Store := (s.set 56 (.ref 11 [])).set 55 (.ref 11 [])

theorem productFound29 (img : Array String) (k : ProductQuery) (l r : Nfa) (svc : Services) (s : Store) :
    advance (proofWorld img (.product k l r) svc) productCode[29] s = some (30,found30 s) := by
  let t := s.set 56 (.ref 11 [])
  have called : (proofWorld img (.product k l r) svc).call "<Vec<analysis::SearchNode<analysis::ProductKey>> as Deref>::deref" [.ref 11 []] t = some (.ref 11 [],t) :=
    terminalNodesDeref img (.product k l r) svc t (.ref 11 [])
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[29].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,store,locate,walk,put,t]
  rw [advance,assigned]
  have a : t 56 = .ref 11 [] := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,found30,t]

theorem productFound30 {img k l r svc s} (st : RustSearchStorage.Store (.product k l r))
    (parent : Nat) (word : List Scalar) (gate : RelationReconstruct.body.check img = true)
    (source : RustSearchWitness.reconstruct st parent = some word) (nodes : s 11 = productNodes (.product k l r) st)
    (head : s 26 = .nat parent) (ref : s 55 = .ref 11 []) (enough : 4*st.nodes.length+4 ≤ svc.reconstructFuel) :
    advance (proofWorld img (.product k l r) svc) productCode[30] s = some (31,s.set 54 (.str (RustSearchWitness.encode word))) := by
  have read : deref s (.ref 11 []) = some (RelationActualNodes.nodesVal (RelationKeys.encode (.product k l r)) st) := by
    simp [deref,sub,nodes,productNodes]
  have called : (proofWorld img (.product k l r) svc).call "analysis::reconstruct::<analysis::ProductKey>" [.ref 11 [],.nat parent] s =
      some (.str (RustSearchWitness.encode word),s) := terminalReconstructCall gate st source read enough
  simp [advance,productCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,store,put,ref,head,called]

def found32 (s : Store) (old current i : Nat) (log : List Val) : Store :=
  (terminalClock (s.set 60 (.ref 53 [])) i log (elapsedEvent old current)).set 59 (.nat (current-old))

theorem productFound31 {img k l r svc s old i log} (started : s 53 = .nat old)
    (cursor : s cursorSlot = .nat i) (journal : s clockSlot = .node "Clock" log) (mono : old ≤ svc.now i) :
    advance (proofWorld img (.product k l r) svc) productCode[31] s = some (32,found32 s old (svc.now i) i log) := by
  let t := s.set 60 (.ref 53 [])
  have read : deref t (.ref 53 []) = some (.nat old) := by simp [t,deref,sub,Store.set,started]
  change s 500 = .nat i at cursor
  change s 501 = .node "Clock" log at journal
  have c : t cursorSlot = .nat i := by simp [t,Store.set,cursorSlot,cursor]
  have j : t clockSlot = .node "Clock" log := by simp [t,Store.set,clockSlot,journal]
  have called := terminalElapsedCall (img:=img) (q:=.product k l r) read c j mono
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[31].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have a : t 60 = .ref 53 [] := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,found32,t]

def found33 (s : Store) (ns : Nat) : Store := (s.set 58 (.ref 59 [])).set 57 (.nat (ns/1000000))

theorem productFound32 {img k l r svc s ns} (h : s 59 = .nat ns) :
    advance (proofWorld img (.product k l r) svc) productCode[32] s = some (33,found33 s ns) := by
  let t := s.set 58 (.ref 59 [])
  have read : deref t (.ref 59 []) = some (.nat ns) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.product k l r) svc).call "Duration::as_millis" [.ref 59 []] t = some (.nat (ns/1000000),t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_millis _ _ _ _ _ _ read]
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[32].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have a : t 58 = .ref 59 [] := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,found33,t]

def found34 (s : Store) (word label : String) : Store :=
  ((s.set 61 (.node "Found" [])).set 62 (.node "Some" [.str word])).set 64 (.str label)

theorem productFound33 {img k l r svc s word label} (w : s 54 = .str word) (lab : s 48 = .str label) :
    advance (proofWorld img (.product k l r) svc) productCode[33] s = some (34,found34 s word label) := by
  let t := (s.set 61 (.node "Found" [])).set 62 (.node "Some" [.str word])
  have called : (proofWorld img (.product k l r) svc).call "<str as ToOwned>::to_owned" [.str label] t = some (.str label,t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]; rfl
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[33].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,w,Store.set]
  rw [advance,assigned]
  have a : t 48 = .str label := by simp [t,Store.set,lab]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,lab,called,found34,t]

def found35 (s : Store) (label : String) (n : Nat) : Store :=
  ((s.set 63 (.node "Some" [.str label])).set 66 (.ref 11 [])).set 65 (.nat n)

theorem productFound34 {img k l r svc s label} (st : RustSearchStorage.Store (.product k l r))
    (lab : s 64 = .str label) (nodes : s 11 = productNodes (.product k l r) st) :
    advance (proofWorld img (.product k l r) svc) productCode[34] s = some (35,found35 s label st.nodes.length) := by
  let t := (s.set 63 (.node "Some" [.str label])).set 66 (.ref 11 [])
  have read : deref t (.ref 11 []) = some (RelationActualNodes.nodesVal (RelationKeys.encode (.product k l r)) st) := by
    simp [t,deref,sub,Store.set,nodes,productNodes]
  have called : (proofWorld img (.product k l r) svc).call "Vec::<analysis::SearchNode<analysis::ProductKey>>::len" [.ref 11 []] t =
      some (.nat st.nodes.length,t) := terminalNodesLength st read
  have assigned : assignAll (proofWorld img (.product k l r) svc) s productCode[34].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,lab,Store.set]
  rw [advance,assigned]
  have a : t 66 = .ref 11 [] := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,a,called,found35,t]

def productFoundRaw (word label : String) (vis gen analysis extraction : Nat) : RawResult :=
  ⟨.found,some word,some label,vis,gen,analysis,extraction⟩

def found84 (s : Store) (word label : String) (vis gen analysis extraction : Nat) : Store :=
  (s.set 67 (.nat gen)).set 0 (BaseReport.outcomeValue (productFoundRaw word label vis gen analysis extraction))

theorem productFound35 {img k l r svc s word label vis gen analysis extraction}
    (h1 : s 61 = .node "Found" []) (h2 : s 62 = .node "Some" [.str word]) (h3 : s 63 = .node "Some" [.str label])
    (h4 : s 65 = .nat vis) (h5 : s 22 = .nat gen) (h6 : s 49 = .nat analysis) (h7 : s 57 = .nat extraction) :
    advance (proofWorld img (.product k l r) svc) productCode[35] s = some (84,found84 s word label vis gen analysis extraction) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,Store.set,
    h1,h2,h3,h4,h5,h6,h7,found84,productFoundRaw,BaseReport.outcomeValue,BaseReport.statusValue,BaseReport.optionValue]

end RegexRel.OneReader.RelationSearch
