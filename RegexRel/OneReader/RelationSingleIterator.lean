import RegexRel.OneReader.RelationSingleOutgoing

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key)
open RustNfaArena
open RelationSearchCapture (singleCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def charsValue (cs : List Char) : Val := .node "Chars" (cs.map Val.char)
def nextChars (s : Store) (cs : List Char) : Store :=
  let t := s.set 70 (.ref 68 [])
  match cs with
  | [] => t.set 69 (.node "None" [])
  | c::rest => (t.set 68 (charsValue rest)).set 69 (.node "Some" [.char c])

theorem iter39 {img g svc s cs} (h : s 68 = charsValue cs) :
    advance (proofWorld img (.single g) svc) singleCode[39] s = some (40,nextChars s cs) := by
  let t := s.set 70 (.ref 68 [])
  have read : deref t (.ref 68 []) = some (charsValue cs) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.single g) svc).call "<std::vec::IntoIter<char> as Iterator>::next" [.ref 68 []] t =
    match cs with
    | [] => some (.node "None" [],t)
    | c::rest => some (.node "Some" [.char c],t.set 68 (charsValue rest)) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    cases cs <;> simp [world,read,charsValue,writeRef,put]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[39].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 70 = .ref 68 [] := by simp [t,Store.set]
  cases cs <;> simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,nextChars,t]

theorem iterBranch40_none {img g svc s} (h : s 69 = .node "None" []) :
    advance (proofWorld img (.single g) svc) singleCode[40] s = some (43,s.set 71 (.nat 0)) := by
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    truth,Store.set,h,proofWorld,world]

theorem iterBranch40_some {img g svc s c} (h : s 69 = .node "Some" [.char c]) :
    advance (proofWorld img (.single g) svc) singleCode[40] s = some (42,s.set 71 (.nat 1)) := by
  simp [advance,singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    truth,Store.set,h,proofWorld,world]

def elapsedLetter (s : Store) (c : Char) (cursor start now : Nat) (log : List Val) : Store :=
  let t := (s.set 72 (.char c)).set 76 (.ref 3 [])
  let t := (t.set cursorSlot (.nat (cursor+1))).set clockSlot
    (.node "Clock" (log++[.node "Elapsed" [.nat start,.nat now,.nat (now-start)]]))
  t.set 75 (.nat (now-start))

theorem elapsed42 {img g svc s c cursor start log}
    (popped : s 69 = .node "Some" [.char c]) (began : s 3 = .nat start)
    (cur : s cursorSlot = .nat cursor) (journal : s clockSlot = .node "Clock" log)
    (monotone : start ≤ svc.now cursor) :
    advance (proofWorld img (.single g) svc) singleCode[42] s =
      some (44,elapsedLetter s c cursor start (svc.now cursor) log) := by
  let t := (s.set 72 (.char c)).set 76 (.ref 3 [])
  have old : deref t (.ref 3 []) = some (.nat start) := by simp [t,deref,sub,Store.set,began]
  have cu : t cursorSlot = .nat cursor := by simp [t,cursorSlot,Store.set,show s 500 = .nat cursor from cur]
  have jo : t clockSlot = .node "Clock" log := by simp [t,clockSlot,Store.set,show s 501 = .node "Clock" log from journal]
  have call : (proofWorld img (.single g) svc).call "Instant::elapsed" [.ref 3 []] t =
      some (.nat (svc.now cursor-start),(t.set cursorSlot (.nat (cursor+1))).set clockSlot
        (.node "Clock" (log++[.node "Elapsed" [.nat start,.nat (svc.now cursor),.nat (svc.now cursor-start)]]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_elapsed _ _ _ _ _ _ old]
    simp [consumeClock,clockCursor,events,cu,jo,monotone]
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[42].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,popped,Store.set]
  rw [advance,assigned]
  have r : t 76 = .ref 3 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,call,elapsedLetter,t]

def deadlineLetter (s : Store) (elapsed deadline : Nat) : Store :=
  (((s.set 74 (.ref 75 [])).set 77 (.ref 4 [])).set 73 (.bool (decide (deadline ≤ elapsed))))

theorem deadline44 {img g svc s elapsed deadline} (e : s 75 = .nat elapsed) (d : s 4 = .nat deadline) :
    advance (proofWorld img (.single g) svc) singleCode[44] s = some (45,deadlineLetter s elapsed deadline) := by
  let t := (s.set 74 (.ref 75 [])).set 77 (.ref 4 [])
  have a : deref t (.ref 75 []) = some (.nat elapsed) := by simp [t,deref,sub,Store.set,e]
  have b : deref t (.ref 4 []) = some (.nat deadline) := by simp [t,deref,sub,Store.set,d]
  have call : (proofWorld img (.single g) svc).call "<Duration as PartialOrd>::ge" [.ref 75 [],.ref 4 []] t =
      some (.bool (decide (deadline ≤ elapsed)),t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    exact call_ge _ _ _ _ _ _ _ _ a b
  have assigned : assignAll (proofWorld img (.single g) svc) s singleCode[44].body = some t := by
    simp [singleCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,Store.set]
  rw [advance,assigned]
  have r : t 74 = .ref 75 [] := by simp [t,Store.set]
  have q : t 77 = .ref 4 [] := by simp [t,Store.set]
  simp [singleCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,q,call,deadlineLetter,t]

theorem deadline45 {img g svc s b} (h : s 73 = .bool b) :
    advance (proofWorld img (.single g) svc) singleCode[45] s =
      some (if b then 46 else 48,s) := by
  cases b <;> simp [advance,singleCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,truth,h]

def iterDrop (s : Store) (r : Nat) (v : Val) (log : List Val) : Store :=
  (s.set dropSlot (.node "Drops" (log++[.node "Drop" [.ref r [],v]]))).set r .released

theorem iterDrop43 {img g svc s v log} (h : s 68 = v) (j : s dropSlot = .node "Drops" log) :
    advance (proofWorld img (.single g) svc) singleCode[43] s = some (64,iterDrop s 68 v log) := by
  have call : (proofWorld img (.single g) svc).call "@drop" [.ref 68 [],v] s =
      some (unit,s.set dropSlot (.node "Drops" (log++[.node "Drop" [.ref 68 [],v]]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_drop]
    simp [dropCall,events,j]
  simp [advance,singleCode,assignAll,End.next,dropArgs,finishDrop,locate,walk,sub,put,h,call,unit,iterDrop]

theorem iterDrop64 {img g svc s v log} (h : s 58 = v) (j : s dropSlot = .node "Drops" log) :
    advance (proofWorld img (.single g) svc) singleCode[64] s = some (10,iterDrop s 58 v log) := by
  have call : (proofWorld img (.single g) svc).call "@drop" [.ref 58 [],v] s =
      some (unit,s.set dropSlot (.node "Drops" (log++[.node "Drop" [.ref 58 [],v]]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_drop]
    simp [dropCall,events,j]
  simp [advance,singleCode,assignAll,End.next,dropArgs,finishDrop,locate,walk,sub,put,h,call,unit,iterDrop]

end RegexRel.OneReader.RelationSearch
