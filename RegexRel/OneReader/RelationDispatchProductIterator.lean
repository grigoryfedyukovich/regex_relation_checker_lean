import RegexRel.OneReader.RelationDispatchProductAccept

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RelationSearchCapture (productCode)
open RelationFrontend (Reaches)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def pCharsValue (cs : List Char) : Val := .node "Chars" (cs.map Val.char)
def pNextChars (s : Store) (cs : List Char) : Store :=
  let t := s.set 86 (.ref 84 [])
  match cs with
  | [] => t.set 85 (.node "None" [])
  | c::rest => (t.set 84 (pCharsValue rest)).set 85 (.node "Some" [.char c])

theorem product_iter48 {img q l r svc s cs} (h : s 84 = pCharsValue cs) :
    advance (proofWorld img (.product q l r) svc) productCode[48] s = some (49,pNextChars s cs) := by
  let t := s.set 86 (.ref 84 [])
  have read : deref t (.ref 84 []) = some (pCharsValue cs) := by simp [t,deref,sub,Store.set,h]
  have called : (proofWorld img (.product q l r) svc).call "<std::vec::IntoIter<char> as Iterator>::next" [.ref 84 []] t =
    match cs with
    | [] => some (.node "None" [],t)
    | c::rest => some (.node "Some" [.char c],t.set 84 (pCharsValue rest)) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    cases cs <;> simp [world,read,pCharsValue,writeRef,put]
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[48].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t]
  rw [advance,assigned]
  have r : t 86 = .ref 84 [] := by simp [t,Store.set]
  cases cs <;> simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,called,pNextChars,t]

theorem product_iterBranch49_none {img q l r svc s} (h : s 85 = .node "None" []) :
    advance (proofWorld img (.product q l r) svc) productCode[49] s = some (52,s.set 87 (.nat 0)) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    truth,Store.set,h,proofWorld,world]

theorem product_iterBranch49_some {img q l r svc s c} (h : s 85 = .node "Some" [.char c]) :
    advance (proofWorld img (.product q l r) svc) productCode[49] s = some (51,s.set 87 (.nat 1)) := by
  simp [advance,productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    truth,Store.set,h,proofWorld,world]

def pElapsedLetter (s : Store) (c : Char) (cursor start now : Nat) (log : List Val) : Store :=
  let t := (s.set 88 (.char c)).set 92 (.ref 5 [])
  let t := (t.set cursorSlot (.nat (cursor+1))).set clockSlot
    (.node "Clock" (log++[.node "Elapsed" [.nat start,.nat now,.nat (now-start)]]))
  t.set 91 (.nat (now-start))

theorem product_elapsed51 {img q l r svc s c cursor start log}
    (popped : s 85 = .node "Some" [.char c]) (began : s 5 = .nat start)
    (cur : s cursorSlot = .nat cursor) (journal : s clockSlot = .node "Clock" log)
    (monotone : start ≤ svc.now cursor) :
    advance (proofWorld img (.product q l r) svc) productCode[51] s =
      some (53,pElapsedLetter s c cursor start (svc.now cursor) log) := by
  let t := (s.set 88 (.char c)).set 92 (.ref 5 [])
  have old : deref t (.ref 5 []) = some (.nat start) := by simp [t,deref,sub,Store.set,began]
  have cu : t cursorSlot = .nat cursor := by simp [t,cursorSlot,Store.set,show s 500 = .nat cursor from cur]
  have jo : t clockSlot = .node "Clock" log := by simp [t,clockSlot,Store.set,show s 501 = .node "Clock" log from journal]
  have call : (proofWorld img (.product q l r) svc).call "Instant::elapsed" [.ref 5 []] t =
      some (.nat (svc.now cursor-start),(t.set cursorSlot (.nat (cursor+1))).set clockSlot
        (.node "Clock" (log++[.node "Elapsed" [.nat start,.nat (svc.now cursor),.nat (svc.now cursor-start)]]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_elapsed _ _ _ _ _ _ old]
    simp [consumeClock,clockCursor,events,cu,jo,monotone]
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[51].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,popped,Store.set]
  rw [advance,assigned]
  have r : t 92 = .ref 5 [] := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,call,pElapsedLetter,t]

def pDeadlineLetter (s : Store) (elapsed deadline : Nat) : Store :=
  (((s.set 90 (.ref 91 [])).set 93 (.ref 6 [])).set 89 (.bool (decide (deadline ≤ elapsed))))

theorem product_deadline53 {img q l r svc s elapsed deadline} (e : s 91 = .nat elapsed) (d : s 6 = .nat deadline) :
    advance (proofWorld img (.product q l r) svc) productCode[53] s = some (54,pDeadlineLetter s elapsed deadline) := by
  let t := (s.set 90 (.ref 91 [])).set 93 (.ref 6 [])
  have a : deref t (.ref 91 []) = some (.nat elapsed) := by simp [t,deref,sub,Store.set,e]
  have b : deref t (.ref 6 []) = some (.nat deadline) := by simp [t,deref,sub,Store.set,d]
  have call : (proofWorld img (.product q l r) svc).call "<Duration as PartialOrd>::ge" [.ref 91 [],.ref 6 []] t =
      some (.bool (decide (deadline ≤ elapsed)),t) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide)]
    exact call_ge _ _ _ _ _ _ _ _ a b
  have assigned : assignAll (proofWorld img (.product q l r) svc) s productCode[53].body = some t := by
    simp [productCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,t,Store.set]
  rw [advance,assigned]
  have r : t 90 = .ref 91 [] := by simp [t,Store.set]
  have q : t 93 = .ref 6 [] := by simp [t,Store.set]
  simp [productCode,End.next,Arg.eval,load,locate,walk,sub,store,put,r,q,call,pDeadlineLetter,t]

theorem product_deadline54 {img q l r svc s b} (h : s 89 = .bool b) :
    advance (proofWorld img (.product q l r) svc) productCode[54] s =
      some (if b then 55 else 57,s) := by
  cases b <;> simp [advance,productCode,assignAll,End.next,Arg.eval,load,locate,walk,sub,truth,h]

def pIterDrop (s : Store) (r : Nat) (v : Val) (log : List Val) : Store :=
  (s.set dropSlot (.node "Drops" (log++[.node "Drop" [.ref r [],v]]))).set r .released

theorem product_iterDrop52 {img q l r svc s v log} (h : s 84 = v) (j : s dropSlot = .node "Drops" log) :
    advance (proofWorld img (.product q l r) svc) productCode[52] s = some (76,pIterDrop s 84 v log) := by
  have call : (proofWorld img (.product q l r) svc).call "@drop" [.ref 84 [],v] s =
      some (unit,s.set dropSlot (.node "Drops" (log++[.node "Drop" [.ref 84 [],v]]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_drop]
    simp [dropCall,events,j]
  simp [advance,productCode,assignAll,End.next,dropArgs,finishDrop,locate,walk,sub,put,h,call,unit,pIterDrop]

theorem product_iterDrop76 {img q l r svc s v log} (h : s 68 = v) (j : s dropSlot = .node "Drops" log) :
    advance (proofWorld img (.product q l r) svc) productCode[76] s = some (11,pIterDrop s 68 v log) := by
  have call : (proofWorld img (.product q l r) svc).call "@drop" [.ref 68 [],v] s =
      some (unit,s.set dropSlot (.node "Drops" (log++[.node "Drop" [.ref 68 [],v]]))) := by
    rw [proofWorld_other _ _ _ _ _ _ (by decide),call_drop]
    simp [dropCall,events,j]
  simp [advance,productCode,assignAll,End.next,dropArgs,finishDrop,locate,walk,sub,put,h,call,unit,pIterDrop]

/-- An exhausted iterator never samples the clock. It retires both
the materialized character iterator and the outgoing sets before FIFO. -/
theorem product_iterator_end {img q l r svc s labels log}
    (cs : s 84 = pCharsValue []) (ls : s 68 = labels)
    (j : s dropSlot = .node "Drops" log) :
    Reaches (proofWorld img (.product q l r) svc) productCode [48,49,52,76,11] s
      (fun t => t = pIterDrop (pIterDrop ((pNextChars s []).set 87 (.nat 0)) 84 (pCharsValue []) log)
          68 labels (log++[.node "Drop" [.ref 84 [],pCharsValue []]])) := by
  apply Reaches.step rfl (product_iter48 cs)
  have n : pNextChars s [] 85 = .node "None" [] := by simp [pNextChars,Store.set]
  apply Reaches.step rfl (product_iterBranch49_none n)
  let t := (pNextChars s []).set 87 (.nat 0)
  have v : t 84 = pCharsValue [] := by simp [t,pNextChars,Store.set,cs]
  have jj : t dropSlot = .node "Drops" log := by simp [t,pNextChars,Store.set,dropSlot,show s 502 = .node "Drops" log from j]
  apply Reaches.step rfl (product_iterDrop52 v jj)
  let u := pIterDrop t 84 (pCharsValue []) log
  have lv : u 68 = labels := by simp [u,pIterDrop,t,pNextChars,Store.set,dropSlot,ls]
  have lj : u dropSlot = .node "Drops" (log++[.node "Drop" [.ref 84 [],pCharsValue []]]) := by
    simp [u,pIterDrop,Store.set,dropSlot]
  apply Reaches.step rfl (product_iterDrop76 lv lj)
  exact Reaches.stop rfl

def pLetterPolled (s : Store) (c : Char) (cs : List Char) (i start now deadline : Nat)
    (log : List Val) : Store :=
  pDeadlineLetter (pElapsedLetter ((pNextChars s (c::cs)).set 87 (.nat 1)) c i start now log)
    (now-start) deadline

/-- Each live representative moves the exact iterator tail and samples
one clock value before the successor attempt, including equal deadline. -/
theorem product_letter_poll {img q l r svc s c cs i start deadline log}
    (chars : s 84 = pCharsValue (c::cs)) (began : s 5 = .nat start)
    (dur : s 6 = .nat deadline)
    (cur : s cursorSlot = .nat i) (j : s clockSlot = .node "Clock" log)
    (mono : start ≤ svc.now i) :
    Reaches (proofWorld img (.product q l r) svc) productCode
      ([48,49,51,53,54]++[if deadline ≤ svc.now i-start then 55 else 57]) s
      (fun t => t = pLetterPolled s c cs i start (svc.now i) deadline log) := by
  apply Reaches.step rfl (product_iter48 chars)
  have n : pNextChars s (c::cs) 85 = .node "Some" [.char c] := by simp [pNextChars,Store.set]
  apply Reaches.step rfl (product_iterBranch49_some n)
  let t := (pNextChars s (c::cs)).set 87 (.nat 1)
  have n' : t 85 = .node "Some" [.char c] := by simp [t,pNextChars,Store.set]
  have began' : t 5 = .nat start := by simp [t,pNextChars,Store.set,began]
  have cur' : t cursorSlot = .nat i := by
    simp [t,pNextChars,Store.set,cursorSlot,show s 500 = .nat i from cur]
  have j' : t clockSlot = .node "Clock" log := by
    simp [t,pNextChars,Store.set,clockSlot,show s 501 = .node "Clock" log from j]
  apply Reaches.step rfl (product_elapsed51 n' began' cur' j' mono)
  let u := pElapsedLetter t c i start (svc.now i) log
  have e : u 91 = .nat (svc.now i-start) := by simp [u,pElapsedLetter,Store.set]
  have d : u 6 = .nat deadline := by
    simp [u,pElapsedLetter,t,pNextChars,Store.set,cursorSlot,clockSlot,dur]
  apply Reaches.step rfl (product_deadline53 e d)
  have b : pDeadlineLetter u (svc.now i-start) deadline 89 = .bool (decide (deadline ≤ svc.now i-start)) := by
    simp [pDeadlineLetter,Store.set]
  have last := product_deadline54 (img:=img) (q:=q) (l:=l) (r:=r) (svc:=svc) b
  have last' : advance (proofWorld img (.product q l r) svc) productCode[54]
      (pDeadlineLetter u (svc.now i-start) deadline) =
      some (if deadline ≤ svc.now i-start then 55 else 57,pDeadlineLetter u (svc.now i-start) deadline) := by
    simpa only [decide_eq_true_eq] using last
  apply Reaches.step rfl last'
  exact Reaches.stop rfl

end RegexRel.OneReader.RelationSearch
