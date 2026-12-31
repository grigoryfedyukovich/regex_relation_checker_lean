import RegexRel.OneReader.GroupDepthRun

namespace RegexRel.OneReader.GroupDepth

set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem nil_returns {img : Array String} {s : Store} {st : ScanState} {off : Nat}
    (h : Inv s st off []) : Returns (world img) code 3 s (fun t => t 0 = okValue) := by
  rcases h with ⟨p,e,d,i,v⟩
  let w := world img
  let t := (s.set 9 (.ref 7 [])).set 8 (.node "None" [])
  let u := t.set 10 (.nat 0)
  let z := u.set 0 okValue
  have h3 : advance w b3 s = some (4,t) := by
    simp [w,t,b3,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      world,call,Store.set,iterator,i]
  have h4 : advance w b4 t = some (7,u) := by
    simp [w,t,u,b4,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      world,tags,Store.set]
  have h7 : advance w b7 u = some (35,z) := by
    simp [w,z,b7,okValue,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,Store.set]
  have last : Returns w code 35 z (fun v => v 0 = okValue) :=
    Returns.done (c := b35) rfl rfl rfl (by simp [z,Store.set])
  exact Returns.back (c := b3) rfl (by decide) h3
    (Returns.back (c := b4) rfl (by decide) h4
      (Returns.back (c := b7) rfl (by decide) h7 last))

def itemStore (s : Store) (off : Nat) (ch : Char) (rest : List Char) : Store :=
  ((s.set 9 (.ref 7 [])).set 7 (iterator (off+ch.utf8Size) rest)).set 8
    (.node "Some" [.node "" [.nat off,.char ch]])

def entered (s : Store) (st : ScanState) (off : Nat) (ch : Char) (rest : List Char) : Store :=
  ((((itemStore s off ch rest).set 10 (.nat 1)).set 11 (.nat off)).set 12 (.char ch)).set 13 (.bool st.escaped)

theorem read_cons {img : Array String} {s : Store} {st : ScanState} {off : Nat}
    {ch : Char} {cs : List Char} {P : Store → Prop}
    (h : Inv s st off (ch :: cs)) (bound : off + ch.utf8Size < 2^64)
    (cont : Returns (world img) code (if st.escaped then 8 else 9)
      (entered s st off ch cs) P) :
    Returns (world img) code 3 s P := by
  rcases h with ⟨p,e,d,i,v⟩
  let w := world img
  let t := itemStore s off ch cs
  let u := t.set 10 (.nat 1)
  let z := entered s st off ch cs
  have h3 : advance w b3 s = some (4,t) := by
    simp [w,t,itemStore,b3,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      world,call,Store.set,iterator,i,bound]
  have h4 : advance w b4 t = some (6,u) := by
    simp [w,t,u,itemStore,b4,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      world,tags,Store.set]
  have h6 : advance w b6 u = some ((if st.escaped then 8 else 9),z) := by
    cases he : st.escaped <;>
      simp [w,t,u,z,entered,itemStore,b6,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
        End.next,truth,world,tags,Store.set,e,he]
  exact Returns.back (c := b3) rfl (by decide) h3
    (Returns.back (c := b4) rfl (by decide) h4
      (Returns.back (c := b6) rfl (by decide) h6 cont))

theorem escaped_step {img : Array String} {s : Store} {st : ScanState} {off : Nat}
    {ch : Char} {cs : List Char} {P : Store → Prop}
    (h : Inv s st off (ch :: cs)) (escaped : st.escaped = true)
    (cont : ∀ t, Inv t (step st ch) (off+ch.utf8Size) cs → Returns (world img) code 3 t P) :
    Returns (world img) code 8 (entered s st off ch cs) P := by
  let u := entered s st off ch cs
  let t := u.set 3 (.bool false)
  have h8 : advance (world img) b8 u = some (3,t) := by rfl
  have inv : Inv t (step st ch) (off+ch.utf8Size) cs := by
    rcases h with ⟨p,e,d,i,v⟩
    simp [Inv,t,u,entered,itemStore,Store.set,step,escaped,p,d,v]
  exact Returns.back (c := b8) rfl (by decide) h8 (cont t inv)

theorem charEq (a b : Char) : (a.toNat == b.toNat) = (a == b) := rfl

end RegexRel.OneReader.GroupDepth
