import RegexRel.OneReader.GroupDepthStep

namespace RegexRel.OneReader.GroupDepth

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def positionTag : Position → Nat
  | .outside => 0 | .opened => 1 | .negated => 2 | .inside => 3

def dispatch : Position → Nat
  | .outside => 13 | .opened => 12 | .negated => 10 | .inside => 11

def dispatchStore (s : Store) (st : ScanState) (off : Nat) (ch : Char) (cs : List Char) : Store :=
  ((entered s st off ch cs).set 3 (.bool (ch == '\\'))).set 15 (.nat (positionTag st.pos))

/-- The scalar has actually been read from the iterator. Only the independent
model's auxiliary maximum is absent: the compiled scanner never uses it. -/
def Ready (s : Store) (depth off : Nat) (ch : Char) (cs : List Char) : Prop :=
  s 12 = .char ch ∧ s 4 = .nat depth ∧ s 3 = .bool (ch == '\\') ∧
  s 7 = iterator (off+ch.utf8Size) cs ∧ s 80 = .nat 128 ∧ s 11 = .nat off

theorem dispatch_next {img : Array String} {s : Store} {st : ScanState} {off : Nat}
    {ch : Char} {cs : List Char} {P : Store → Prop}
    (h : Inv s st off (ch :: cs))
    (cont : ∀ t, Ready t st.depth off ch cs → Returns (world img) code (dispatch st.pos) t P) :
    Returns (world img) code 9 (entered s st off ch cs) P := by
  let u := entered s st off ch cs
  let t := dispatchStore s st off ch cs
  rcases h with ⟨p,e,d,i,v⟩
  have ready : Ready t st.depth off ch cs := by
    simp [Ready,t,dispatchStore,entered,itemStore,Store.set,d,v]
  have h9 : advance (world img) b9 u = some (dispatch st.pos,t) := by
    cases hp : st.pos <;>
      simp [u,t,dispatchStore,entered,itemStore,Store.set,b9,advance,world,constants,tags,
        assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
        binaryValue,compareUnsigned,binary,charEq,positionTag,dispatch,p,hp,posVal]
  exact Returns.back (c := b9) rfl (by decide) h9 (cont t ready)

def endClass (s : Store) (p : Position) : Store :=
  (s.set 14 (posVal p)).set 2 (posVal p)

theorem class_finish {img : Array String} {s : Store} {p : Position}
    {pc : Nat} {c : Code} {P : Store → Prop}
    (at_ : code[pc]? = some c) (live : c.last ≠ .ret)
    (h : advance (world img) c s = some (34,s.set 14 (posVal p)))
    (cont : Returns (world img) code 3 (endClass s p) P) :
    Returns (world img) code pc s P := by
  have h34 : advance (world img) b34 (s.set 14 (posVal p)) = some (3,endClass s p) := by
    simp [b34,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,Store.set,endClass]
  exact Returns.back at_ live h
    (Returns.back (c := b34) rfl (by decide) h34 cont)

theorem endClass_inv {s : Store} {d off : Nat} {ch : Char} {cs : List Char} {p : Position}
    (r : Ready s d off ch cs) :
    Inv (endClass s p) ⟨p,ch == '\\',d⟩ (off+ch.utf8Size) cs := by
  rcases r with ⟨c,depth,e,i,v,offset⟩
  simp [Inv,endClass,Store.set,depth,e,i,v]

theorem negated_flow {img : Array String} {s : Store} {d off : Nat} {ch : Char} {cs : List Char}
    {P : Store → Prop} (r : Ready s d off ch cs)
    (cont : ∀ t, Inv t ⟨.inside,ch == '\\',d⟩ (off+ch.utf8Size) cs →
      Returns (world img) code 3 t P) : Returns (world img) code 10 s P := by
  exact class_finish (c := b10) rfl (by decide) rfl (cont _ (endClass_inv r))

theorem opened_flow {img : Array String} {s : Store} {d off : Nat} {ch : Char} {cs : List Char}
    {P : Store → Prop} (r : Ready s d off ch cs)
    (cont : ∀ t, Inv t ⟨if ch = '^' then .negated else .inside,ch == '\\',d⟩ (off+ch.utf8Size) cs →
      Returns (world img) code 3 t P) : Returns (world img) code 12 s P := by
  let t := s.set 38 (.bool (ch == '^'))
  have ready : Ready t d off ch cs := by
    rcases r with ⟨c,h,e,i,v,u⟩
    simp [Ready,t,Store.set,c,h,e,i,v,u]
  by_cases eq : ch = '^'
  · have h12 : advance (world img) b12 s = some (32,t) := by
      simp [b12,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,truth,
        Store.set,binaryValue,compareUnsigned,binary,r.1,t,eq]
    refine Returns.back (c := b12) rfl (by decide) h12 ?_
    exact class_finish (c := b32) rfl (by decide) rfl
      (cont _ (by simpa [eq] using (endClass_inv (p := .negated) ready)))
  · have ne : (ch == '^') = false := beq_eq_false_iff_ne.mpr eq
    have h12 : advance (world img) b12 s = some (10,t) := by
      simp [b12,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,truth,
        Store.set,binaryValue,compareUnsigned,binary,r.1,t,charEq,ne]
    refine Returns.back (c := b12) rfl (by decide) h12 ?_
    exact class_finish (c := b10) rfl (by decide) rfl
      (cont _ (by simpa [eq] using (endClass_inv (p := .inside) ready)))

theorem inside_flow {img : Array String} {s : Store} {d off : Nat} {ch : Char} {cs : List Char}
    {P : Store → Prop} (r : Ready s d off ch cs)
    (cont : ∀ t, Inv t ⟨if ch = ']' then .outside else .inside,ch == '\\',d⟩ (off+ch.utf8Size) cs →
      Returns (world img) code 3 t P) : Returns (world img) code 11 s P := by
  let t := s.set 39 (.bool (ch == ']'))
  have ready : Ready t d off ch cs := by
    rcases r with ⟨c,h,e,i,v,u⟩
    simp [Ready,t,Store.set,c,h,e,i,v,u]
  by_cases eq : ch = ']'
  · have h11 : advance (world img) b11 s = some (33,t) := by
      simp [b11,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,truth,
        Store.set,binaryValue,compareUnsigned,binary,r.1,t,eq]
    refine Returns.back (c := b11) rfl (by decide) h11 ?_
    exact class_finish (c := b33) rfl (by decide) rfl
      (cont _ (by simpa [eq] using (endClass_inv (p := .outside) ready)))
  · have ne : (ch == ']') = false := beq_eq_false_iff_ne.mpr eq
    have h11 : advance (world img) b11 s = some (10,t) := by
      simp [b11,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,truth,
        Store.set,binaryValue,compareUnsigned,binary,r.1,t,charEq,ne]
    refine Returns.back (c := b11) rfl (by decide) h11 ?_
    exact class_finish (c := b10) rfl (by decide) rfl
      (cont _ (by simpa [eq] using (endClass_inv (p := .inside) ready)))

end RegexRel.OneReader.GroupDepth
