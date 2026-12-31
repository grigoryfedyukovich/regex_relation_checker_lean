import RegexRel.OneReader.GroupDepthClass

namespace RegexRel.OneReader.GroupDepth

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem Ready.setAux {s : Store} {d off i : Nat} {ch : Char} {cs : List Char} {v : Val}
    (r : Ready s d off ch cs) (h : i ≠ 12 ∧ i ≠ 4 ∧ i ≠ 3 ∧ i ≠ 7 ∧ i ≠ 80 ∧ i ≠ 11) :
    Ready (s.set i v) d off ch cs := by
  rcases r with ⟨c,e,f,g,j,k⟩
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  simp [Ready,Store.set,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm h6,c,e,f,g,j,k]

theorem Ready.setDepth {s : Store} {d d' off : Nat} {ch : Char} {cs : List Char}
    (r : Ready s d off ch cs) : Ready (s.set 4 (.nat d')) d' off ch cs := by
  rcases r with ⟨c,e,f,g,j,k⟩
  simp [Ready,Store.set,c,f,g,j,k]

theorem increment_flow {img : Array String} {s : Store} {d off : Nat} {ch : Char} {cs : List Char}
    {P : Store → Prop} (r : Ready s d off ch cs) (small : d < 128)
    (cont : ∀ t, Inv t ⟨.outside,ch == '\\',d+1⟩ (off+ch.utf8Size) cs →
      Returns (world img) code 3 t P) :
    Returns (world img) code 26 s P := by
  let t := s.set 34 (.node "" [.nat (d+1),.bool false])
  let u := t.set 4 (.nat (d+1))
  have wide : d+1 < 2^64 := by omega
  have before : d < 2^64 := by omega
  have safe : d < 18446744073709551615 := by omega
  have h26 : advance (world img) b26 s = some (27,t) := by
    simp [b26,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      Store.set,wordBinary,r.2.1,t,before,Nat.mod_eq_of_lt wide, Nat.not_le_of_gt wide,safe,Nat.not_le_of_gt safe]
  have h27 : advance (world img) b27 t = some (31,u) := by
    simp [b27,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,Store.set,t,u]
  have ready : Ready u (d+1) off ch cs :=
    (r.setAux (i := 34) (by decide)).setDepth
  exact Returns.back (c := b26) rfl (by decide) h26
    (Returns.back (c := b27) rfl (by decide) h27
      (class_finish (c := b31) rfl (by decide) rfl (cont _ (endClass_inv ready))))

theorem decrement_flow {img : Array String} {s : Store} {d off : Nat} {ch : Char} {cs : List Char}
    {P : Store → Prop} (r : Ready s d off ch cs)
    (cont : ∀ t, Inv t ⟨.outside,ch == '\\',d-1⟩ (off+ch.utf8Size) cs →
      Returns (world img) code 3 t P) :
    Returns (world img) code 29 s P := by
  let t := (s.set 37 (.nat d)).set 36 (.nat (d-1))
  let u := t.set 4 (.nat (d-1))
  have h29 : advance (world img) b29 s = some (30,t) := by
    simp [b29,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,world,call,Store.set,r.2.1,t]
  have h30 : advance (world img) b30 t = some (31,u) := by
    simp [b30,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,t,u]
  have ready : Ready u (d-1) off ch cs :=
    ((r.setAux (i := 37) (by decide)).setAux (i := 36) (by decide)).setDepth
  exact Returns.back (c := b29) rfl (by decide) h29
    (Returns.back (c := b30) rfl (by decide) h30
      (class_finish (c := b31) rfl (by decide) rfl (cont _ (endClass_inv ready))))

theorem outside_flow {img : Array String} {s : Store} {d off : Nat} {ch : Char} {cs : List Char}
    {P : Store → Prop} (r : Ready s d off ch cs) (bound : d ≤ 128)
    (refuse : ∀ t, Ready t d off ch cs → d = 128 → ch = '(' → Returns (world img) code 17 t P)
    (cont : ¬ (d = 128 ∧ ch = '(') → ∀ t, Inv t (step ⟨.outside,false,d⟩ ch) (off+ch.utf8Size) cs →
      Returns (world img) code 3 t P) :
    Returns (world img) code 13 s P := by
  let t := s.set 16 (.bool (ch == '['))
  have ready : Ready t d off ch cs := r.setAux (by decide)
  by_cases bracket : ch = '['
  · have h13 : advance (world img) b13 s = some (14,t) := by
      simp [b13,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
        End.next,truth,Store.set,binaryValue,compareUnsigned,binary,r.1,t,bracket]
    refine Returns.back (c := b13) rfl (by decide) h13 ?_
    exact class_finish (c := b14) rfl (by decide) rfl (cont (by simp [bracket]) _
      (by simpa [step,bracket] using (endClass_inv (p := .opened) ready)))
  · have ne : (ch == '[') = false := beq_eq_false_iff_ne.mpr bracket
    have h13 : advance (world img) b13 s = some (15,t) := by
      simp [b13,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
        End.next,truth,Store.set,binaryValue,compareUnsigned,binary,r.1,t,charEq,ne]
    refine Returns.back (c := b13) rfl (by decide) h13 ?_
    let u := t.set 17 (.bool (ch == '('))
    have ru : Ready u d off ch cs := ready.setAux (by decide)
    by_cases paren : ch = '('
    · have h15 : advance (world img) b15 t = some (16,u) := by
        simp [b15,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
          End.next,truth,Store.set,binaryValue,compareUnsigned,binary,ready.1,u,paren]
      refine Returns.back (c := b15) rfl (by decide) h15 ?_
      let v := (u.set 19 (.nat d)).set 18 (.bool (d == 128))
      have rv : Ready v d off ch cs := (ru.setAux (i := 19) (by decide)).setAux (i := 18) (by decide)
      by_cases maxed : d = 128
      · have h16 : advance (world img) b16 u = some (17,v) := by
          simp [b16,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
            End.next,truth,Store.set,binaryValue,binary,world,constants,ru.2.1,v,maxed]
        exact Returns.back (c := b16) rfl (by decide) h16 (refuse v rv maxed paren)
      · have dn : (d == 128) = false := beq_eq_false_iff_ne.mpr maxed
        have h16 : advance (world img) b16 u = some (26,v) := by
          simp [b16,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
            End.next,truth,Store.set,binaryValue,binary,world,constants,ru.2.1,v,dn]
        refine Returns.back (c := b16) rfl (by decide) h16 ?_
        exact increment_flow rv (by omega) (fun x hx => cont (by simp [maxed]) x (by simpa [step,bracket,paren] using hx))
    · have pn : (ch == '(') = false := beq_eq_false_iff_ne.mpr paren
      have h15 : advance (world img) b15 t = some (28,u) := by
        simp [b15,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
          End.next,truth,Store.set,binaryValue,compareUnsigned,binary,ready.1,u,charEq,pn]
      refine Returns.back (c := b15) rfl (by decide) h15 ?_
      let v := u.set 35 (.bool (ch == ')'))
      have rv : Ready v d off ch cs := ru.setAux (by decide)
      by_cases close : ch = ')'
      · have h28 : advance (world img) b28 u = some (29,v) := by
          simp [b28,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
            End.next,truth,Store.set,binaryValue,compareUnsigned,binary,ru.1,v,close]
        refine Returns.back (c := b28) rfl (by decide) h28 ?_
        exact decrement_flow rv (fun x hx => cont (by simp [paren]) x (by simpa [step,bracket,paren,close] using hx))
      · have cn : (ch == ')') = false := beq_eq_false_iff_ne.mpr close
        have h28 : advance (world img) b28 u = some (31,v) := by
          simp [b28,advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
            End.next,truth,Store.set,binaryValue,compareUnsigned,binary,ru.1,v,charEq,cn]
        refine Returns.back (c := b28) rfl (by decide) h28 ?_
        exact class_finish (c := b31) rfl (by decide) rfl
          (cont (by simp [paren]) _ (by simpa [step,bracket,paren,close] using (endClass_inv (p := .outside) rv)))

end RegexRel.OneReader.GroupDepth
