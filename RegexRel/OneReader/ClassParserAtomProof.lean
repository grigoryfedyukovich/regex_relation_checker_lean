import RegexRel.OneReader.ClassParserAtomWorld

/-! Symbolic path proofs for the class atom's complete control-flow body.
No fixture strings or fixed positions are used. The child call results in
the local composition lemmas are precise per-call obligations, not assumed
outer results. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open Lean Elab Tactic
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def ReturnsIn (w : World) (g : List Code) (fuel pc : Nat) (s : Store) (P : Store → Prop) : Prop :=
  ∃ t, P t ∧ run w g fuel pc s = some t

theorem ReturnsIn.back {w g pc fuel s next t P} {c : Code}
    (at_ : g[pc]? = some c) (live : c.last ≠ .ret)
    (moved : advance w c s = some (next,t))
    (rest : ReturnsIn w g fuel next t P) :
    ReturnsIn w g (fuel+1) pc s P := by
  obtain ⟨u,post,ran⟩ := rest
  exact ⟨u,post,(runStep at_ live moved).trans ran⟩

@[simp] theorem setSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by
  simp [Store.set]
@[simp] theorem setOther (s : Store) (n k : Nat) (v : Val) (different : k ≠ n) : s.set n v k = s k := by
  simp [Store.set,different]

/-- One exact compiled block; only the child-call facts needed by that
block are supplied. Store lookup is local (no large nested if trees). -/
macro "atom_step " n:num "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let at_ := mkIdent (Name.mkSimple ("atomAt" ++ toString n.getNat))
  let bb := mkIdent (Name.mkSimple ("atomBB" ++ toString n.getNat))
  let lmm ← `(Lean.Parser.Tactic.simpLemma| $bb:ident)
  `(tactic| refine ReturnsIn.back $at_ (by decide) (by
    simp [advance,$lmm,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
          End.next,dropArgs,finishDrop,truth,binaryValue,compareUnsigned,binary,unaryValue,
          transfer,readRef,putRef,tags,tryBranch,residual,retire,opt,ok,err,
          parserRef,ownerSlot,configSlot,dropSlot,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_)

def atomPost (out owner log : Val) (s : Store) : Prop :=
  s 0 = out ∧ s ownerSlot = owner ∧ s dropSlot = log

theorem audit_of_returns {img : Array String} {d : AtomDeps} {owner cfg out final log : Val}
    {start : Nat} {seen : Bool} (checked : atomCheck img = true)
    (path : ReturnsIn (atomWorld img d) atomCode 34 0 (atomFrame owner cfg start seen) (atomPost out final log)) :
    runAtomAudit img d owner cfg start seen = some (out,final,log) := by
  obtain ⟨t,⟨answer,p,z⟩,ran⟩ := path
  simp [runAtomAudit,checked,ran,answer,p,z]

theorem atomEof {img : Array String} (d : AtomDeps) (checked : atomCheck img = true)
    (cursorOk : LinkedBodies.check img = true) (input : String) (pos start : Nat)
    (cfg reason : Val) (seen : Bool) (read : peek input pos = none)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64)
    (eof : d.eof input start = some reason) :
    runAtomAudit img d (ownerValue input pos) cfg start seen =
      some (err reason,ownerValue input pos,dropLogStart) := by
  apply audit_of_returns checked
  have bp : invokeBump img (ownerValue input pos) = some (opt none,ownerValue input pos) := by
    rw [ownerValue,bump_exact cursorOk input pos configRef len fits]
    simp [bump,read,ownerValue,Cursor.result,opt]
  atom_step 0 [atomFrame,bp]
  atom_step 1 [atomFrame,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded,eof]
  atom_step 2 []
  atom_step 3 []
  atom_step 6 []
  refine ⟨_,?_,rfl⟩
  simp [atomPost,atomFrame,ownerSlot,dropSlot,err,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded]

def atomPrefixStore (input : String) (pos start : Nat) (cfg : Val) (seen : Bool) (e : Entry) : Store :=
  let item := Cursor.entry e
  let v := (atomFrame (ownerValue input pos) cfg start seen).set ownerSlot (ownerValue input (pos+1))
  let v := v.set 8 (opt (some item))
  let v := ((v.set 10 (.ref 2 [])).set 45 (.str input)).set 9
    (.node "{closure@src/parser.rs:504:50: 504:52}" [.ref 2 [],.str input])
  let v := (v.set 7 (ok item)).set 6 (.node "Continue" [item])
  let v := (((v.set 11 (.nat 0)).set 13 item).set 4 (.nat e.offset)).set 5 (.char e.character)
  let v := v.set 16 (.nat e.character.utf8Size)
  let v := v.set 17 (.node "" [.nat (e.offset+e.character.utf8Size),.bool false])
  (v.set 15 (.nat (e.offset+e.character.utf8Size))).set 14 (span e.offset (e.offset+e.character.utf8Size))

theorem atomPrefix {img : Array String} (d : AtomDeps) (cursorOk : LinkedBodies.check img = true)
    (spanOk : Leaves.Id.spanNew.capture.check img = true) (input : String) (pos start : Nat)
    (cfg : Val) (seen : Bool) (e : Entry) (read : peek input pos = some e)
    (len : (charIndices input).length < 2^64) (posFits : pos < 2^64)
    (spanFits : e.offset+e.character.utf8Size < 2^64) (P : Store → Prop)
    (tail : ReturnsIn (atomWorld img d) atomCode 27 9 (atomPrefixStore input pos start cfg seen e) P) :
    ReturnsIn (atomWorld img d) atomCode 34 0 (atomFrame (ownerValue input pos) cfg start seen) P := by
  have bp : invokeBump img (ownerValue input pos) =
      some (opt (some (Cursor.entry e)),ownerValue input (pos+1)) := by
    rw [ownerValue,bump_exact cursorOk input pos configRef len posFits]
    simp [bump,read,ownerValue,Cursor.result,opt]
  have sp := span_exact spanOk e.offset (e.offset+e.character.utf8Size)
  atom_step 0 [atomFrame,bp]
  atom_step 1 [atomFrame,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded]
  atom_step 2 []
  atom_step 3 []
  atom_step 5 [Cursor.entry]
  atom_step 7 [add_exact _ _ spanFits]
  atom_step 8 [sp]
  exact tail

theorem charNatNe {a b : Char} (different : a ≠ b) : (a.toNat == b.toNat) = false :=
  beq_eq_false_iff_ne.mpr (fun h => different (Char.toNat_inj.mp h))

theorem atomLeadingClose {img : Array String} (d : AtomDeps) (checked : atomCheck img = true)
    (cursorOk : LinkedBodies.check img = true) (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (input : String) (pos start off : Nat) (cfg out : Val)
    (read : peek input pos = some ⟨off,']'⟩)
    (len : (charIndices input).length < 2^64) (posFits : pos < 2^64) (spanFits : off+1 < 2^64)
    (made : d.classLiteral ']' (span off (off+1)) = some out) :
    runAtomAudit img d (ownerValue input pos) cfg start false =
      some (ok out,ownerValue input (pos+1),dropLogStart) := by
  apply audit_of_returns checked
  refine atomPrefix d cursorOk spanOk input pos start cfg false ⟨off,']'⟩ read len posFits spanFits _ ?_
  atom_step 9 [atomPrefixStore,atomFrame]
  atom_step 10 [atomPrefixStore,atomFrame]
  have width : ']'.utf8Size = 1 := rfl
  atom_step 11 [atomPrefixStore,atomFrame,made,width]
  atom_step 12 []
  refine ⟨_,?_,rfl⟩
  simp [atomPost,atomPrefixStore,atomFrame,ownerSlot,dropSlot,ok]

end RegexRel.OneReader.ClassParser
