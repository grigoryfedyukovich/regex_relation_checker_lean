import RegexRel.OneReader.ClassParserAtomProof

/-! All ordinary and escaped atom tail paths, including rejected child
results and drop auditing. The result of a child's call is used exactly
where the compiled body reads it. -/
namespace RegexRel.OneReader.ClassParser
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def atomReady (s : Store) (owner : Val) (c : Char) (sp : Val) : Prop :=
  s 1 = parserRef ∧ s ownerSlot = owner ∧ s 5 = .char c ∧ s 14 = sp ∧ s dropSlot = dropLogStart

def dropOne (r v : Val) : Val := .node "DropLog" [.node "Drop" [r,v]]

theorem rawTailOk (img : Array String) (d : AtomDeps) (s : Store) (fuel : Nat)
    (owner : Val) (c : Char) (sp kind childSpan out : Val) (ready : atomReady s owner c sp)
    (literal : d.literal owner c sp = some (ok (.node "Expr" [kind,childSpan])))
    (made : d.classLiteral c sp = some out) :
    ReturnsIn (atomWorld img d) atomCode (fuel+7) 15 s
      (atomPost (ok out) owner (dropOne (.ref 37 []) (.node "Expr" [kind,childSpan]))) := by
  obtain ⟨self,held,ch,spanHeld,log⟩ := ready
  change s 1 = .ref 180 [] at self
  change s 180 = owner at held
  change s 190 = dropLogStart at log
  atom_step 15 [self,held,ch,spanHeld,log,literal,made]
  atom_step 25 [self,held,ch,spanHeld,log,literal,made]
  atom_step 26 [self,held,ch,spanHeld,log,literal,made]
  atom_step 27 [self,held,ch,spanHeld,log,literal,made,dropLogStart]
  atom_step 29 [self,held,ch,spanHeld,log,literal,made]
  atom_step 30 [self,held,ch,spanHeld,log,literal,made]
  refine ⟨_,?_,rfl⟩
  simp [atomPost,ownerSlot,dropSlot,held,log,ok,dropOne]

theorem rawTailErr (img : Array String) (d : AtomDeps) (s : Store) (fuel : Nat)
    (owner : Val) (c : Char) (sp reason : Val) (ready : atomReady s owner c sp)
    (literal : d.literal owner c sp = some (err reason)) :
    ReturnsIn (atomWorld img d) atomCode (fuel+5) 15 s (atomPost (err reason) owner dropLogStart) := by
  obtain ⟨self,held,ch,spanHeld,log⟩ := ready
  change s 1 = .ref 180 [] at self
  change s 180 = owner at held
  change s 190 = dropLogStart at log
  atom_step 15 [self,held,ch,spanHeld,log,literal]
  atom_step 25 [self,held,ch,spanHeld,log,literal]
  atom_step 26 [self,held,ch,spanHeld,log,literal]
  atom_step 28 [self,held,ch,spanHeld,log,literal]
  refine ⟨_,?_,rfl⟩
  simp [atomPost,ownerSlot,dropSlot,held,log,err]

theorem escapeTailErr (img : Array String) (d : AtomDeps) (s : Store) (fuel : Nat)
    (owner next reason : Val) (c : Char) (sp : Val) (ready : atomReady s owner c sp)
    (escaped : d.escape owner = some (err reason,next)) :
    ReturnsIn (atomWorld img d) atomCode (fuel+5) 14 s (atomPost (err reason) next dropLogStart) := by
  obtain ⟨self,held,ch,spanHeld,log⟩ := ready
  change s 1 = .ref 180 [] at self
  change s 180 = owner at held
  change s 190 = dropLogStart at log
  atom_step 14 [self,held,ch,spanHeld,log,escaped]
  atom_step 16 [self,held,ch,spanHeld,log,escaped]
  atom_step 17 [self,held,ch,spanHeld,log,escaped]
  atom_step 19 [self,held,ch,spanHeld,log,escaped]
  refine ⟨_,?_,rfl⟩
  simp [atomPost,ownerSlot,dropSlot,held,log,err]

theorem escapeTailSet (img : Array String) (d : AtomDeps) (s : Store) (fuel : Nat)
    (owner next set childSpan : Val) (c : Char) (sp : Val) (ready : atomReady s owner c sp)
    (escaped : d.escape owner = some (ok (.node "Expr" [.node "CharSet" [set],childSpan]),next)) :
    ReturnsIn (atomWorld img d) atomCode (fuel+7) 14 s
      (atomPost (ok (atomValue set (opt none) childSpan)) next dropLogStart) := by
  obtain ⟨self,held,ch,spanHeld,log⟩ := ready
  change s 1 = .ref 180 [] at self
  change s 180 = owner at held
  change s 190 = dropLogStart at log
  atom_step 14 [self,held,ch,spanHeld,log,escaped]
  atom_step 16 [self,held,ch,spanHeld,log,escaped]
  atom_step 17 [self,held,ch,spanHeld,log,escaped]
  atom_step 18 [self,held,ch,spanHeld,log,escaped]
  atom_step 21 [self,held,ch,spanHeld,log,escaped]
  atom_step 31 [self,held,ch,spanHeld,log,escaped]
  refine ⟨_,?_,rfl⟩
  simp [atomPost,ownerSlot,dropSlot,held,log,atomValue,opt,ok]

theorem escapeTailLiteral (img : Array String) (d : AtomDeps) (s : Store) (fuel : Nat)
    (owner next childSpan out : Val) (c escapedChar : Char) (sp : Val) (ready : atomReady s owner c sp)
    (escaped : d.escape owner = some (ok (.node "Expr" [.node "Literal" [.char escapedChar],childSpan]),next))
    (made : d.classLiteral escapedChar childSpan = some out) :
    ReturnsIn (atomWorld img d) atomCode (fuel+9) 14 s
      (atomPost (ok out) next (dropOne (.ref 21 [0]) (.node "Literal" [.char escapedChar]))) := by
  obtain ⟨self,held,ch,spanHeld,log⟩ := ready
  change s 1 = .ref 180 [] at self
  change s 180 = owner at held
  change s 190 = dropLogStart at log
  atom_step 14 [self,held,ch,spanHeld,log,escaped,made]
  atom_step 16 [self,held,ch,spanHeld,log,escaped,made]
  atom_step 17 [self,held,ch,spanHeld,log,escaped,made]
  atom_step 18 [self,held,ch,spanHeld,log,escaped,made]
  atom_step 22 [self,held,ch,spanHeld,log,escaped,made]
  atom_step 23 [self,held,ch,spanHeld,log,escaped,made]
  atom_step 31 [self,held,ch,spanHeld,log,escaped,made]
  atom_step 33 [self,held,ch,spanHeld,log,escaped,made,dropLogStart]
  refine ⟨_,?_,rfl⟩
  simp [atomPost,ownerSlot,dropSlot,held,log,ok,dropOne]

end RegexRel.OneReader.ClassParser
