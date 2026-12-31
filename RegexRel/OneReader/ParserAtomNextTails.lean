import RegexRel.OneReader.ParserAtomLeavesDelegation

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem literalCall_exact {img : Array String} (g : LeafReady img) (s : Store)
    (input : String) (pos : Nat) (mode : Alphabet) (fields : List Val)
    (e : Entry) (own : s ownerSlot = ownerValue input pos)
    (cfg : s configSlot = cfgValue mode fields) :
    literalCall img s parserRef e.character (span e.offset (e.offset+e.character.utf8Size)) =
      some (EscapeLiteral.literalOutput mode e.character e.offset (e.offset+e.character.utf8Size)) := by
  simp only [literalCall,readRef,parserRef,own,sub,cfg,ownerValue,Cursor.parser,
    LinkedBodies.ParserState.encoded,cfgValue]
  exact EscapeLiteral.literal_exact g.literal mode _ _ _ _ _ _ _ _

theorem literalTail {img : Array String} (g : LeafReady img) (clipFuel classFuel : Nat)
    (s : Store) (input : String) (pos : Nat) (mode : Alphabet) (fields : List Val) (e : Entry)
    (held : LeafState s input pos (cfgValue mode fields) e) :
    Returns (leafWorld img clipFuel classFuel) code56131 9 s
      (leafPost (EscapeLiteral.literalOutput mode e.character e.offset (e.offset+e.character.utf8Size))
        (ownerValue input pos)) := by
  obtain ⟨self,owner,config,start,ch,stop⟩ := held
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 1 = .ref 180 [] at self
  leaf_step 9 [self,start,stop,span_exact g.span]
  have lcall := literalCall_exact g
    ((s.set 86 (.ref 180 [])).set 87 (span e.offset (e.offset+e.character.utf8Size)))
      input pos mode fields e (by simp [ownerSlot,Store.set,owner])
      (by simp [configSlot,Store.set,config])
  change literalCall img ((s.set 86 (.ref 180 [])).set 87 (span e.offset (e.offset+e.character.utf8Size)))
    (.ref 180 []) e.character (span e.offset (e.offset+e.character.utf8Size)) = _ at lcall
  leaf_step 69 [ch,lcall]
  finish_leaf [Store.set,owner]

theorem syntaxLeaf_exact {img : Array String} (g : LeafReady img) (msg : String) (lo hi : Nat) :
    FrontendErrors.syntaxError img msg (span lo hi) =
      some (FrontendErrors.error (.node "Syntax" []) msg lo hi FrontendErrors.absent) :=
  FrontendErrors.syntax_exact g.newErr g.syntaxErr msg lo hi

theorem closingTail {img : Array String} (g : LeafReady img) (clipFuel classFuel : Nat)
    (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry)
    (held : LeafState s input pos cfg e) :
    Returns (leafWorld img clipFuel classFuel) code56131 10 s
      (leafPost (err (FrontendErrors.error (.node "Syntax" []) "unmatched ')'" e.offset
        (e.offset+e.character.utf8Size) FrontendErrors.absent)) (ownerValue input pos)) := by
  obtain ⟨self,owner,config,start,ch,stop⟩ := held
  change s 180 = _ at owner
  leaf_step 10 [start,stop,span_exact g.span]
  leaf_step 67 [syntaxLeaf_exact g]
  leaf_step 68 []
  finish_leaf [err,Store.set,owner]

theorem anchorEndTail {img : Array String} (g : LeafReady img) (clipFuel classFuel : Nat)
    (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry)
    (held : LeafState s input pos cfg e) :
    Returns (leafWorld img clipFuel classFuel) code56131 12 s
      (leafPost (ok (expr (.node "AnchorEnd" []) e.offset (e.offset+e.character.utf8Size)))
        (ownerValue input pos)) := by
  obtain ⟨self,owner,config,start,ch,stop⟩ := held
  change s 180 = _ at owner
  leaf_step 12 [start,stop,span_exact g.span]
  leaf_step 59 [expr_exact g.expression]
  leaf_step 60 []
  finish_leaf [expr,ok,Store.set,owner]

theorem anchorStartTail {img : Array String} (g : LeafReady img) (clipFuel classFuel : Nat)
    (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry)
    (held : LeafState s input pos cfg e) :
    Returns (leafWorld img clipFuel classFuel) code56131 13 s
      (leafPost (ok (expr (.node "AnchorStart" []) e.offset (e.offset+e.character.utf8Size)))
        (ownerValue input pos)) := by
  obtain ⟨self,owner,config,start,ch,stop⟩ := held
  change s 180 = _ at owner
  leaf_step 13 [start,stop,span_exact g.span]
  leaf_step 57 [expr_exact g.expression]
  leaf_step 58 []
  finish_leaf [expr,ok,Store.set,owner]

end RegexRel.OneReader.ParserAtomLeaves
