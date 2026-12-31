import RegexRel.OneReader.ParserAtomLeavesDelegation

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem dotTail {img : Array String} (g : LeafReady img) (clipFuel classFuel : Nat)
    (s : Store) (input : String) (pos : Nat) (mode : Alphabet)
    (a b c : Val) (newline : Bool) (rest : List Val) (e : Entry)
    (held : LeafState s input pos (leafCfg mode a b c newline rest) e) :
    Returns (leafWorld img clipFuel classFuel) code56131 15 s
      (leafPost (ok (expr (.node "CharSet" [EscapeLiteral.Adjacent.anyOut mode newline])
        e.offset (e.offset+e.character.utf8Size))) (ownerValue input pos)) := by
  obtain ⟨self,owner,config,start,ch,stop⟩ := held
  change s 180 = _ at owner
  change s 181 = _ at config
  change s 1 = .ref 180 [] at self
  leaf_step 15 [self,owner,config,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded,
    configRef,configSlot,leafCfg,cfgValue,anyCall_exact g.any]
  leaf_step 54 [start,stop,span_exact g.span]
  leaf_step 55 [expr_exact g.expression]
  leaf_step 56 []
  finish_leaf [expr,ok,owner,Store.set]

theorem quantifierTail {img : Array String} (g : LeafReady img) (clipFuel classFuel : Nat)
    (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry)
    (held : LeafState s input pos cfg e) :
    Returns (leafWorld img clipFuel classFuel) code56131 11 s
      (leafPost (err (FrontendErrors.error (.node "Syntax" []) (quantifierMessage e.character) e.offset
        (e.offset+e.character.utf8Size) FrontendErrors.absent)) (ownerValue input pos)) := by
  obtain ⟨self,owner,config,start,ch,stop⟩ := held
  change s 180 = _ at owner
  leaf_step 11 [ch]
  leaf_step 61 [qTemplate]
  leaf_step 62 []
  leaf_step 63 []
  leaf_step 64 [start,stop,span_exact g.span]
  have syn : FrontendErrors.syntaxError img (quantifierMessage e.character)
      (span e.offset (e.offset+e.character.utf8Size)) =
        some (FrontendErrors.error (.node "Syntax" []) (quantifierMessage e.character) e.offset
          (e.offset+e.character.utf8Size) FrontendErrors.absent) :=
    FrontendErrors.syntax_exact g.newErr g.syntaxErr _ _ _
  leaf_step 65 [syn]
  leaf_step 66 []
  finish_leaf [err,owner,Store.set]

end RegexRel.OneReader.ParserAtomLeaves
