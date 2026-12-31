import RegexRel.OneReader.ParserAtomLeavesWorld
import RegexRel.OneReader.ClassParserClassProof

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
open Lean Elab Tactic
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure LeafReady (img : Array String) : Prop where
  body : leafCheck img = true
  cursor : LinkedBodies.check img = true
  span : Leaves.Id.spanNew.capture.check img = true
  expression : Leaves.Id.exprNew.capture.check img = true
  eof : EscapeLiteralCode.atomEofCheck img = true
  errors : Decimal.errorsCheck img = true
  literal : EscapeLiteral.literalGate img = true
  escape : EscapeLiteral.escapeGate img = true
  any : EscapeLiteral.Adjacent.anyGate img = true
  cls : fullCheck img = true
  newErr : FrontendErrors.newCheck img = true
  syntaxErr : FrontendErrors.syntaxCheck img = true

@[simp] theorem tagsCall (img : Array String) (clipFuel classFuel : Nat) (name : String) :
    (leafWorld img clipFuel classFuel).tagNumber name = tags name := rfl

macro "leaf_step " n:num "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let at_ := mkIdent (Name.mkSimple ("leafAt" ++ toString n.getNat))
  let bb := mkIdent (Name.mkSimple ("leafBB" ++ toString n.getNat))
  let lmm ← `(Lean.Parser.Tactic.simpLemma| $bb:ident)
  `(tactic| refine Returns.back $at_ (by decide) (by
    simp [advance,$lmm,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
          End.next,dropArgs,finishDrop,truth,binaryValue,compareUnsigned,binary,unaryValue,
          transfer,readRef,putRef,tags,tryBranch,residual,retire,opt,ok,err,
          parserRef,ownerSlot,configSlot,dropSlot,ParserGroupCode.charCast,leafWorld,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_)

def leafPost (out owner : Val) (s : Store) : Prop := s 0 = out ∧ s ownerSlot = owner

structure LeafPending (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry) : Prop where
  self : s 1 = parserRef
  owner : s ownerSlot = ownerValue input pos
  config : s configSlot = cfg
  start : s 2 = .nat e.offset
  ch : s 3 = .char e.character
  added : s 13 = .node "" [.nat (e.offset+e.character.utf8Size),.bool false]

structure LeafState (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry) : Prop where
  self : s 1 = parserRef
  owner : s ownerSlot = ownerValue input pos
  config : s configSlot = cfg
  start : s 2 = .nat e.offset
  ch : s 3 = .char e.character
  stop : s 11 = .nat (e.offset+e.character.utf8Size)

end RegexRel.OneReader.ParserAtomLeaves
