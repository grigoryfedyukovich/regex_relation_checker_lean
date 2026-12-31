import RegexRel.OneReader.ParserAtomNextGroupCode

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
open Lean Elab Tactic
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

abbrev AltCall := Val → Option (Val × Val)
def groupPrefixMessage := "lookaround, inline flags, and non-capturing group prefixes are not supported"
def groupPrefixHint := "use a plain capturing group; capture identity has no semantic effect"
def closeMessage (c : Char) : String := "expected ')', found " ++ MatchCLI.showChar c
def closeTemplate : String := "b\"\\x14expected \\')\\', found \\xc0\\x00"

def groupService (img : Array String) (alt : AltCall) : Call := fun name args s =>
  match name,args with
  | "Parser::<'_>::peek",[r] => do return (←invokePeek img (←readRef s r),s)
  | "Parser::<'_>::parse_alt",[r] => transfer s r alt
  | "<Result<Expr, FrontendError> as Try>::branch",[v] => (tryBranch v).map (·,s)
  | "std::option::Option::<(usize, char)>::expect",[.node "Some" [v],.str "checked above"] => some (v,s)
  | "core::str::<impl str>::len",[.str input] => some (.nat input.utf8ByteSize,s)
  | "Arguments::<'_>::new::<23, 1>",[.str bytes,r] => do
      guard (bytes == closeTemplate)
      let .node "[]" [.node "debug" [.char c]] ← readRef s r | none
      return (.node "FmtArgs" [.str (closeMessage c)],s)
  | "FrontendError::unsupported::<&str>",[.str msg,sp] => (FrontendErrors.unsupported img msg sp).map (·,s)
  | "FrontendError::with_hint::<&str>",[e,.str hint] => do
      let (v,_) ← FrontendErrors.withHint img e hint
      return (v,s)
  | "@drop",[r,v] => retire s r v
  | _,_ => none

/-- All leaf services remain literally the existing capture-checked world;
the only outgoing recursive service is parse_alt. Explicit group Expr
destruction is handled by the audited drop service. -/
def groupWorld (img : Array String) (clipFuel classFuel : Nat) (alt : AltCall) : World :=
  { leafWorld img clipFuel classFuel with
    call := fun name args s => (leafWorld img clipFuel classFuel).call name args s <|>
      groupService img alt name args s }

def groupCheck (img : Array String) : Bool :=
  readyCheck img && FrontendErrors.unsupportedCheck img && FrontendErrors.hintCheck img

structure GroupReady (img : Array String) : Prop where
  base : LeafReady img
  unsupported : FrontendErrors.unsupportedCheck img = true
  hint : FrontendErrors.hintCheck img = true

theorem groupReadyOfCheck {img} (g : groupCheck img = true) : GroupReady img := by
  simp only [groupCheck,Bool.and_eq_true] at g
  exact ⟨ready_of_check g.1.1,g.1.2,g.2⟩

def runAtomWithAlt (img : Array String) (clipFuel classFuel fuel : Nat) (alt : AltCall)
    (owner cfg : Val) : Option (Val × Val) :=
  if !groupCheck img then none else
    (run (groupWorld img clipFuel classFuel alt) code56131 fuel 0 (leafFrame owner cfg)).map
      (fun t => (t 0,t ownerSlot))

macro "group_step " n:num "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let at_ := mkIdent (Name.mkSimple ("leafAt" ++ toString n.getNat))
  let bb := mkIdent (Name.mkSimple ("leafBB" ++ toString n.getNat))
  let lmm ← `(Lean.Parser.Tactic.simpLemma| $bb:ident)
  `(tactic| refine Returns.back $at_ (by decide) (by
    simp [advance,$lmm,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
          End.next,dropArgs,finishDrop,truth,binaryValue,compareUnsigned,binary,unaryValue,
          transfer,readRef,putRef,tags,tryBranch,residual,retire,opt,ok,err,
          parserRef,ownerSlot,configSlot,dropSlot,ParserGroupCode.charCast,groupWorld,groupService,leafWorld,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_)

theorem groupPrefix {img : Array String} (g : GroupReady img) (clipFuel classFuel : Nat) (alt : AltCall)
    (input : String) (pos : Nat) (cfg : Val) (e : Entry)
    (read : peek input pos = some e) (len : (charIndices input).length < 2^64)
    (fits : pos < 2^64) (spanFits : e.offset+e.character.utf8Size < 2^64) (P : Store → Prop)
    (tail : ∀ t, LeafPending t input (pos+1) cfg e → t dropSlot = dropLogStart →
      Returns (groupWorld img clipFuel classFuel alt) code56131 8 t P) :
    Returns (groupWorld img clipFuel classFuel alt) code56131 0 (leafFrame (ownerValue input pos) cfg) P := by
  have bp : invokeBump img (ownerValue input pos) = some (opt (some (Cursor.entry e)),ownerValue input (pos+1)) := by
    simpa [bump,read,Cursor.result,opt] using bumpAt g.base.cursor input pos len fits
  group_step 0 [leafFrame,bp]
  group_step 1 [leafFrame,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded]
  group_step 2 []
  group_step 3 []
  group_step 5 [Cursor.entry]
  group_step 7 [add_exact _ _ spanFits]
  apply tail
  · constructor <;> simp [leafFrame,ownerSlot,configSlot,parserRef,ownerValue,Cursor.parser,LinkedBodies.ParserState.encoded]
  · simp [leafFrame,Store.set,dropSlot]

theorem groupDispatch {img : Array String} (clipFuel classFuel : Nat) (alt : AltCall)
    (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry)
    (pending : LeafPending s input pos cfg e) (logged : s dropSlot = dropLogStart) (P : Store → Prop)
    (tail : ∀ t, LeafState t input pos cfg e → t dropSlot = dropLogStart →
      Returns (groupWorld img clipFuel classFuel alt) code56131 (leafTarget e.character) t P) :
    Returns (groupWorld img clipFuel classFuel alt) code56131 8 s P := by
  change s 190 = _ at logged
  refine Returns.back leafAt8 (by decide) ?_ (tail _ (dispatchState s input pos cfg e pending) (by simp [afterDispatch,Store.set,dropSlot,logged]))
  exact dispatchAdvance (img:=img) clipFuel classFuel s input pos cfg e pending

end RegexRel.OneReader.ParserAtomLeaves
