import RegexRel.OneReader.EscapeLiteralEscapeWorld
import RegexRel.OneReader.EscapeLiteralFacts

namespace RegexRel.OneReader.EscapeLiteral
open EscapeLiteralCode
open RustParserStream
open RustCharsetNormalize (Bounded)
open RustCharsetPrimitives (u32Max)
open Decimal (blank readRef bound errVal okVal syntaxValue)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

structure EscapeReady (img : Array String) : Prop where
  code : escapeCheck img = true
  literal : literalGate img = true
  cursor : LinkedBodies.check img = true
  offset : Leaves.Id.escapeOffset.capture.check img = true
  digits : asciiDigitsCheck img = true
  range : fromIntervalCheck img = true
  word : asciiWordCheck img = true
  space : asciiSpaceCheck img = true
  interval : intervalNewCheck img = true
  norm : AlphabetUniverse.check img = true
  comp : CharsetViews.check .complement img = true
  span : Leaves.Id.spanNew.capture.check img = true
  expr : Leaves.Id.exprNew.capture.check img = true
  newError : FrontendErrors.newCheck img = true
  syntaxOk : FrontendErrors.syntaxCheck img = true
  unsupported : FrontendErrors.unsupportedCheck img = true
  hint : FrontendErrors.hintCheck img = true

theorem escapeReady {img} (gate : escapeGate img = true) : EscapeReady img := by
  simp only [escapeGate,shorthandGate,Bool.and_eq_true] at gate
  obtain ⟨⟨⟨⟨code,literal⟩,cursor⟩,offset⟩,⟨⟨⟨⟨⟨⟨digits,range⟩,word⟩,space⟩,interval⟩,norm⟩,comp⟩⟩ := gate
  have lit := literal
  simp only [literalGate,errorCheck,Decimal.errorsCheck,Bool.and_eq_true] at lit
  obtain ⟨⟨⟨⟨_,_⟩,⟨⟨⟨⟨newOk,synOk⟩,hintOk⟩,span⟩,unsupOk⟩⟩,expr⟩,_⟩ := lit
  exact ⟨code,literal,cursor,offset,digits,range,word,space,interval,norm,comp,span,expr,newOk,synOk,unsupOk,hintOk⟩

theorem escapeMessage_model (c : Char) : escapeMessage c = MatchCLI.unsupportedEscape c := rfl

theorem escapeConst (img : Array String) :
    (escapeWorld img).const "ZeroSized: {closure@src/parser.rs:359:18: 359:31}" =
      some (.node "ZeroSized" []) := rfl

theorem spanEscape {img} (ok : EscapeReady img) (s : Store) (lo hi : Nat) :
    (escapeWorld img).call "Span::new" [.nat lo,.nat hi] s = some (FrontendErrors.span lo hi,s) :=
  spanService_exact ok.span s lo hi

theorem exprEscape {img} (ok : EscapeReady img) (s : Store) (kind sp : Val) :
    (escapeWorld img).call "Expr::new" [kind,sp] s = some (.node "Expr" [kind,sp],s) :=
  exprCall_exact ok.expr s kind sp

theorem strLenEscape (img : Array String) (s : Store) (input : String) :
    (escapeWorld img).call "core::str::<impl str>::len" [.str input] s =
      some (.nat input.utf8ByteSize,s) := rfl

theorem charLenEscape (img : Array String) (s : Store) (c : Char) :
    (escapeWorld img).call "char::methods::<impl char>::len_utf8" [.char c] s =
      some (.nat c.utf8Size,s) := rfl

theorem syntaxEscape {img} (ok : EscapeReady img) (s : Store) (msg : String) (lo hi : Nat) :
    (escapeWorld img).call "FrontendError::syntax::<&str>" [.str msg,FrontendErrors.span lo hi] s =
      some (syntaxValue msg lo hi,s) := syntaxCall_exact ok.newError ok.syntaxOk s msg lo hi

theorem unsupportedEscape {img} (ok : EscapeReady img) (s : Store) (msg : String) (lo hi : Nat) :
    (escapeWorld img).call "FrontendError::unsupported::<&str>" [.str msg,FrontendErrors.span lo hi] s =
      some (FrontendErrors.error (.node "Unsupported" []) msg lo hi FrontendErrors.absent,s) :=
  unsupportedCall_exact ok.newError ok.unsupported s msg lo hi

theorem unsupportedStringEscape {img} (ok : EscapeReady img) (s : Store) (msg : String) (lo hi : Nat) :
    (escapeWorld img).call "FrontendError::unsupported::<std::string::String>" [.str msg,FrontendErrors.span lo hi] s =
      some (FrontendErrors.error (.node "Unsupported" []) msg lo hi FrontendErrors.absent,s) :=
  unsupportedStringCall_exact ok.newError ok.unsupported s msg lo hi

theorem hintEscape {img} (ok : EscapeReady img) (s : Store)
    (kind : Val) (msg hint : String) (lo hi : Nat) (old : Val) :
    (escapeWorld img).call "FrontendError::with_hint::<&str>"
      [FrontendErrors.error kind msg lo hi old,.str hint] s =
      some (FrontendErrors.error kind msg lo hi (FrontendErrors.present hint),s) :=
  hintCall_exact ok.hint s kind msg hint lo hi old

theorem displayEscape (img : Array String) (s : Store) (r : Val) :
    (escapeWorld img).call "core::fmt::rt::Argument::<'_>::new_display::<char>" [r] s =
      (do let .char c ← readRef s r | none
          return (.node "display" [.char c],s)) := rfl

theorem argsEscape (img : Array String) (s : Store) (r : Val) :
    (escapeWorld img).call "Arguments::<'_>::new::<29, 1>" [.str escapeFmt,r] s =
      (do let .node "[]" [.node "display" [.char c]] ← readRef s r | none
          return (.node "FmtArgs" [.str (escapeMessage c)],s)) := rfl

theorem formatEscape (img : Array String) (s : Store) (msg : String) :
    (escapeWorld img).call "format" [.node "FmtArgs" [.str msg]] s = some (.str msg,s) := rfl

theorem mustUseEscape (img : Array String) (s : Store) (msg : String) :
    (escapeWorld img).call "must_use::<std::string::String>" [.str msg] s = some (.str msg,s) := rfl

theorem literalEscape {img} (ok : EscapeReady img) (s : Store)
    (r cfg : Val) (mode : Alphabet) (input entries position : Val) (cfgTail : List Val)
    (held : readRef s r = some (.node "Parser" [input,entries,position,cfg]))
    (heldCfg : readRef s cfg = some (.node "Config" (ScalarIntervals.tag mode :: cfgTail)))
    (c : Char) (lo hi : Nat) :
    (escapeWorld img).call "Parser::<'_>::literal_expr" [r,.char c,FrontendErrors.span lo hi] s =
      some (literalOutput mode c lo hi,s) := by
  change (do let v ← literalInternal img s r c (FrontendErrors.span lo hi); some (v,s)) = _
  simp [literalInternal,held,heldCfg,literal_exact ok.literal]

theorem decodeIntervals_exact (xs : List Interval) :
    xs.mapM (decodeInterval ∘ CharSets.interval) = some xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [CharSets.interval,decodeInterval,List.mapM_cons,ih]

theorem decodeCharset_exact (xs : List Interval) :
    decodeCharset (CharSets.charset xs) = some xs := by
  simp [decodeCharset,CharSets.charset,CharSets.vector,decodeIntervals_exact]

theorem decodeMode_exact (mode : Alphabet) : decodeMode (ScalarIntervals.tag mode) = some mode := by
  cases mode <;> rfl

theorem complementEscape {img} (ok : EscapeReady img) (s : Store) (r : Val)
    (xs : List Interval) (mode : Alphabet) (held : readRef s r = some (CharSets.charset xs))
    (bounded : Bounded u32Max xs) :
    (escapeWorld img).call "CharSet::complement" [r,ScalarIntervals.tag mode] s =
      some (CharSets.charset (RustCharsetAlphabet.complement mode xs),s) := by
  change (do let v ← complementService img s r (ScalarIntervals.tag mode); some (v,s)) = _
  simp [complementService,decodeMode_exact,held,decodeCharset_exact,
    CharsetViews.complement_exact img blank xs mode ok.comp bounded]

theorem dropEscape (img : Array String) (s : Store) (base : Nat) (path : List Nat) (xs : List Val) :
    (escapeWorld img).call "@drop" [.ref base path,.node "CharSet" [.node "slice" xs]] s =
      some (.node "()" [],s) := rfl

theorem offsetClosure_exact {img} (ok : EscapeReady img) (s : Store) (r : Val)
    (e : Entry) (held : readRef s r = some (Cursor.entry e)) :
    offsetClosure img s r = some (.nat e.offset) := by
  simp [offsetClosure,held,Cursor.entry,Leaves.runChecked_eq _ _ _ _ ok.offset,Leaves.escapeOffset_exact]

theorem slashMapSome_exact {img} (ok : EscapeReady img) (s : Store) (r : Val)
    (e : Entry) (held : readRef s r = some (Cursor.entry e)) :
    slashMap img s (.node "Some" [r]) = some (.node "Some" [.nat e.offset]) := by
  simp [slashMap,offsetClosure_exact ok s r e held,optionValue]

theorem slashMapCall {img} (s : Store) (v : Val) :
    (escapeWorld img).call slashMapName [v,.node "ZeroSized" []] s =
      (slashMap img s v).map (·,s) := by
  change (do let a ← slashMap img s v; some (a,s)) = _
  cases slashMap img s v <;> rfl

theorem bumpInternal_exact {img} (ok : EscapeReady img) (s : Store)
    (input : String) (pos : Nat) (held : s parserOwner = (Cursor.parser input pos configRef).encoded)
    (len : (charIndices input).length < bound) (fit : pos < bound) :
    bumpInternal img s = some (Cursor.result (bump input pos).1,
      s.set parserOwner (Cursor.parser input (bump input pos).2 configRef).encoded) := by
  have ran := Cursor.bump_linked ok.cursor input pos configRef (blank.set 6 (s parserOwner))
    (by simpa [Store.set] using held) len fit
  simp [bumpInternal,ran,Store.set]

theorem bumpEscape {img} (ok : EscapeReady img) (s : Store)
    (input : String) (pos : Nat) (held : s parserOwner = (Cursor.parser input pos configRef).encoded)
    (len : (charIndices input).length < bound) (fit : pos < bound) :
    (escapeWorld img).call "Parser::<'_>::bump" [parserRef] s =
      some (Cursor.result (bump input pos).1,
        s.set parserOwner (Cursor.parser input (bump input pos).2 configRef).encoded) := by
  change bumpInternal img s = _
  exact bumpInternal_exact ok s input pos held len fit

theorem vectorDerefEscape (img : Array String) (s : Store) (r : Nat) (path : List Nat)
    (items : List Val) (held : readRef s (.ref r path) = some (.node "slice" items)) :
    (escapeWorld img).call "<Vec<(usize, char)> as Deref>::deref" [.ref r path] s = some (.ref r path,s) := by
  simp [escapeWorld,held]

theorem satSubEscape (img : Array String) (s : Store) (a b : Nat) :
    (escapeWorld img).call "core::num::<impl usize>::saturating_sub" [.nat a,.nat b] s = some (.nat (a-b),s) := rfl

theorem getEscape (img : Array String) (s : Store) (r : Nat) (path : List Nat)
    (items : List Val) (i : Nat) (held : readRef s (.ref r path) = some (.node "slice" items)) :
    (escapeWorld img).call "core::slice::<impl [(usize, char)]>::get::<usize>" [.ref r path,.nat i] s =
      some (optionValue (items[i]?.map (fun _ => .ref r (path ++ [i]))),s) := by
  change (do let .node "slice" xs ← readRef s (.ref r path) | none
             some (optionValue (xs[i]?.map (fun _ => .ref r (path ++ [i]))),s)) = _
  rw [held]; rfl

theorem unwrapSomeEscape (img : Array String) (s : Store) (v d : Val) :
    (escapeWorld img).call "std::option::Option::<usize>::unwrap_or" [.node "Some" [v],d] s = some (v,s) := rfl

theorem fixedAdd (x y : Nat) (fit : x+y < bound) :
    wordBinary "AddWithOverflow" 64 x y = some (.node "" [.nat (x+y),.bool false]) := by
  have fit' : x+y < 18446744073709551616 := fit
  have xfit : x < 18446744073709551616 := by omega
  have yfit : y < 18446744073709551616 := by omega
  simp [wordBinary,xfit,yfit,fit',Nat.mod_eq_of_lt fit',not_le.mpr fit']

def retired (t : Store) : Prop :=
  t 25 = .released ∧ t 30 = .released ∧ t 35 = .released

def resultAt (v owner : Val) (t : Store) : Prop :=
  t 0 = v ∧ t parserOwner = owner ∧ retired t

@[simp] theorem escapeSomeTag (img : Array String) : (escapeWorld img).tagNumber "Some" = 1 := rfl
@[simp] theorem escapeNoneTag (img : Array String) : (escapeWorld img).tagNumber "None" = 0 := rfl

end RegexRel.OneReader.EscapeLiteral
