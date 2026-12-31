import RegexRel.OneReader.GroupSccCompose
import RegexRel.OneReader.GroupSccCursor
import RegexRel.OneReader.GroupSccConcat
import RegexRel.OneReader.GroupSccAlt
import RegexRel.OneReader.ParserGroupEntry

/-! Unbounded-depth composition in the ordinary balanced-empty-group
fragment of the parser SCC. The predicate is relational on the typed
input cursor, so the proof covers arbitrary enclosing prefix/suffix,
configuration value, policy and nesting depth, within pinned word bounds.
Every recursive first-party parser call uses the same actual code interpreter.
This fragment is not a claim about arbitrary parser inputs. -/
namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RustParserRecursive (nextChar stopsConcat alternating concatenating alternatives
  concatNode altNode Parsed)
open RegexSourceLanguage (Policy)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

private theorem stopPeekRun (input : String) (pos : Nat) (config : Val)
    (s : StopsGroup input pos) :
    ∃ close, HasRun .peek (Owner input pos config) (closingLook close) (Owner input pos config) := by
  obtain ⟨close,h⟩ := groupStopLook s
  exact ⟨close,h ▸ peekRun input pos config⟩

/-- Base case has no concat pieces. -/
theorem spineEmptyConcat (input : String) (pos : Nat) (config : Val)
    (s : StopsGroup input pos) :
    HasRun .concat (Owner input pos config)
      (.node "Ok" [emptyExpr (currentOffset input pos) (currentOffset input pos)])
      (Owner input pos config) := by
  obtain ⟨close,stopped⟩ := stopPeekRun input pos config s
  obtain ⟨d,b,off,pe⟩ := groupCommon (groupEventuallyAnd
    (groupEventuallyCall (offsetRun input pos config)) (groupEventuallyCall stopped))
  apply from_returns .concat input pos config _ _ d b
  exact groupWeaken (concatEmpty _ _ _ close off pe) (fun _ h => ⟨h.1,h.2.1⟩)

/-- All admitted concat paths become the same singleton branch of alt. -/
theorem spineSingletonAlt (input : String) (start stop : Nat) (config kind : Val)
    (lo hi : Nat) (s : StopsGroup input stop)
    (c : HasRun .concat (Owner input start config) (.node "Ok" [expr kind lo hi]) (Owner input stop config)) :
    HasRun .alt (Owner input start config) (.node "Ok" [expr kind lo hi]) (Owner input stop config) := by
  obtain ⟨close,stopped⟩ := stopPeekRun input stop config s
  obtain ⟨d,b,off,combined,pe⟩ := groupCommon (groupEventuallyAnd
    (groupEventuallyCall (offsetRun input start config)) (groupEventuallyAnd (groupEventuallyCall c) (groupEventuallyCall stopped)))
  apply from_returns .alt input start config _ _ d b
  exact groupWeaken (altSingleton _ _ _ kind _ lo hi close off combined pe) (fun _ h => ⟨h.1,h.2.1⟩)

/-- The group atom performs a real recursive alt on a fresh frame, checks
and consumes the close, and overwrites the inner expression's outer span. -/
theorem spineGroupAtom (input : String) (start mid : Nat) (config kind : Val)
    (lo hi openOffset closeOffset lookOffset : Nat) (look : Char)
    (wordFits : input.utf8ByteSize < 2^64) (cursorFits : input.toList.length < 2^64)
    (opening : peek input start = some ⟨openOffset,'('⟩)
    (looking : peek input (start+1) = some ⟨lookOffset,look⟩)
    (plain : look.toNat ≠ 63)
    (closing : peek input mid = some ⟨closeOffset,')'⟩)
    (inner : HasRun .alt (Owner input (start+1) config)
      (.node "Ok" [expr kind lo hi]) (Owner input mid config)) :
    HasRun .atom (Owner input start config)
      (.node "Ok" [expr kind openOffset (closeOffset+1)]) (Owner input (mid+1) config) := by
  have h1 := bump_success input start ⟨openOffset,'('⟩ opening
  have h2 := bump_success input mid ⟨closeOffset,')'⟩ closing
  have startOK : start + 1 < 2^64 := by have h := h1.2.1; omega
  have stopOK : mid + 1 < 2^64 := by have h := h2.2.1; omega
  have openOK : openOffset + 1 < 2^64 := by
    have a := h1.2.2.2.1
    have b := offset_bounded input (start+1)
    change currentOffset input (start+1) = openOffset + 1 at a
    omega
  have closeOK : closeOffset + 1 < 2^64 := by
    have a := h2.2.2.2.1
    have b := offset_bounded input (mid+1)
    change currentOffset input (mid+1) = closeOffset + 1 at a
    omega
  have opened := bumpRun input start config ⟨openOffset,'('⟩ opening startOK
  have lookAt := peekRun input (start+1) config
  rw [looking] at lookAt
  have closed := bumpRun input mid config ⟨closeOffset,')'⟩ closing stopOK
  obtain ⟨d,b,op,lk,inside,cl⟩ := groupCommon (groupEventuallyAnd
    (groupEventuallyCall opened) (groupEventuallyAnd (groupEventuallyCall lookAt)
      (groupEventuallyAnd (groupEventuallyCall inner) (groupEventuallyCall closed))))
  apply from_returns .atom input start config _ _ d b
  exact groupAtom _ {} _ (.str input) (.node "slice" ((charIndices input).map Cursor.entry)) config
    (start+1) openOffset closeOffset lo hi lookOffset _ _ kind look op lk plain inside cl openOK closeOK

private theorem spinePlainRepeat (input : String) (start stop : Nat) (config child : Val)
    (s : StopsGroup input stop)
    (atom : HasRun .atom (Owner input start config) (.node "Ok" [child]) (Owner input stop config)) :
    HasRun .repeat (Owner input start config) (.node "Ok" [child]) (Owner input stop config) := by
  obtain ⟨close,stopped⟩ := stopPeekRun input stop config s
  obtain ⟨d,b,atCall,pe⟩ := groupCommon (groupEventuallyAnd (groupEventuallyCall atom) (groupEventuallyCall stopped))
  apply from_returns .repeat input start config _ _ d b
  exact repeatPlain _ {} _ _ child close atCall pe

private theorem spineSingleConcat (input : String) (start stop : Nat) (config kind : Val)
    (lo hi : Nat) (opening : peek input start = some ⟨lo,'('⟩) (s : StopsGroup input stop)
    (rep : HasRun .repeat (Owner input start config) (.node "Ok" [expr kind lo hi]) (Owner input stop config)) :
    HasRun .concat (Owner input start config) (.node "Ok" [expr kind lo hi]) (Owner input stop config) := by
  obtain ⟨close,stopped⟩ := stopPeekRun input stop config s
  have op := peekRun input start config
  rw [opening] at op
  obtain ⟨d,b,off,atCall,call,pe⟩ := groupCommon (groupEventuallyAnd
    (groupEventuallyCall (offsetRun input start config)) (groupEventuallyAnd (groupEventuallyCall op)
      (groupEventuallyAnd (groupEventuallyCall rep) (groupEventuallyCall stopped))))
  apply from_returns .concat input start config _ _ d b
  exact groupWeaken (concatSingle _ _ _ kind _ lo hi close off atCall call pe) (fun _ h => ⟨h.1,h.2.1⟩)

/-- Symbolic, arbitrary-depth actual compiled SCC success; the result is
the empty expression with its original outer byte span and final cursor.
No finite nesting list or model-valued callee contract appears. -/
theorem spineExec (input : String) (config : Val)
    (wordFits : input.utf8ByteSize < 2^64) (cursorFits : input.toList.length < 2^64)
    {start stop n : Nat} (s : Spine input start stop n) :
    HasRun .alt (Owner input start config)
      (.node "Ok" [emptyExpr (currentOffset input start) (currentOffset input stop)])
      (Owner input stop config) := by
  induction s with
  | nil stopped =>
    exact spineSingletonAlt input _ _ config (.node "Empty" []) _ _ stopped
      (spineEmptyConcat input _ config stopped)
  | @wrap start mid n openOffset closeOffset opening inside closing stopped ih =>
    obtain ⟨o,ch,looking,plain⟩ := inside.first closing
    have plain' : ch.toNat ≠ 63 := by rcases plain with rfl | rfl <;> decide
    have atom := spineGroupAtom input start mid config (.node "Empty" [])
      (currentOffset input (start+1)) (currentOffset input mid)
      openOffset closeOffset o ch wordFits cursorFits opening looking plain' closing ih
    have rep := spinePlainRepeat input start (mid+1) config _ stopped atom
    have concat := spineSingleConcat input start (mid+1) config (.node "Empty" [])
      openOffset (closeOffset+1) opening stopped rep
    have alt := spineSingletonAlt input start (mid+1) config (.node "Empty" [])
      openOffset (closeOffset+1) stopped concat
    have hStart := (bump_success input start ⟨openOffset,'('⟩ opening).2.2.1
    have hStop := (bump_success input mid ⟨closeOffset,')'⟩ closing).2.2.2.1
    change openOffset = currentOffset input start at hStart
    change currentOffset input (mid+1) = closeOffset + 1 at hStop
    simpa only [emptyExpr,hStart,← hStop] using alt

/-- Full link for the arbitrary-depth family, through the checked captured
image. The declared model fuel is sufficient for structural recursion;
interpreter fuel bounds are constructive and stable under enlargement. -/
theorem spineLinked (image : Array String) (policy : Policy) (input : String)
    {start stop n : Nat} (s : Spine input start stop n)
    (wordFits : input.utf8ByteSize < 2^64) (cursorFits : input.toList.length < 2^64)
    (checked : checkFixed image = true) (fuel : Nat) (large : 3*n + 2 ≤ fuel) :
    ∃ d b, ∀ d' b', d ≤ d' → b ≤ b' →
      observe (runChecked image {} d' b' .alt input start) = model policy fuel input start := by
  obtain ⟨d,b,ran⟩ := (spineExec input unit wordFits cursorFits s).at_least
  refine ⟨d,b,fun d' b' hd hb => ?_⟩
  rw [← checked_agreement image {} d' b' .alt input start checked]
  have h := ran d' b' hd hb
  have positive : 0 < fuel := by omega
  cases fuel with
  | zero => omega
  | succ f =>
    rw [show runFixed image {} d' b' .alt input start = execute fixed {} b' d' .alt (Owner input start unit) by simp [runFixed,checked,Owner]]
    rw [h]
    simp [observe,readPos,Owner,Cursor.parser,LinkedBodies.ParserState.encoded,
      model,spineModel policy input s (f+1) large,packExpr,RustAstAdapter.Expr.span,sourceSpan,
      Except.bind,pure,Option.bind_some]

end RegexRel.OneReader.ParserGroup
