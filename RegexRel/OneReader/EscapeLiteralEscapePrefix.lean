import RegexRel.OneReader.EscapeLiteralEscapeTails

namespace RegexRel.OneReader.EscapeLiteral
open EscapeLiteralCode
open RustParserStream
open Decimal (blank readRef bound syntaxValue errVal)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

def FullDispatch (img : Array String) : Prop :=
  ∀ (ok : EscapeReady img) (s : Store) (mode : Alphabet)
    (input entries position : Val) (cfgTail : List Val) (inside : Bool) (c : Char) (lo hi : Nat),
    s 1 = parserRef →
    s parserOwner = .node "Parser" [input,entries,position,configRef] →
    s configOwner = .node "Config" (ScalarIntervals.tag mode :: cfgTail) →
    s 14 = .char c → s 17 = FrontendErrors.span lo hi → s 2 = .bool inside → retired s →
    Within (escapeWorld img) escapeCode 14 14 s
      (resultAt (escapeOutput mode inside c lo hi) (.node "Parser" [input,entries,position,configRef]))

def escapeSpec (mode : Alphabet) (inside : Bool) (input : String) (pos : Nat) : Val :=
  match peek input pos with
  | none => errVal (syntaxValue "trailing backslash" (currentOffset input (pos-1)) input.utf8ByteSize)
  | some e => escapeOutput mode inside e.character (currentOffset input (pos-1)) (currentOffset input (pos+1))

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.back rfl (by decide) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,truth,Store.set,parserOwner,configOwner,parserRef,configRef,Cursor.entry,
      unaryValue,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem prefix_exact {img} (ok : EscapeReady img) (dispatch : FullDispatch img)
    (mode : Alphabet) (input : String) (pos : Nat) (cfgTail : List Val)
    (inside : Bool) (prev : Entry) (prior : peek input (pos-1) = some prev)
    (len : (charIndices input).length < bound) (fit : pos < bound)
    (bytes : input.utf8ByteSize < bound) :
    Within (escapeWorld img) escapeCode 65 0
      (escapeFrame (Cursor.parser input pos configRef).encoded
        (.node "Config" (ScalarIntervals.tag mode :: cfgTail)) inside)
      (resultAt (escapeSpec mode inside input pos) (Cursor.parser input (bump input pos).2 configRef).encoded) := by
  let entries := (charIndices input).map Cursor.entry
  let owner := Val.node "Parser" [.str input,.node "slice" entries,.nat pos,configRef]
  let cfg := Val.node "Config" (ScalarIntervals.tag mode :: cfgTail)
  let f := escapeFrame owner cfg inside
  change Within _ _ _ _ f _
  have atPrev : entries[pos-1]? = some (Cursor.entry prev) := by
    simp only [entries,List.getElem?_map]
    change Option.map Cursor.entry (peek input (pos-1)) = _
    rw [prior]; rfl
  have start : currentOffset input (pos-1) = prev.offset := by simp [currentOffset,prior]
  let a := f.set 7 (.ref 180 [1])
  have deref := vectorDerefEscape img a 180 [1] entries (by
    simp [a,f,owner,cfg,escapeFrame,parserFrame,readRef,sub,Store.set,parserOwner,configOwner,parserRef,configRef])
  go [deref,a,f,owner,cfg,escapeFrame,parserFrame,readRef]
  go [satSubEscape,f,owner,cfg,escapeFrame,parserFrame]
  let b := (((a.set 6 (.ref 180 [1])).set 9 (.nat pos)).set 8 (.nat (pos-1)))
  have getCall := getEscape img b 180 [1] entries (pos-1) (by
    simp [b,a,f,owner,cfg,escapeFrame,parserFrame,readRef,sub,Store.set,parserOwner,configOwner,parserRef,configRef])
  simp only [atPrev,Option.map_some,optionValue] at getCall
  go [getCall,b,a,atPrev,optionValue]
  let c := b.set 5 (.node "Some" [.ref 180 [1,pos-1]])
  have prevRead : readRef c (.ref 180 [1,pos-1]) = some (Cursor.entry prev) := by
    simp [c,b,a,f,owner,cfg,escapeFrame,parserFrame,readRef,sub,Store.set,parserOwner,configOwner,parserRef,configRef,atPrev]
  have mapped := slashMapSome_exact ok c (.ref 180 [1,pos-1]) prev prevRead
  have mapCall : (escapeWorld img).call "std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>"
      [.node "Some" [.ref 180 [1,pos-1]],.node "ZeroSized" []] c =
      some (.node "Some" [.nat prev.offset],c) := by
    rw [show "std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>" = slashMapName from rfl,
      slashMapCall,mapped]
    rfl
  simp only [atPrev,Option.map_some,optionValue]
  change Within _ _ _ _ c _
  refine Within.back (next := 4) (t := c.set 4 (.node "Some" [.nat prev.offset])) rfl (by decide) ?_ ?_
  · change ((escapeWorld img).call "std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>"
        [.node "Some" [.ref 180 [1,pos-1]],.node "ZeroSized" []] c).bind
        (fun (v,t) => some (4,t.set 4 v)) = some (4,c.set 4 (.node "Some" [.nat prev.offset]))
    rw [mapCall]; rfl
  go [unwrapSomeEscape]
  let d := (c.set 4 (.node "Some" [.nat prev.offset])).set 3 (.nat prev.offset)
  have held : d parserOwner = (Cursor.parser input pos configRef).encoded := by
    simp [d,c,b,a,f,owner,cfg,escapeFrame,parserFrame,Store.set,parserOwner,configOwner,parserRef,configRef,Cursor.parser,LinkedBodies.ParserState.encoded,entries]
  have bumped := bumpEscape ok d input pos held len fit
  change Within _ _ _ _ d _
  refine Within.back (next := 9)
    (t := (d.set parserOwner (Cursor.parser input (bump input pos).2 configRef).encoded).set 15 (Cursor.result (bump input pos).1))
    rfl (by decide) ?_ ?_
  · change ((escapeWorld img).call "Parser::<'_>::bump" [parserRef] d).bind
      (fun (v,t) => some (9,t.set 15 v)) =
      some (9,(d.set parserOwner (Cursor.parser input (bump input pos).2 configRef).encoded).set 15 (Cursor.result (bump input pos).1))
    rw [bumped]; rfl
  cases read : peek input pos with
  | none =>
    have unchanged : bump input pos = (none,pos) := by simp [bump,read]
    go [unchanged,Cursor.result]
    simp only [escapeSpec,read,unchanged,start]
    apply Within.widen (fuel := 5) (by decide)
    apply trailingTail ok _ input (.node "slice" entries) (.nat pos) prev.offset
    · simp [d,c,b,a,f,owner,cfg,escapeFrame,parserFrame,Store.set,parserRef,parserOwner,configOwner,unchanged,Cursor.result]
    · simp [d,c,b,a,Store.set,unchanged,Cursor.result]
    · simp [d,c,b,a,Store.set,unchanged,Cursor.result,parserOwner,Cursor.parser,LinkedBodies.ParserState.encoded,entries,configRef,configOwner]
    · simp [retired,d,c,b,a,f,owner,cfg,escapeFrame,parserFrame,Store.set,parserOwner,configOwner,blank,unchanged,Cursor.result]
  | some e =>
    have step := bump_success input pos e read
    have next := step.1
    have stop := step.2.2.2.1
    have extent : e.offset + e.character.utf8Size < bound := by
      rw [← stop]
      exact lt_of_le_of_lt (offset_bounded input (pos+1)) bytes
    go [next,Cursor.result]
    go [next,Cursor.result,charLenEscape]
    go [next,Cursor.result,fixedAdd _ _ extent]
    have d3 : d 3 = .nat prev.offset := rfl
    go [next,Cursor.result,spanEscape ok,d3]
    simp only [escapeSpec,read,next,start,stop]
    apply Within.widen (fuel := 14) (by decide)
    apply dispatch ok _ mode (.str input) (.node "slice" entries) (.nat (pos+1)) cfgTail inside e.character prev.offset (e.offset + e.character.utf8Size)
    · simp [d,c,b,a,f,owner,cfg,escapeFrame,parserFrame,Store.set,parserRef,parserOwner,configOwner,next,Cursor.result]
    · simp [d,c,b,a,Store.set,next,Cursor.result,parserOwner,Cursor.parser,LinkedBodies.ParserState.encoded,entries,configRef,configOwner]
    · simp [d,c,b,a,f,owner,cfg,escapeFrame,parserFrame,Store.set,parserOwner,configOwner,next,Cursor.result]
    · simp [Store.set]
    · simp [Store.set]
    · simp [d,c,b,a,f,owner,cfg,escapeFrame,parserFrame,Store.set,parserOwner,configOwner,next,Cursor.result]
    · simp [retired,d,c,b,a,f,owner,cfg,escapeFrame,parserFrame,Store.set,parserOwner,configOwner,blank,next,Cursor.result]

theorem executeEscape_with_dispatch {img} (gate : escapeGate img = true) (dispatch : FullDispatch img)
    (mode : Alphabet) (input : String) (pos : Nat) (origCfg : Val) (cfgTail : List Val)
    (inside : Bool) (prev : Entry) (prior : peek input (pos-1) = some prev)
    (len : (charIndices input).length < bound) (fit : pos < bound)
    (bytes : input.utf8ByteSize < bound) :
    executeEscape img (Cursor.parser input pos origCfg).encoded
      (.node "Config" (ScalarIntervals.tag mode :: cfgTail)) inside =
      some (escapeSpec mode inside input pos,(Cursor.parser input (bump input pos).2 origCfg).encoded,
        [.released,.released,.released]) := by
  obtain ⟨t,⟨out,owner,f25,f30,f35⟩,ran⟩ :=
    prefix_exact (escapeReady gate) dispatch mode input pos cfgTail inside prev prior len fit bytes
  unfold executeEscape
  rw [gate,escapeLowered (escapeReady gate).code]
  simp [guard,Cursor.parser,LinkedBodies.ParserState.encoded,rebaseOwner,restoreOwner] at ran owner ⊢
  simp [ran,owner,out,f25,f30,f35,restoreOwner]

end RegexRel.OneReader.EscapeLiteral
