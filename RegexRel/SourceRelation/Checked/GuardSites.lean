module

public import RegexRel.SourceRelation.Checked.CommandTrace

/-! A second CLI capture inserts an Option::filter between rfind and the
Some discriminant in run. All other rendering inputs are read back from
the candidate with a shifted row index. The entire new file must be the
specified edit of the original capture. The caller still binds the original
image and the compiler/source pair. The instruction semantics below concern
ordinary rendering, policy and delivery, with the original formatting,
service and numeric representation contracts. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.GuardSites

open SourceMatch
open SourceMatch.Artifact (rows join)
open RenderSites (Input Branch row number branch)
open MatchJSON (Text Settings Phases lit quoted sum)
open MatchCLI (utf Rule Status)
open Publication (Options)
open RelationModel (Request)
open RustNfaBackend (BackendReport)
open RegexAbsenceCertificate (Prepared)
open RegexSourceLanguage (Policy)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! Exact edit of the text capture. In run the additional locals are
_185 for the unfiltered result and _188 through _190 for the closure
and its two borrows. The original _184 remains the Option discriminated
after the filter. The original bb116 becomes bb117. -/

def localId (n : Nat) : Nat :=
  if n < 185 then n else if n < 187 then n + 1 else n + 4

def blockId (n : Nat) : Nat := if n < 116 then n else n + 1

theorem local_order {n m : Nat} (lt : n < m) : localId n < localId m := by
  unfold localId
  split_ifs <;> omega

theorem fresh_locals (n : Nat) : localId n ≠ 185 ∧ (localId n < 188 ∨ 190 < localId n) := by
  unfold localId
  split_ifs <;> omega

theorem branch_order {n m : Nat} (lt : n < m) : blockId n < blockId m := by
  unfold blockId
  split_ifs <;> omega

theorem fresh_block (n : Nat) : blockId n ≠ 116 := by
  unfold blockId
  split <;> omega

def renumber (marker : String) (f : Nat → Nat) (line : String) : String :=
  match line.splitOn marker with
  | [] => line
  | head :: parts =>
    head ++ String.join (parts.map fun rest =>
      let digits := (rest.takeWhile Char.isDigit).copy
      match digits.toNat? with
      | some n => marker ++ toString (f n) ++ (rest.drop digits.length).copy
      | none => marker ++ rest)

def shifted (line : String) : String :=
  renumber "bb" blockId (renumber "_" localId line)

/-- Two inserted Rust lines move closure span annotations in run_draw,
render_analysis_error and render_text. Their call and definition spans
shift together. -/
def moveSpan (line : String) : String :=
  if line.contains "{closure@src/main.rs:" then
    [(609,25,27),(720,22,27),(737,66,69),(783,22,29),(784,33,35),(794,22,29),(800,33,35)].foldl
      (fun text (n,a,b) =>
        let tag := fun (k : Nat) => "src/main.rs:" ++ toString k ++ ":" ++ toString a ++ ": " ++
          toString k ++ ":" ++ toString b
        text.replace (tag n) (tag (n+2))) line
  else line

def rawSlot : List String := [
  "    let mut _185: std::option::Option<usize>;"]

def captures : List String := [
  "    let mut _188: {closure@src/main.rs:581:21: 581:24};",
  "    let mut _189: &bool;",
  "    let mut _190: &regexrel::Verdict;"]

def filterBlock : List String := [
  "    bb116: {",
  "        _189 = &(_1.7: bool);",
  "        _190 = &(_99.4: regexrel::Verdict);",
  "        _188 = {closure@src/main.rs:581:21: 581:24} { cli__stats: move _189, report__verdict: move _190 };",
  "        _184 = Option::<usize>::filter::<{closure@src/main.rs:581:21: 581:24}>(move _185, move _188) -> [return: bb117, unwind unreachable];",
  "    }",
  ""]

def predicateBody : List String := [
  "fn run::{closure#4}(_1: {closure@src/main.rs:581:21: 581:24}, _2: &usize) -> bool {",
  "    debug cli__stats => (*(_1.0: &bool));",
  "    debug report__verdict => (*(_1.1: &regexrel::Verdict));",
  "    let mut _0: bool;",
  "    let mut _3: bool;",
  "    let mut _4: &regexrel::Verdict;",
  "    let mut _5: &bool;",
  "    let mut _6: &regexrel::Verdict;",
  "",
  "    bb0: {",
  "        _5 = no_retag copy (_1.0: &bool);",
  "        _3 = copy (*_5);",
  "        switchInt(move _3) -> [0: bb2, otherwise: bb1];",
  "    }",
  "",
  "    bb1: {",
  "        _0 = const true;",
  "        goto -> bb3;",
  "    }",
  "",
  "    bb2: {",
  "        _6 = no_retag copy (_1.1: &regexrel::Verdict);",
  "        _4 = const run::{closure#4}::promoted[0];",
  "        _0 = <Verdict as PartialEq>::eq(copy _6, move _4) -> [return: bb3, unwind unreachable];",
  "    }",
  "",
  "    bb3: {",
  "        return;",
  "    }",
  "}",
  "",
  "const run::{closure#4}::promoted[0]: &Verdict = {",
  "    let mut _0: &regexrel::Verdict;",
  "    let mut _1: regexrel::Verdict;",
  "",
  "    bb0: {",
  "        _1 = regexrel::Verdict::Unknown;",
  "        _0 = &_1;",
  "        return;",
  "    }",
  "}",
  ""]

/-- Zero-based, right-open slices. Preserve the rfind continuation bb116
so it enters the one new block, redirecting just its output to _185. -/
def transformRows (ls : Input) : List String :=
  (ls.extract 0 16761).toList ++ rawSlot ++
  (ls.extract 16761 16763).toList.map shifted ++ captures ++
  (ls.extract 16763 17629).toList.map shifted ++
  (ls.extract 17629 17630).toList.map (fun line =>
    (renumber "_" localId line).replace "_184 =" "_185 =") ++
  (ls.extract 17630 17632).toList ++ filterBlock ++
  (ls.extract 17632 17745).toList.map shifted ++
  (ls.extract 17745 18112).toList ++ predicateBody ++
  (ls.extract 18112 ls.size).toList.map moveSpan

def transform (original : String) := join (transformRows (rows original).toArray)

/-- Remove just the inserted lines to use original one-based source
locations for the unchanged render operands. This does not substitute
the old text for any of the candidate's operands. -/
def aligned (ls : Input) : Input :=
  ls.extract 0 16761 ++ ls.extract 16762 16764 ++ ls.extract 16767 17636 ++
    ls.extract 17643 18123 ++ ls.extract 18165 ls.size

structure Filter where
  searchCont : Nat
  statsField : Nat
  verdictField : Nat
  statsRef : Nat
  verdictRef : Nat
  rawArg : Nat
  closureArg : Nat
  filterCont : Nat
  boolIndex : Nat
  statsChoice : Branch
  immediate : Bool
  trueCont : Nat
  tagIndex : Nat
  variant : Nat
  equal : Bool
  testCont : Nat
  discriminant : Nat
  hit : Nat
  miss : Nat
  data : Nat
  lower : Nat
  upper : Nat
  dropCont : Nat
  deriving DecidableEq, Repr

def expected : Filter := ⟨116,7,4,189,190,185,188,117,0,⟨2,1⟩,true,3,1,2,true,3,
  184,118,124,184,192,198,124⟩

def readTag : String → Option Nat
  | "_1 = regexrel::Verdict::Yes;" => some 0
  | "_1 = regexrel::Verdict::No;" => some 1
  | "_1 = regexrel::Verdict::Unknown;" => some 2
  | "_1 = regexrel::Verdict::Unsupported;" => some 3
  | _ => none

def readFilter (ls : Input) : Option Filter := do
  let get := fun n mark => do number (← row ls n) mark
  let refs ← row ls 17640
  let args ← row ls 17641
  let jumps ← row ls 17646
  let bounds ← row ls 17668
  let immediate ← match ← row ls 18140 with
    | "_0 = const true;" => some true
    | "_0 = const false;" => some false
    | _ => none
  let verdict ← row ls 18147
  let equal ← if verdict.contains ">::eq(" then some true
    else if verdict.contains ">::ne(" then some false else none
  return ⟨← get 17634 "return: bb",← get 17638 "(_1.",← get 17639 "(_99.",
    ← number refs "cli__stats: move _",← number refs "report__verdict: move _",
    ← number args ">(move _",← number args ", move _",← number args "return: bb",
    ← get 18134 "(_1.",← branch (← row ls 18136),immediate,← get 18141 "goto -> bb",
    ← get 18145 "(_1.",← readTag (← row ls 18160),equal,← number verdict "return: bb",
    ← get 17645 "discriminant(_",← number jumps "1: bb",← number jumps "0: bb",
    ← get 17650 "((_",← number bounds "start: copy _",← number bounds "end: move _",
    ← get 17678 "return: bb"⟩

structure Exit where
  control : Delivery.Control
  ruleField : Nat
  verdictField : Nat
  continuation : Nat
  failureField : Nat
  success : Nat
  deriving DecidableEq

def exitCode : Exit :=
  ⟨{Delivery.canonical with exitSwitch := [("0",131),("otherwise",130)]},9,4,129,5,0⟩

def readExit (ls : Input) : Option Exit := do
  let shiftedBody := fun (b : Pin.Body) => {b with first := b.first + 53}
  let source := ls.toList
  let main := rows (← Delivery.entry.select source)
  let run := rows (← Delivery.runner.select source)
  let test := rows (← (shiftedBody Delivery.policy).select source)
  let control : Delivery.Control :=
    ⟨← Delivery.readSwitch test 0 3 ["        _3 = discriminant(_1);"],
     ← Delivery.readSwitch test 3 6 ["        _6 = discriminant(_2);"],
     ← Delivery.readSwitch run 129 212 [],
     ← Delivery.readSwitch run 86 134 [
       "        _133 = move ((_100 as Continue).0: regexrel::Report);",
       "        _99 = move _133;","        _134 = copy (_1.6: bool);"],
     ← Delivery.readVerdict (rows (← (shiftedBody Delivery.yes).select source)),
     ← Delivery.readVerdict (rows (← (shiftedBody Delivery.no).select source)),
     ← Delivery.readBool test 5, ← Delivery.readBool test 6, ← Delivery.readBool test 7,
     ← Delivery.readWrite run 107 166 167 108, ← Delivery.readWrite run 126 204 205 127,
     ← Delivery.readWrite main 20 29 30 21, ← Delivery.readWrite run 21 30 31 22,
     ← Delivery.readWrite main 13 15 16 14,
     ← Delivery.readConstant source "INPUT_ERROR_EXIT", ← Delivery.readConstant source "INTERNAL_ERROR_EXIT"⟩
  return ⟨control,← number (← row ls 17704) "(_1.",← number (← row ls 17705) "(_99.",
    ← number (← row ls 17706) "return: bb",← number (← row ls 17714) "(_2.",
    ← number (← row ls 17721) "Ok(const "⟩

structure Program where
  source : RenderSites.Program
  predicate : Filter
  tail : Exit
  deriving DecidableEq

def canonical : Program := ⟨RenderSites.canonical,expected,exitCode⟩

def candidate (ls : Input) : Option Program := do
  return ⟨← RenderSites.candidate (aligned ls),← readFilter ls,← readExit ls⟩

def decode (original repaired : String) : Option Program := do
  let ls := (rows repaired).toArray
  let p ← candidate ls
  if repaired = transform original ∧ RenderSites.decode original = some p.source ∧
      Delivery.shape (rows original) = true ∧ RenderSites.promotions (aligned ls) = true ∧
      p.predicate = expected ∧ p.tail = exitCode then some p else none

variable {original repaired : String} {program : Program}

theorem decode_iff :
    decode original repaired = some program ↔
      candidate (rows repaired).toArray = some program ∧ repaired = transform original ∧
      RenderSites.decode original = some program.source ∧ Delivery.shape (rows original) = true ∧
      RenderSites.promotions (aligned (rows repaired).toArray) = true ∧
      program.predicate = expected ∧ program.tail = exitCode := by
  unfold decode
  constructor
  · intro ok
    obtain ⟨p,read,h⟩ := Option.bind_eq_some_iff.mp ok
    split at h
    · cases h; exact ⟨read,by assumption⟩
    · cases h
  · rintro ⟨read,eq,source,fixed,promoted,pred,tail⟩
    exact Option.bind_eq_some_iff.mpr
      ⟨program,read,ite_eq_left ⟨eq,source,fixed,promoted,pred,tail⟩⟩

theorem delta_exact (ok : decode original repaired = some program) :
    repaired = transform original := (decode_iff.mp ok).2.1

theorem source_exact (ok : decode original repaired = some program) :
    RenderSites.decode original = some program.source := (decode_iff.mp ok).2.2.1

theorem canonical_program (ok : decode original repaired = some program) :
    program = canonical := by
  have src := (RenderSites.decode_iff.mp (source_exact ok)).2.1
  obtain ⟨_,_,_,_,_,pred,tail⟩ := decode_iff.mp ok
  cases program
  simp_all only [canonical]

theorem foreign_image (ok : decode original repaired = some program) {other : String}
    (changed : other ≠ repaired) : decode original other = none := by
  cases h : decode original other with
  | none => rfl
  | some p => exact (changed ((delta_exact h).trans (delta_exact ok).symm)).elim

theorem selected (ok : decode original repaired = some program) :
    candidate (rows repaired).toArray = some canonical :=
  (decode_iff.mp ok).1.trans (congrArg some (canonical_program ok))


/-! Execution at the added call and its closure. The two captured
references are read from the CLI and report. The closure is never entered
on None, and the stats branch does not perform the verdict comparison. -/

def predicate (c : Filter) (opts : Options) (v : Option Bool) : Option Bool := do
  guard (c.statsRef = 189 ∧ c.verdictRef = 190 ∧ c.boolIndex = 0)
  let stats ← RenderSites.flag opts c.statsField
  match c.statsChoice.go stats with
  | 1 =>
    guard (c.trueCont = 3)
    return c.immediate
  | 2 =>
    guard (c.verdictField = 4 ∧ c.tagIndex = 1 ∧ c.testCont = 3)
    return ((Emit.verdictTag (Publication.status v) == c.variant) == c.equal)
  | _ => none

theorem predicate_exact (opts : Options) (v : Option Bool) :
    predicate expected opts v = some (opts.stats || v.isNone) := by
  rcases opts with ⟨json,stats,ci,t,ms⟩
  cases stats
  · cases v with
    | none => rfl
    | some yes => cases yes <;> rfl
  · rfl

def filter (c : Filter) (opts : Options) (v : Option Bool)
    (found : Option Nat) : Option (Option Nat) := do
  guard (c.searchCont = 116 ∧ c.rawArg = 185 ∧ c.closureArg = 188 ∧ c.filterCont = 117)
  match found with
  | none => return none
  | some i =>
    let keep ← predicate c opts v
    return if keep then some i else none

theorem filter_exact (opts : Options) (v : Option Bool) (found : Option Nat) :
    filter expected opts v found = some (if opts.stats || v.isNone then found else none) := by
  cases found with
  | none => rw [ite_self]; rfl
  | some i =>
    change (predicate expected opts v).bind (fun keep => some (if keep then some i else none)) = _
    rw [predicate_exact]
    rfl

theorem filter_preserves_index (opts : Options) (v : Option Bool) (found : Option Nat)
    (i : Nat) :
    filter expected opts v found = some (some i) ↔
      (opts.stats || v.isNone) = true ∧ found = some i := by
  rw [filter_exact]
  cases opts.stats || v.isNone <;> simp

open MatchRelA4CliTiming (timingInputs)

def dispatch (c : Filter) (x p r : ByteArray) (index : Option Nat) : Option ByteArray := do
  guard (c.discriminant = 184)
  match index with
  | none =>
    guard (c.miss = 124)
    return x
  | some i =>
    guard (c.hit = 118 ∧ c.data = 184 ∧ c.lower = 192 ∧ c.upper = 198 ∧ c.dropCont = 124)
    MatchBytes.replaceRange x r i (i+p.size)

theorem patch (x p r : ByteArray) :
    dispatch expected x p r (MatchBytes.rfind x p) = MatchBytes.patchBytes x p r := by
  unfold MatchBytes.patchBytes
  cases MatchBytes.rfind x p <;> rfl

def finishText (c : Filter) (renderer : RenderSites.TextCode) (opts : Options) (v : Option Bool)
    (d : Text) (full : Nat) : Option ByteArray := do
  let x := utf d
  let p := utf (lit renderer.placeholder)
  let found := if renderer.backwards then MatchBytes.rfind x p else JsonOut.find x p
  let index ← filter c opts v found
  let line : MatchRelA4CliTiming.TimingLine := ⟨renderer.formats.timer,renderer.formats.trailing⟩
  let r := utf (line.render (timingInputs opts.phases opts.rendering full))
  dispatch c x p r index

theorem finish_exact (opts : Options) (v : Option Bool) (d : Text) :
    finishText expected RenderSites.canonical.text opts v d (sum opts.phases opts.rendering) =
      some (if opts.stats || v.isNone then utf (MatchText.finishText opts.phases opts.rendering d)
      else utf d) := by
  simp only [finishText,filter_exact,Bind.bind,Option.bind_some]
  split
  · change dispatch expected _ _ _ (MatchBytes.rfind _ _) = _
    rw [patch]
    exact RenderSites.text_finish d opts.phases opts.rendering
  · rfl

def textCall (c : Filter) (renderer : RenderSites.TextCode) (o : Options) (x : Request)
    (s : Settings) (b : Prepared) (out : BackendReport) (full : Nat) : Option ByteArray := do
  let stats ← RenderSites.flag o renderer.flag
  let d ← RenderSites.draft renderer x s b out stats
  let bytes ← finishText c renderer o out.verdict d full
  return RenderSites.suffix renderer.lineFeed bytes

theorem text_call (o : Options) (x : Request) (s : Settings) (b : Prepared) (out : BackendReport) :
    textCall expected RenderSites.canonical.text o x s b out (sum o.phases o.rendering) =
      some (if o.stats || out.verdict.isNone then utf (Rendering.text x s b out o.stats o.phases o.rendering)
      else utf (Rendering.heading x out)) := by
  have sel : RenderSites.flag o RenderSites.canonical.text.flag = some o.stats := rfl
  simp only [textCall,sel,Bind.bind,Option.bind_some,RenderSites.draft_exact,finish_exact]
  split
  · rfl
  · rename_i h
    rw [RenderSites.before,ite_eq_right h]
    rfl

def call (program : Program) (o : Options) (x : Request) (s : Settings) (b : Prepared)
    (out : BackendReport) (old prior full : Nat) : Option ByteArray := do
  let json ← RenderSites.flag o program.source.selector
  match program.source.choose.go json with
  | 88 =>
    RenderSites.jsonCall program.source.json (Rendering.prefixJSON x s b out o.phases)
      ('\n' :: MatchJSON.semantics.emit s.dotNewline) old prior o.rendering full
  | 109 => textCall program.predicate program.source.text o x s b out full
  | _ => none

theorem call_exact (ok : decode original repaired = some program)
    (p : Policy) (cap deadline : Nat) (opts : Options) (x : Request) (b : Prepared)
    (out : BackendReport) (old prior : Nat) :
    call program opts x (Rendering.settings p cap deadline) b out old prior
      (sum opts.phases opts.rendering) = some (CommandTrace.Guard.frame p cap deadline opts x b out) := by
  rw [canonical_program ok]
  have sel : RenderSites.flag opts canonical.source.selector = some opts.json := rfl
  simp only [call,sel,Bind.bind,Option.bind_some,CommandTrace.Guard.frame,Publication.frame]
  cases h : opts.json with
  | false =>
    simp only [Bool.false_or]
    exact text_call opts x _ b out
  | true => exact RenderSites.json_rendered opts x _ b out old prior

def frame (program : Program) (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) : Option ByteArray :=
  call program opts x (Rendering.settings p cap deadline) b out 0 (sum opts.phases 0)
    (sum opts.phases opts.rendering)

theorem frame_exact (ok : decode original repaired = some program)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) :
    frame program p cap deadline opts x b out =
      some (CommandTrace.Guard.frame p cap deadline opts x b out) :=
  call_exact ok p cap deadline opts x b out 0 _

open MatchRelA4ReportLeaves (refreshTotal refresh_total_exact)

def checkedFrame (program : Program) (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (old prior : Nat) : Option ByteArray := do
  let full ← refreshTotal opts.phases opts.rendering prior
  call program opts x (Rendering.settings p cap deadline) b out old prior full

theorem checked_frame (ok : decode original repaired = some program)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (old prior : Nat) :
    checkedFrame program p cap deadline opts x b out old prior =
      if sum opts.phases opts.rendering < 2^128 then
        some (CommandTrace.Guard.frame p cap deadline opts x b out) else none := by
  rw [checkedFrame,refresh_total_exact]
  split
  · exact call_exact ok p cap deadline opts x b out old prior
  · rfl

theorem checked_frame_exact (ok : decode original repaired = some program)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (old prior : Nat)
    (fits : sum opts.phases opts.rendering < 2^128) :
    checkedFrame program p cap deadline opts x b out old prior =
      some (CommandTrace.Guard.frame p cap deadline opts x b out) := by
  rw [checked_frame ok,ite_eq_left fits]

/-! Execute the displaced ordinary return path. The delivery service
answers writes, as in the original publication contract. -/

def exit (tail : Exit) (rule : Rule) (v : Status) (failure : UInt8) : Option UInt8 := do
  guard (tail.ruleField = 9 ∧ tail.verdictField = 4 ∧ tail.continuation = 129)
  let test ← Delivery.fails tail.control rule v
  match Delivery.route tail.control.exitSwitch (if test then "1" else "0") with
  | some 130 =>
    guard (tail.failureField = 5)
    return failure
  | some 131 => return UInt8.ofNat tail.success
  | _ => none

theorem exit_exact (rule : Rule) (v : Status) (failure : UInt8) :
    exit exitCode rule v failure = some (if MatchCLI.fails rule v then failure else 0) := by
  cases rule <;> cases v <;> rfl

theorem select_exact (json : Bool) :
    Delivery.select exitCode.control json = some (json,Emit.body json) := by
  cases json <;> rfl

def returned (tail : Exit) (opts : Options) (v : Status) (failure : UInt8)
    (bytes : ByteArray) : Emit.Script :=
  match Delivery.select tail.control opts.json with
  | none => .unavailable
  | some (json,site) =>
    .step (.render json) fun _ =>
      .step (.write site bytes) fun _ =>
        .step (.policy opts.ci.rule v) fun _ =>
          match exit tail opts.ci.rule v failure with
          | some code => .exit code
          | none => .unavailable

def script (program : Program) (opts : Options) (r : BackendReport) (bytes : ByteArray) : Emit.Script :=
  .step .analyze fun _ =>
    returned program.tail opts (Publication.status r.verdict) (UInt8.ofNat opts.ci.value) bytes

theorem script_exact (ok : decode original repaired = some program)
    (opts : Options) (r : BackendReport) (bytes : ByteArray) :
    script program opts r bytes = Publication.script opts r bytes := by
  rw [canonical_program ok]
  simp only [script,canonical,returned,select_exact,exit_exact]
  rfl

/-! The discriminant is taken after filtering. Every reached range
check operates on the final occurrence of the UTF-8 marker. -/

theorem selected_range (ok : decode original repaired = some program)
    (opts : Options) (v : Option Bool) (x p : ByteArray)
    {i : Nat} (step : filter program.predicate opts v (MatchBytes.rfind x p) = some (some i)) :
    (opts.stats || v.isNone) = true ∧ MatchBytes.Hit x p i ∧
      ∀ j, MatchBytes.Hit x p j → j ≤ i := by
  rw [canonical_program ok] at step
  obtain ⟨keep,hit⟩ := (filter_preserves_index ..).mp step
  exact ⟨keep,(MatchBytes.rfind_some ..).mp hit⟩

theorem range_safe (ok : decode original repaired = some program)
    (opts : Options) (v : Option Bool) (x p : ByteArray)
    (vx : x.IsValidUTF8) (vp : p.IsValidUTF8)
    {i : Nat} (step : filter program.predicate opts v (MatchBytes.rfind x p) = some (some i))
    (fits : x.size < 2^64) :
    i + p.size < 2^64 ∧ MatchBytes.safeRange x i (i+p.size) = true := by
  have hits := (selected_range ok opts v x p step).2
  exact ⟨lt_of_le_of_lt hits.1.1 fits,
    MatchBytes.search_safe vx vp ((MatchBytes.rfind_some ..).mpr hits)⟩

/-- Prefixes may already contain markers, escaped strings and non-ASCII
scalars. The reached range is exactly the appended placeholder, starting
at the UTF-8 byte count of the entire prefix. -/
theorem footer_index (ok : decode original repaired = some program)
    (opts : Options) (v : Option Bool) (body : Text) (detailed : opts.stats || v.isNone) :
    filter program.predicate opts v
      (MatchBytes.rfind (utf (body ++ (MatchText.slot ++ ['\n']))) (utf MatchText.slot)) =
      some (some (utf body).size) := by
  rw [canonical_program ok]
  simp only [canonical,filter_exact,ite_eq_left detailed,JsonOut.utf_eq,
    MatchBytes.rfind_locate _ _ MatchText.slot_ne,MatchText.stats_locate]
  rfl

theorem compact_index (ok : decode original repaired = some program)
    (opts : Options) (v : Option Bool) (body : Text) (concise : opts.stats = false)
    (done : v.isSome = true) :
    filter program.predicate opts v (MatchBytes.rfind (utf body) (utf MatchText.slot)) = some none := by
  have known : v.isNone = false := by cases v <;> simp_all
  rw [canonical_program ok]
  simp only [canonical,filter_exact,concise,known,Bool.or_self,Bool.false_eq_true,↓reduceIte]

/-! Fidelity and regression domain for all four relation modes. -/

theorem preserved (ok : decode original repaired = some program)
    (p : Policy) (cap deadline : Nat) (opts : Options) (x : Request) (b : Prepared)
    (out : BackendReport) (showing : opts.json || opts.stats || out.verdict.isNone) :
    RenderSites.frame program.source p cap deadline opts x b out =
      frame program p cap deadline opts x b out := by
  rw [RenderSites.frame_exact (RenderSites.decode_iff.mp (source_exact ok)).2.1,frame_exact ok,CommandTrace.Guard.preserved showing]

theorem detailed_frame (ok : decode original repaired = some program)
    (p : Policy) (cap deadline : Nat) (opts : Options) (x : Request) (b : Prepared)
    (out : BackendReport) (plain : opts.json = false) (detailed : opts.stats || out.verdict.isNone) :
    frame program p cap deadline opts x b out = some (utf
      ((Rendering.heading x out ++ Rendering.statistics (Rendering.settings p cap deadline) b out) ++
      (MatchText.timing opts.phases opts.rendering ++ ['\n']))) := by
  rw [← preserved ok _ _ _ _ _ _ _ (by rwa [plain,Bool.false_or])]
  exact RenderSites.detailed_frame (RenderSites.decode_iff.mp (source_exact ok)).2.1 _ _ _ _ _ _ _ plain detailed

theorem json_witness_bytes (ok : decode original repaired = some program)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (word : String)
    (json : opts.json = true) (found : out.witness = some word) :
    ∃ pre post : Text, frame program p cap deadline opts x b out =
      some (utf (pre ++ (lit "\n  \"witness\": {\n    \"value\": " ++ (quoted word ++ post)))) := by
  rw [← preserved ok _ _ _ _ _ _ _ (by simp [json])]
  exact RenderSites.json_witness_bytes (RenderSites.decode_iff.mp (source_exact ok)).2.1 _ _ _ _ _ _ _ _ json found

theorem compact_frame (ok : decode original repaired = some program)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport)
    (plain : opts.json = false) (concise : opts.stats = false) (done : out.verdict.isSome = true) :
    frame program p cap deadline opts x b out = some (utf (Rendering.heading x out)) := by
  rw [frame_exact ok,CommandTrace.Guard.compact plain concise done]
  rfl

theorem witness_iff (ok : decode original repaired = some program)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) (word : String)
    (plain : opts.json = false) (concise : opts.stats = false) (done : out.verdict.isSome = true) :
    frame program p cap deadline opts x b out =
      some (utf (RenderSites.witnessHeading x out word)) ↔ out.witness = some word := by
  rw [compact_frame ok _ _ _ _ _ _ _ plain concise done,Option.some.injEq,MatchCLI.utf_inj]
  cases h : out.witness with
  | none =>
    have known : out.verdict.isNone = false := by cases v : out.verdict <;> simp_all
    simp only [Rendering.heading,h,known,Bool.false_eq_true,↓reduceIte,List.append_nil,
      RenderSites.witnessHeading,RenderSites.lead,reduceCtorEq,iff_false]
    intro clash
    have counts := congrArg List.length clash
    simp only [List.length_append,List.length_cons,List.length_nil] at counts
    omega
  | some w =>
    rw [RenderSites.intended_heading x out w done h,RenderSites.heading_injective,Option.some.injEq]

theorem changes_iff (ok : decode original repaired = some program)
    (p : Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) :
    RenderSites.frame program.source p cap deadline opts x b out ≠
      frame program p cap deadline opts x b out ↔
      opts.json = false ∧ opts.stats = false ∧ out.verdict.isSome = true ∧
        ∃ word, out.witness = some word ∧ ¬ MatchText.Absent MatchText.slot word.toList := by
  by_cases showing : (opts.json || opts.stats || out.verdict.isNone) = true
  · rw [preserved ok _ _ _ _ _ _ _ showing]
    refine iff_of_false (fun h => h rfl) ?_
    rintro ⟨plain,concise,done,_⟩
    have known : out.verdict.isNone = false := by cases v : out.verdict <;> simp_all
    simp [plain,concise,known] at showing
  · have plain : opts.json = false := by cases h : opts.json <;> simp_all
    have concise : opts.stats = false := by cases h : opts.stats <;> simp_all
    have done : out.verdict.isSome = true := by cases h : out.verdict <;> simp_all
    rw [compact_frame ok _ _ _ _ _ _ _ plain concise done]
    cases h : out.witness with
    | none =>
      rw [RenderSites.compact_no_witness (RenderSites.decode_iff.mp (source_exact ok)).2.1 _ _ _ _ _ _ _ plain concise done h]
      simp
    | some w =>
      rw [ne_eq,RenderSites.compact_witness_iff (RenderSites.decode_iff.mp (source_exact ok)).2.1 _ _ _ _ _ _ _ w plain concise done h]
      simp [plain,concise,done]

end RegexRel.SourceRelation.Checked.GuardSites
