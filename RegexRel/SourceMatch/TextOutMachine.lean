module

public import RegexRel.SourceMatch.TextOutChecks

/-! A decoder for the seventeen complete MIR blocks of the text arm.
Operands, assignments, jumps, unwind exits and constants all participate
in the instruction match. The interpreter follows the discriminant at
bb116, with a short path to bb123 on a miss. The clock exposes nanoseconds
at bb109 and bb111. Argument formatting is a library service and the
terminal instruction requests a write, before any OS effects. -/

@[expose] public section
namespace RegexRel.SourceMatch.TextOut.Machine
open MatchJSON (sum Text)
open MatchCLI (Reply utf)
open MatchText (metrics)
open PublicPin (Body Block Bound cli16620)
open MatchRelA4CliTiming (pinnedTimingLine pinnedFinalizer timingInputs)

inductive Op where
  | now | draftText | elapsed | millis | refresh | borrow | search | branch
  | timing | width | add | range | replace | release | display | args | emit
  deriving DecidableEq, Repr

def code : List Op :=
  [.now,.draftText,.elapsed,.millis,.refresh,.borrow,.search,.branch,.timing,
    .width,.add,.range,.replace,.release,.display,.args,.emit]

def Op.block : Op → Block
  | .now => ⟨[],
      r###"_174 = Instant::now() -> [return: bb110, unwind unreachable];"###⟩
  | .draftText => ⟨[r###"_176 = &_99;"###,
      r###"_177 = copy (_1.7: bool);"###],
      r###"_175 = render_text(copy _176, move _177) -> [return: bb111, unwind unreachable];"###⟩
  | .elapsed => ⟨[r###"_181 = &_174;"###],
      r###"_180 = Instant::elapsed(move _181) -> [return: bb112, unwind unreachable];"###⟩
  | .millis => ⟨[r###"_179 = &_180;"###],
      r###"_178 = Duration::as_millis(move _179) -> [return: bb113, unwind unreachable];"###⟩
  | .refresh => ⟨[r###"(((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings).5: u128) = move _178;"###,
      r###"_183 = &mut ((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings);"###],
      r###"_182 = Timings::refresh_total(move _183) -> [return: bb114, unwind unreachable];"###⟩
  | .borrow => ⟨[r###"_186 = &_175;"###],
      r###"_185 = <std::string::String as Deref>::deref(move _186) -> [return: bb115, unwind unreachable];"###⟩
  | .search => ⟨[],
      r###"_184 = core::str::<impl str>::rfind::<&str>(copy _185, const TIMING_PLACEHOLDER) -> [return: bb116, unwind unreachable];"###⟩
  | .branch => ⟨[r###"_187 = discriminant(_184);"###],
      r###"switchInt(move _187) -> [1: bb117, 0: bb123, otherwise: bb5];"###⟩
  | .timing => ⟨[r###"_188 = copy ((_184 as Some).0: usize);"###,
      r###"_190 = &((_99.7: regexrel::report::Statistics).7: regexrel::report::Timings);"###],
      r###"_189 = render_timing_line(copy _190) -> [return: bb118, unwind unreachable];"###⟩
  | .width => ⟨[r###"_192 = &mut _175;"###,
      r###"_196 = const TIMING_PLACEHOLDER;"###],
      r###"_195 = core::str::<impl str>::len(move _196) -> [return: bb119, unwind unreachable];"###⟩
  | .add => ⟨[r###"_197 = AddWithOverflow(copy _188, copy _195);"###],
      r###"assert(!move (_197.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _188, move _195) -> [success: bb120, unwind unreachable];"###⟩
  | .range => ⟨[r###"_194 = move (_197.0: usize);"###,
      r###"_193 = std::ops::Range::<usize> { start: copy _188, end: move _194 };"###,
      r###"_199 = &_189;"###],
      r###"_198 = <std::string::String as Deref>::deref(copy _199) -> [return: bb121, unwind unreachable];"###⟩
  | .replace => ⟨[],
      r###"_191 = std::string::String::replace_range::<std::ops::Range<usize>>(move _192, move _193, copy _198) -> [return: bb122, unwind unreachable];"###⟩
  | .release => ⟨[],
      r###"drop(_189) -> [return: bb123, unwind unreachable];"###⟩
  | .display => ⟨[r###"_203 = &_175;"###,
      r###"_202 = (move _203,);"###,
      r###"_217 = no_retag copy (_202.0: &std::string::String);"###],
      r###"_205 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _217) -> [return: bb124, unwind unreachable];"###⟩
  | .args => ⟨[r###"_204 = [move _205];"###,
      r###"_206 = const b"\xc0\x00";"###,
      r###"_207 = &_204;"###],
      r###"_201 = Arguments::<'_>::new::<2, 1>(move _206, copy _207) -> [return: bb125, unwind unreachable];"###⟩
  | .emit => ⟨[],
      r###"_200 = std::io::_print(move _201) -> [return: bb126, unwind unreachable];"###⟩

def decodeOp (b : Block) : Option Op :=
  code.find? fun op =>
    b.terminator == op.block.terminator && b.statements == op.block.statements

def decode : List Block → Option (List Op)
  | [] => some []
  | b :: bs => do
    let op ← decodeOp b
    let tail ← decode bs
    return op :: tail

def fragment (b : Body) := (b.blocks.drop 109).take 17

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem body_decoded : decode (fragment cli16620) = some code := by decide +kernel

theorem decode_sound {b : Block} {op : Op} (h : decodeOp b = some op) : b = op.block := by
  have yes := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at yes
  cases b
  cases hb : op.block
  rw [hb] at yes
  exact congrArg₂ Block.mk yes.2 yes.1

theorem fragment_sound {bs : List Block} {ops : List Op} (h : decode bs = some ops) :
    bs = ops.map Op.block := by
  induction bs generalizing ops with
  | nil => simp [decode] at h; simp [← h]
  | cons b bs ih =>
    rw [decode] at h
    obtain ⟨op,got,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail,more,eq⟩ := Option.bind_eq_some_iff.mp rest
    have e : op :: tail = ops := Option.some.inj eq
    rw [← e,List.map_cons,decode_sound got,ih more]

structure Clock where
  start : Nat
  stop : Nat

def Clock.ms (c : Clock) := (c.stop - c.start) / 1000000

structure Input where
  quote : Quote
  stats : Bool
  reply : Reply
  old : Nat
  clock : Clock

structure Local where
  start : Nat := 0
  text : ByteArray := ByteArray.empty
  nanos : Nat := 0
  ms : Nat := 0
  total : Nat := 0
  view : ByteArray := ByteArray.empty
  hit : Option Nat := none
  line : ByteArray := ByteArray.empty
  width : Nat := 0
  endPos : Nat := 0
  frame : ByteArray := ByteArray.empty

def marker := utf (MatchJSON.lit pinnedFinalizer.marker)

def loop (x : Input) : Nat → List Op → Local → Option ByteArray
  | 0, _, _ | _, [], _ => none
  | fuel+1, op :: tail, s =>
    match op with
    | .now => loop x fuel tail {s with start := x.clock.start}
    | .draftText => loop x fuel tail {s with text := utf (draft x.quote x.stats x.reply)}
    | .elapsed => loop x fuel tail {s with nanos := x.clock.stop - s.start}
    | .millis => loop x fuel tail {s with ms := s.nanos / 1000000}
    | .refresh => do
      let p := (metrics x.reply).2.1
      let total ← MatchRelA4ReportLeaves.refreshTotal p s.ms (sum p x.old)
      loop x fuel tail {s with total}
    | .borrow => loop x fuel tail {s with view := s.text}
    | .search => loop x fuel tail {s with hit := MatchBytes.rfind s.view marker}
    | .branch =>
      match s.hit with
      | none => loop x fuel (tail.drop 6) s
      | some _ => loop x fuel tail s
    | .timing =>
      let numbers := timingInputs (metrics x.reply).2.1 s.ms s.total
      loop x fuel tail {s with line := utf (pinnedTimingLine.render numbers)}
    | .width => loop x fuel tail {s with width := marker.size}
    | .add => do
      let i ← s.hit
      if i + s.width < 2^64 then loop x fuel tail {s with endPos := i + s.width} else none
    | .range => loop x fuel tail {s with view := s.line}
    | .replace => do
      let i ← s.hit
      let text ← MatchBytes.replaceRange s.text s.view i s.endPos
      loop x fuel tail {s with text}
    | .release => loop x fuel tail {s with line := ByteArray.empty}
    | .display => loop x fuel tail {s with frame := s.text}
    | .args => loop x fuel tail s
    | .emit => some s.frame

def execute (b : Body) (x : Input) : Option ByteArray := do
  let ops ← decode (fragment b)
  loop x 17 ops {}

def patched (x : Input) (total : Nat) : Option ByteArray :=
  let d := utf (draft x.quote x.stats x.reply)
  let found := MatchBytes.rfind d marker
  match found with
  | none => some d
  | some _ => do
    let i ← found
    if i + marker.size < 2^64 then do
      let j ← found
      let numbers := timingInputs (metrics x.reply).2.1 x.clock.ms total
      let bytes ← MatchBytes.replaceRange d (utf (pinnedTimingLine.render numbers)) j (i + marker.size)
      some bytes
    else none

theorem loop_eq (x : Input) :
    loop x 17 code {} = (do
      let p := (metrics x.reply).2.1
      let total ← MatchRelA4ReportLeaves.refreshTotal p x.clock.ms (sum p x.old)
      patched x total) := by
  simp only [code, loop, patched, Clock.ms, List.drop_succ_cons, List.drop_zero]


theorem patched_eq (x : Input) (total : Nat)
    (address : (utf (draft x.quote x.stats x.reply)).size < 2^64) :
    patched x total = finish (draft x.quote x.stats x.reply)
      (metrics x.reply).2.1 x.clock.ms total := by
  simp only [patched, finish, ← show marker = utf (MatchJSON.lit pinnedFinalizer.marker) from rfl]
  cases found : MatchBytes.rfind (utf (draft x.quote x.stats x.reply)) marker with
  | none => rfl
  | some i =>
    have safe := Nat.lt_of_le_of_lt ((MatchBytes.rfind_some ..).mp found).1.1 address
    simp only [Option.bind_eq_bind, Option.bind_some, ite_eq_left safe]
    cases MatchBytes.replaceRange (utf (draft x.quote x.stats x.reply))
      (utf (pinnedTimingLine.render (timingInputs (metrics x.reply).2.1 x.clock.ms total)))
      i (i + marker.size) <;> rfl

theorem execute_eq (x : Input) (clock : x.clock.ms = (metrics x.reply).2.2)
    (address : (utf (draft x.quote x.stats x.reply)).size < 2^64) :
    execute cli16620 x = run x.quote x.stats x.reply x.old := by
  simp only [execute, body_decoded, Option.bind_eq_bind, Option.bind_some, loop_eq, run,
    fun total => patched_eq x total address, clock]

theorem decoded_source {f : ProcessPin.Files} {p} (ok : ProcessPin.load f = some p)
    (x : Input) (clock : x.clock.ms = (metrics x.reply).2.2)
    (address : (utf (draft x.quote x.stats x.reply)).size < 2^64) (service : QuoteValid x.quote x.reply) :
    ∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧
      cli16620.codeAt (Artifact.rows text) = cli16620.program ∧
      fragment cli16620 = code.map Op.block ∧
      execute cli16620 x = MatchRelG3CliControl.textOutput x.stats x.reply x.old := by
  obtain ⟨t,bytes,bound⟩ := ProcessPin.run_bound ok
  exact ⟨t,bytes,bound.code,fragment_sound body_decoded,
    (execute_eq x clock address).trans (run_service service x.stats x.old)⟩

theorem change_hit_target :
    decodeOp {Op.branch.block with terminator :=
      "switchInt(move _187) -> [1: bb123, 0: bb117, otherwise: bb5];"} = none := by
  decide +kernel

theorem change_stats_flag :
    decodeOp {Op.draftText.block with statements := ["_176 = &_99;", "_177 = copy (_1.6: bool);"]} =
      none := by
  decide +kernel

end RegexRel.SourceMatch.TextOut.Machine
