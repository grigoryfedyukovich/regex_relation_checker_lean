module

public import RegexRel.SourceMatch.Trust.Compiler

/-! Typed continuations for the normal MIR of Builder::repeat. Each
constructor is a block-entry liveness slice: moving a register transfers
its value to the next slice, and a later block has no field for an
expired temporary. The mutable receiver is threaded through each call. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RepeatBlocks

open RustAstAdapter (Expr)
open RustNfaArena (Arena Nfa Resources)
open RustNfaBuilderLists (Builder)
open RustNfaBuilderPrimitives (allocate appendEpsilon)
open RustNfaBuilderBoundedRepeat (RepeatOutput)

set_option maxHeartbeats 3000000

structure Program where
  normal : List (Nat × Nat)
  requiredNext : Compiler.Branch
  maximum : Compiler.Branch
  optionalNext : Compiler.Branch
  last : Compiler.Branch
  requiredFrom : Compiler.Endpoint
  requiredTo : Compiler.Endpoint
  requiredFinish : Compiler.Endpoint
  optionalTo : Compiler.Endpoint
  optionalLeave : Compiler.Endpoint
  backFrom : Compiler.Endpoint
  backTo : Compiler.Endpoint
  starEnter : Compiler.Endpoint
  starLeave : Compiler.Endpoint
  starBackFrom : Compiler.Endpoint
  starBackTo : Compiler.Endpoint
  deriving DecidableEq

def canonical : Program :=
  ⟨[(0,1),(1,2),(2,3),(3,4),(6,8),(8,9),(9,3),(10,22),(11,12),(12,13),(13,14),
     (15,17),(16,32),(17,18),(18,19),(19,20),(20,21),(21,13),(23,27),(24,25),
     (25,26),(26,32),(27,28),(28,29),(29,30),(30,31),(31,32)],
    ⟨[(0,7),(1,6)],5⟩,⟨[(0,10),(1,11)],5⟩,⟨[(0,16),(1,15)],5⟩,⟨[(0,23),(1,24)],5⟩,
    .exit,.entry,.exit,.entry,.exit,.exit,.entry,.entry,.exit,.exit,.entry⟩

/-- A range retains its lower endpoint and remaining iteration count.
The next item is the original Rust usize index. -/
structure Range where
  start : Nat
  remaining : Nat

def Range.ofBounds (start stop : Nat) : Range := ⟨start,stop-start⟩

def Range.next (range : Range) : Option Nat × Range :=
  match range.remaining with
  | 0 => (none,range)
  | n+1 => (some range.start,⟨range.start+1,n⟩)

structure Required where
  out : Nfa
  last : Option RustNfaBuilderBoundedRepeat.Fragment
  minimum : Nat
  maximum : Option Nat

def Required.output (s : Required) : RepeatOutput := ⟨s.out,s.last⟩

def port (proj : Compiler.Endpoint) (g : Nfa) : Nat := proj.pick g.start g.accept
def ports (g : Nfa) : RustNfaBuilderBoundedRepeat.Fragment := ⟨g.start,g.accept⟩

/-- Only register values available at the block entry are carried across
a call edge. For example, r3 owns _9, r4 has the updated _9 and _10,
and r8 has the newly returned _13 and the pre-call result endpoints. -/
inductive Frame where
  | r0 (arena : Arena) (min : Nat) (max : Option Nat)
  | r1 (out : Nfa) (min : Nat) (max : Option Nat)
  | r2 (ctx : Required) (_7 : Range)
  | r3 (ctx : Required) (_9 : Range)
  | r4 (ctx : Required) (_9 : Range) (_10 : Option Nat)
  | r6 (ctx : Required) (_9 : Range)
  | r7 (ctx : Required)
  | r8 (ctx : Required) (_9 : Range) (_13 : Nfa)
  | r9 (ctx : Required) (_9 : Range) (_13 : Nfa) (receiver : Arena)
  | r10 (ctx : Required)
  | r11 (ctx : Required)
  | r12 (out : Nfa) (_21 : Range)
  | r13 (out : Nfa) (_23 : Range)
  | r14 (out : Nfa) (_23 : Range) (_24 : Option Nat)
  | r15 (out : Nfa) (_23 : Range)
  | r16 (out : Nfa)
  | r17 (out : Nfa) (_23 : Range) (_27 : Nat) (receiver : Arena)
  | r18 (out : Nfa) (_23 : Range) (_27 : Nat) (_28 : Nfa)
  | r19 (out : Nfa) (_23 : Range) (_27 : Nat) (_28 : Nfa) (receiver : Arena)
  | r20 (out : Nfa) (_23 : Range) (_27 : Nat) (_28 : Nfa) (receiver : Arena)
  | r21 (out : Nfa) (_23 : Range) (_27 : Nat) (receiver : Arena)
  | r22 (ctx : Required) (_36 : Nat) (receiver : Arena)
  | r23 (out : Nfa) (_36 : Nat) (receiver : Arena)
  | r24 (ctx : Required) (_36 : Nat) (receiver : Arena)
  | r25 (out : Nfa) (_36 : Nat) (_38 : RustNfaBuilderBoundedRepeat.Fragment) (receiver : Arena)
  | r26 (out : Nfa) (_36 : Nat) (receiver : Arena)
  | r27 (out : Nfa) (_36 : Nat) (_44 : Nfa)
  | r28 (out : Nfa) (_36 : Nat) (_44 : Nfa) (receiver : Arena)
  | r29 (out : Nfa) (_36 : Nat) (_44 : Nfa) (receiver : Arena)
  | r30 (out : Nfa) (_36 : Nat) (_44 : Nfa) (receiver : Arena)
  | r31 (out : Nfa) (_36 : Nat) (receiver : Arena)
  | r32 (_0 : Nfa)

def Frame.pc : Frame → Nat
  | .r0 .. => 0 | .r1 .. => 1 | .r2 .. => 2 | .r3 .. => 3 | .r4 .. => 4
  | .r6 .. => 6 | .r7 .. => 7 | .r8 .. => 8 | .r9 .. => 9 | .r10 .. => 10
  | .r11 .. => 11 | .r12 .. => 12 | .r13 .. => 13 | .r14 .. => 14 | .r15 .. => 15
  | .r16 .. => 16 | .r17 .. => 17 | .r18 .. => 18 | .r19 .. => 19 | .r20 .. => 20
  | .r21 .. => 21 | .r22 .. => 22 | .r23 .. => 23 | .r24 .. => 24 | .r25 .. => 25
  | .r26 .. => 26 | .r27 .. => 27 | .r28 .. => 28 | .r29 .. => 29 | .r30 .. => 30
  | .r31 .. => 31 | .r32 .. => 32

def jump (p : Program) (pc : Nat) (next : Frame) : Option Frame :=
  if p.normal.lookup pc = some next.pc then some next else none

def branch (selector : Compiler.Branch) (tag : Bool) (next : Frame) : Option Frame :=
  if selector.boolean tag = next.pc then some next else none

def install (out : Nfa) (receiver : Arena) (finish : Nat) : Nfa :=
  ⟨receiver,out.start,finish⟩

/-- Calls return their updated receiver to the continuation named by the
decoded terminator. Range::next works on the live, locally borrowed range.
Register projections in each block are evaluated before suspension. -/
def step (p : Program) (build : Builder) (r : Resources) (body : Expr) : Frame → Option Frame
  | .r0 arena min max => do
    let out ← Compiler.atom Compiler.canonical r arena .epsilon
    jump p 0 (.r1 out min max)
  | .r1 out min max => jump p 1 (.r2 ⟨out,none,min,max⟩ (Range.ofBounds 0 min))
  | .r2 ctx iter => jump p 2 (.r3 ctx iter)
  | .r3 ctx iter =>
    let (value,updated) := iter.next
    jump p 3 (.r4 ctx updated value)
  | .r4 ctx iter value =>
    match value with
    | none => branch p.requiredNext false (.r7 ctx)
    | some _ => branch p.requiredNext true (.r6 ctx iter)
  | .r6 ctx iter => do
    let copied ← build r ctx.out.states body
    jump p 6 (.r8 ctx iter copied)
  | .r7 ctx =>
    match ctx.maximum with
    | none => branch p.maximum false (.r10 ctx)
    | some _ => branch p.maximum true (.r11 ctx)
  | .r8 ctx iter copied => do
    let receiver ← appendEpsilon r copied.states (port p.requiredFrom ctx.out) (port p.requiredTo copied)
    jump p 8 (.r9 ctx iter copied receiver)
  | .r9 ctx iter copied receiver =>
    let out := install ctx.out receiver (port p.requiredFinish copied)
    jump p 9 (.r3 {ctx with out, last := some (ports copied)} iter)
  | .r10 ctx => do
    let (finish,receiver) ← allocate r ctx.out.states
    jump p 10 (.r22 ctx finish receiver)
  | .r11 ctx => do
    let max ← ctx.maximum
    jump p 11 (.r12 ctx.out (Range.ofBounds ctx.minimum max))
  | .r12 out iter => jump p 12 (.r13 out iter)
  | .r13 out iter =>
    let (value,updated) := iter.next
    jump p 13 (.r14 out updated value)
  | .r14 out iter value =>
    match value with
    | none => branch p.optionalNext false (.r16 out)
    | some _ => branch p.optionalNext true (.r15 out iter)
  | .r15 out iter => do
    let (finish,receiver) ← allocate r out.states
    jump p 15 (.r17 out iter finish receiver)
  | .r16 out => jump p 16 (.r32 out)
  | .r17 out iter finish receiver => do
    let copied ← build r receiver body
    jump p 17 (.r18 out iter finish copied)
  | .r18 out iter finish copied => do
    let receiver ← appendEpsilon r copied.states out.accept finish
    jump p 18 (.r19 out iter finish copied receiver)
  | .r19 out iter finish copied receiver => do
    let next ← appendEpsilon r receiver out.accept (port p.optionalTo copied)
    jump p 19 (.r20 out iter finish copied next)
  | .r20 out iter finish copied receiver => do
    let next ← appendEpsilon r receiver (port p.optionalLeave copied) finish
    jump p 20 (.r21 out iter finish next)
  | .r21 out iter finish receiver => jump p 21 (.r13 (install out receiver finish) iter)
  | .r22 ctx finish receiver =>
    match ctx.last with
    | none => branch p.last false (.r23 ctx.out finish receiver)
    | some _ => branch p.last true (.r24 ctx finish receiver)
  | .r23 out finish receiver => do
    let copied ← build r receiver body
    jump p 23 (.r27 out finish copied)
  | .r24 ctx finish receiver => do
    let last ← ctx.last
    let next ← appendEpsilon r receiver ctx.out.accept finish
    jump p 24 (.r25 ctx.out finish last next)
  | .r25 out finish last receiver => do
    let next ← appendEpsilon r receiver (p.backFrom.pick last.entry last.exit)
      (p.backTo.pick last.entry last.exit)
    jump p 25 (.r26 out finish next)
  | .r26 out finish receiver => jump p 26 (.r32 (install out receiver finish))
  | .r27 out finish copied => do
    let next ← appendEpsilon r copied.states out.accept finish
    jump p 27 (.r28 out finish copied next)
  | .r28 out finish copied receiver => do
    let next ← appendEpsilon r receiver out.accept (port p.starEnter copied)
    jump p 28 (.r29 out finish copied next)
  | .r29 out finish copied receiver => do
    let next ← appendEpsilon r receiver (port p.starLeave copied) finish
    jump p 29 (.r30 out finish copied next)
  | .r30 out finish copied receiver => do
    let next ← appendEpsilon r receiver (port p.starBackFrom copied) (port p.starBackTo copied)
    jump p 30 (.r31 out finish next)
  | .r31 out finish receiver => jump p 31 (.r32 (install out receiver finish))
  | .r32 _ => none

def advance (p : Program) (build : Builder) (r : Resources) (body : Expr) : Frame → Option Frame
  | frame@(.r32 _) => some frame
  | frame => step p build r body frame

def follow (p : Program) (build : Builder) (r : Resources) (body : Expr) : Nat → Frame → Option Frame
  | 0, frame => some frame
  | fuel+1, frame => (advance p build r body frame).bind (follow p build r body fuel)

def Frame.result : Frame → Option Nfa
  | .r32 out => some out
  | _ => none

def exec (p : Program) (build : Builder) (r : Resources) (body : Expr)
    (fuel : Nat) (frame : Frame) : Option Nfa :=
  (follow p build r body fuel frame).bind Frame.result

theorem follow_prefix (p : Program) (build : Builder) (r : Resources) (body : Expr)
    (fuel count : Nat) (frame : Frame) :
    follow p build r body (fuel+count) frame =
      (follow p build r body count frame).bind (follow p build r body fuel) := by
  induction count generalizing frame with
  | zero => rfl
  | succ n ih =>
    simp only [follow,Option.bind_assoc]
    congr 1
    funext next
    exact ih next

theorem exec_prefix (p : Program) (build : Builder) (r : Resources) (body : Expr)
    (fuel count : Nat) (frame : Frame) :
    exec p build r body (fuel+count) frame =
      (follow p build r body count frame).bind (exec p build r body fuel) := by
  unfold exec
  rw [follow_prefix, Option.bind_assoc]

theorem follow_return (p : Program) (build : Builder) (r : Resources) (body : Expr)
    (fuel : Nat) (out : Nfa) : follow p build r body fuel (.r32 out) = some (.r32 out) := by
  induction fuel with
  | zero => rfl
  | succ n ih => exact ih

theorem exec_return (p : Program) (build : Builder) (r : Resources) (body : Expr)
    (fuel : Nat) (out : Nfa) : exec p build r body fuel (.r32 out) = some out := by
  simp only [exec,follow_return,Option.bind_some,Frame.result]


def run (p : Program) (build : Builder) (r : Resources) (arena : Arena) (body : Expr)
    (minimum : Nat) (maximum : Option Nat) : Option Nfa :=
  match maximum with
  | some upper =>
    if minimum ≤ upper then
      exec p build r body (5*minimum + 8*(upper-minimum) + 12) (.r0 arena minimum maximum)
    else none
  | none =>
    exec p build r body (5*minimum + 15) (.r0 arena minimum maximum)

/-- All 33 normal block templates are required. This also binds the
otherwise arm to bb5, whose terminator is unreachable. -/
def sites : Compiler.Sites := ⟨52661,
  "fn nfa::<impl at src/nfa.rs:150:1: 150:13>::repeat(_1: &mut nfa::Builder, _2: &Expr, _3: usize, _4: std::option::Option<usize>) -> Fragment {", [
  ⟨0,r###"        _5 = nfa::Builder::empty(copy _1) -> [return: bb1, unwind unreachable];
"###⟩,
  ⟨1,r###"        _6 = std::option::Option::<Fragment>::None;
        _8 = std::ops::Range::<usize> { start: const 0_usize, end: copy _3 };
        _7 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _8) -> [return: bb2, unwind unreachable];
"###⟩,
  ⟨2,r###"        _9 = move _7;
        goto -> bb3;
"###⟩,
  ⟨3,r###"        _11 = &mut _9;
        _10 = <std::ops::Range<usize> as Iterator>::next(copy _11) -> [return: bb4, unwind unreachable];
"###⟩,
  ⟨4,r###"        _12 = discriminant(_10);
        switchInt(move _12) -> [0: bb7, 1: bb6, otherwise: bb5];
"###⟩,
  ⟨5,r###"        unreachable;
"###⟩,
  ⟨6,r###"        _13 = nfa::Builder::build(copy _1, copy _2) -> [return: bb8, unwind unreachable];
"###⟩,
  ⟨7,r###"        _19 = discriminant(_4);
        switchInt(move _19) -> [0: bb10, 1: bb11, otherwise: bb5];
"###⟩,
  ⟨8,r###"        _15 = copy (_5.1: usize);
        _16 = copy (_13.0: usize);
        _14 = nfa::Builder::epsilon(copy _1, move _15, move _16) -> [return: bb9, unwind unreachable];
"###⟩,
  ⟨9,r###"        _17 = copy (_13.1: usize);
        (_5.1: usize) = move _17;
        _18 = std::option::Option::<Fragment>::Some(copy _13);
        _6 = move _18;
        goto -> bb3;
"###⟩,
  ⟨10,r###"        _36 = nfa::Builder::state(copy _1) -> [return: bb22, unwind unreachable];
"###⟩,
  ⟨11,r###"        _20 = copy ((_4 as Some).0: usize);
        _22 = std::ops::Range::<usize> { start: copy _3, end: copy _20 };
        _21 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _22) -> [return: bb12, unwind unreachable];
"###⟩,
  ⟨12,r###"        _23 = move _21;
        goto -> bb13;
"###⟩,
  ⟨13,r###"        _25 = &mut _23;
        _24 = <std::ops::Range<usize> as Iterator>::next(copy _25) -> [return: bb14, unwind unreachable];
"###⟩,
  ⟨14,r###"        _26 = discriminant(_24);
        switchInt(move _26) -> [0: bb16, 1: bb15, otherwise: bb5];
"###⟩,
  ⟨15,r###"        _27 = nfa::Builder::state(copy _1) -> [return: bb17, unwind unreachable];
"###⟩,
  ⟨16,r###"        _0 = copy _5;
        goto -> bb32;
"###⟩,
  ⟨17,r###"        _28 = nfa::Builder::build(copy _1, copy _2) -> [return: bb18, unwind unreachable];
"###⟩,
  ⟨18,r###"        _30 = copy (_5.1: usize);
        _29 = nfa::Builder::epsilon(copy _1, move _30, copy _27) -> [return: bb19, unwind unreachable];
"###⟩,
  ⟨19,r###"        _32 = copy (_5.1: usize);
        _33 = copy (_28.0: usize);
        _31 = nfa::Builder::epsilon(copy _1, move _32, move _33) -> [return: bb20, unwind unreachable];
"###⟩,
  ⟨20,r###"        _35 = copy (_28.1: usize);
        _34 = nfa::Builder::epsilon(copy _1, move _35, copy _27) -> [return: bb21, unwind unreachable];
"###⟩,
  ⟨21,r###"        (_5.1: usize) = copy _27;
        goto -> bb13;
"###⟩,
  ⟨22,r###"        _37 = discriminant(_6);
        switchInt(move _37) -> [0: bb23, 1: bb24, otherwise: bb5];
"###⟩,
  ⟨23,r###"        _44 = nfa::Builder::build(copy _1, copy _2) -> [return: bb27, unwind unreachable];
"###⟩,
  ⟨24,r###"        _38 = copy ((_6 as Some).0: nfa::Fragment);
        _40 = copy (_5.1: usize);
        _39 = nfa::Builder::epsilon(copy _1, move _40, copy _36) -> [return: bb25, unwind unreachable];
"###⟩,
  ⟨25,r###"        _42 = copy (_38.1: usize);
        _43 = copy (_38.0: usize);
        _41 = nfa::Builder::epsilon(copy _1, move _42, move _43) -> [return: bb26, unwind unreachable];
"###⟩,
  ⟨26,r###"        (_5.1: usize) = copy _36;
        _0 = copy _5;
        goto -> bb32;
"###⟩,
  ⟨27,r###"        _46 = copy (_5.1: usize);
        _45 = nfa::Builder::epsilon(copy _1, move _46, copy _36) -> [return: bb28, unwind unreachable];
"###⟩,
  ⟨28,r###"        _48 = copy (_5.1: usize);
        _49 = copy (_44.0: usize);
        _47 = nfa::Builder::epsilon(copy _1, move _48, move _49) -> [return: bb29, unwind unreachable];
"###⟩,
  ⟨29,r###"        _51 = copy (_44.1: usize);
        _50 = nfa::Builder::epsilon(copy _1, move _51, copy _36) -> [return: bb30, unwind unreachable];
"###⟩,
  ⟨30,r###"        _53 = copy (_44.1: usize);
        _54 = copy (_44.0: usize);
        _52 = nfa::Builder::epsilon(copy _1, move _53, move _54) -> [return: bb31, unwind unreachable];
"###⟩,
  ⟨31,r###"        (_5.1: usize) = copy _36;
        _0 = copy _5;
        goto -> bb32;
"###⟩,
  ⟨32,r###"        return;
"###⟩
  ]⟩

def decode (mir : String) : Option Program :=
  (sites.capture (SourceMatch.Artifact.rows mir)).map (fun _ => canonical)

theorem admitted {mir : String} {p : Program} (ok : decode mir = some p) : p = canonical := by
  unfold decode at ok
  obtain ⟨_,_,same⟩ := Option.map_eq_some_iff.mp ok
  exact same.symm

section BlockSegments

variable (build : Builder) (r : Resources) (body : Expr)

private theorem entry_blocks (arena : Arena) (minimum : Nat) (maximum : Option Nat) :
    follow canonical build r body 3 (.r0 arena minimum maximum) =
      (Compiler.atom Compiler.canonical r arena .epsilon).map fun out =>
        .r3 ⟨out,none,minimum,maximum⟩ ⟨0,minimum⟩ := by
  simp [follow,advance,step,jump,canonical,Frame.pc,Range.ofBounds]
  cases Compiler.atom Compiler.canonical r arena .epsilon <;> rfl

private theorem required_finished (ctx : Required) (start : Nat) :
    follow canonical build r body 2 (.r3 ctx ⟨start,0⟩) = some (.r7 ctx) := by
  rfl

private theorem advance_3 (ctx : Required) (start n : Nat) :
    advance canonical build r body (.r3 ctx ⟨start,n+1⟩) =
    some (.r4 ctx ⟨start+1,n⟩ (some start)) := rfl

private theorem advance_4 (ctx : Required) (iter : Range) (item : Nat) :
    advance canonical build r body (.r4 ctx iter (some item)) =
    some (.r6 ctx iter) := rfl

private theorem advance_6 (ctx : Required) (iter : Range) :
    advance canonical build r body (.r6 ctx iter) =
    (build r ctx.out.states body).bind fun copied => some (.r8 ctx iter copied) := rfl

private theorem advance_8 (ctx : Required) (iter : Range) (copied : Nfa) :
    advance canonical build r body (.r8 ctx iter copied) =
    (appendEpsilon r copied.states ctx.out.accept copied.start).bind fun receiver =>
      some (.r9 ctx iter copied receiver) := rfl

private theorem advance_9 (ctx : Required) (iter : Range) (copied : Nfa) (receiver : Arena) :
    advance canonical build r body (.r9 ctx iter copied receiver) =
    some (.r3 {ctx with out := install ctx.out receiver copied.accept, last := some (ports copied)} iter) := rfl

private theorem required_block_step (ctx : Required) (start n : Nat) :
    follow canonical build r body 5 (.r3 ctx ⟨start,n+1⟩) =
      (do
        let child ← build r ctx.out.states body
        let receiver ← appendEpsilon r child.states ctx.out.accept child.start
        pure (.r3 {ctx with out := install ctx.out receiver child.accept,last := some (ports child)}
          ⟨start+1,n⟩)) := by
  simp only [follow,advance_3,advance_4,advance_6,advance_8,advance_9,
    Option.bind_some,Option.bind_assoc,Bind.bind,Pure.pure]

private theorem optional_finished (out : Nfa) (start : Nat) :
    follow canonical build r body 3 (.r13 out ⟨start,0⟩) = some (.r32 out) := by
  rfl

private theorem advance_13 (out : Nfa) (start n : Nat) :
    advance canonical build r body (.r13 out ⟨start,n+1⟩) =
    some (.r14 out ⟨start+1,n⟩ (some start)) := rfl

private theorem advance_14 (out : Nfa) (iter : Range) (item : Nat) :
    advance canonical build r body (.r14 out iter (some item)) =
    some (.r15 out iter) := rfl

private theorem advance_15 (out : Nfa) (iter : Range) :
    advance canonical build r body (.r15 out iter) =
    (allocate r out.states).bind fun (finish,receiver) => some (.r17 out iter finish receiver) := rfl

private theorem advance_17 (out : Nfa) (iter : Range) (finish : Nat) (receiver : Arena) :
    advance canonical build r body (.r17 out iter finish receiver) =
    (build r receiver body).bind fun copied => some (.r18 out iter finish copied) := rfl

private theorem advance_18 (out : Nfa) (iter : Range) (finish : Nat) (copied : Nfa) :
    advance canonical build r body (.r18 out iter finish copied) =
    (appendEpsilon r copied.states out.accept finish).bind fun receiver =>
      some (.r19 out iter finish copied receiver) := rfl

private theorem advance_19 (out : Nfa) (iter : Range) (finish : Nat) (copied : Nfa) (receiver : Arena) :
    advance canonical build r body (.r19 out iter finish copied receiver) =
    (appendEpsilon r receiver out.accept copied.start).bind fun next =>
      some (.r20 out iter finish copied next) := rfl

private theorem advance_20 (out : Nfa) (iter : Range) (finish : Nat) (copied : Nfa) (receiver : Arena) :
    advance canonical build r body (.r20 out iter finish copied receiver) =
    (appendEpsilon r receiver copied.accept finish).bind fun next =>
      some (.r21 out iter finish next) := rfl

private theorem advance_21 (out : Nfa) (iter : Range) (finish : Nat) (receiver : Arena) :
    advance canonical build r body (.r21 out iter finish receiver) =
    some (.r13 (install out receiver finish) iter) := rfl

private theorem optional_block_step (out : Nfa) (start n : Nat) :
    follow canonical build r body 8 (.r13 out ⟨start,n+1⟩) =
      (Compiler.optionalOne Compiler.canonical build r body out).map (fun next => .r13 next ⟨start+1,n⟩) := by
  simp only [follow,advance_13,advance_14,advance_15,advance_17,advance_18,
    advance_19,advance_20,advance_21,Option.bind_some,Option.bind_assoc,Bind.bind,Pure.pure,
    Compiler.optionalOne,Option.map_bind,Function.comp_apply,Option.map_some]
  rfl

private theorem finite_entry (out : Nfa) (last : Option RustNfaBuilderBoundedRepeat.Fragment)
    (minimum maximum : Nat) :
    follow canonical build r body 3 (.r7 ⟨out,last,minimum,some maximum⟩) =
      some (.r13 out ⟨minimum,maximum-minimum⟩) := rfl

private theorem advance_7 (out : Nfa) (last : Option RustNfaBuilderBoundedRepeat.Fragment) (minimum : Nat) :
    advance canonical build r body (.r7 ⟨out,last,minimum,none⟩) =
    some (.r10 ⟨out,last,minimum,none⟩) := rfl

private theorem advance_10 (ctx : Required) :
    advance canonical build r body (.r10 ctx) =
    (allocate r ctx.out.states).bind fun (finish,receiver) => some (.r22 ctx finish receiver) := rfl

private theorem advance_22_none (out : Nfa) (minimum finish : Nat) (receiver : Arena) :
    advance canonical build r body (.r22 ⟨out,none,minimum,none⟩ finish receiver) =
    some (.r23 out finish receiver) := rfl

private theorem advance_22_some (out : Nfa) (last : RustNfaBuilderBoundedRepeat.Fragment) (minimum finish : Nat) (receiver : Arena) :
    advance canonical build r body (.r22 ⟨out,some last,minimum,none⟩ finish receiver) =
    some (.r24 ⟨out,some last,minimum,none⟩ finish receiver) := rfl

private theorem advance_23 (out : Nfa) (finish : Nat) (receiver : Arena) :
    advance canonical build r body (.r23 out finish receiver) =
    (build r receiver body).bind fun copied => some (.r27 out finish copied) := rfl

private theorem advance_24 (out : Nfa) (last : RustNfaBuilderBoundedRepeat.Fragment) (minimum finish : Nat) (receiver : Arena) :
    advance canonical build r body (.r24 ⟨out,some last,minimum,none⟩ finish receiver) =
    (appendEpsilon r receiver out.accept finish).bind fun next => some (.r25 out finish last next) := rfl

private theorem advance_25 (out : Nfa) (last : RustNfaBuilderBoundedRepeat.Fragment) (finish : Nat) (receiver : Arena) :
    advance canonical build r body (.r25 out finish last receiver) =
    (appendEpsilon r receiver last.exit last.entry).bind fun next => some (.r26 out finish next) := rfl

private theorem advance_26 (out : Nfa) (finish : Nat) (receiver : Arena) :
    advance canonical build r body (.r26 out finish receiver) =
    some (.r32 (install out receiver finish)) := rfl

private theorem advance_27 (out : Nfa) (finish : Nat) (copied : Nfa) :
    advance canonical build r body (.r27 out finish copied) =
    (appendEpsilon r copied.states out.accept finish).bind fun next => some (.r28 out finish copied next) := rfl

private theorem advance_28 (out : Nfa) (finish : Nat) (copied : Nfa) (receiver : Arena) :
    advance canonical build r body (.r28 out finish copied receiver) =
    (appendEpsilon r receiver out.accept copied.start).bind fun next => some (.r29 out finish copied next) := rfl

private theorem advance_29 (out : Nfa) (finish : Nat) (copied : Nfa) (receiver : Arena) :
    advance canonical build r body (.r29 out finish copied receiver) =
    (appendEpsilon r receiver copied.accept finish).bind fun next => some (.r30 out finish copied next) := rfl

private theorem advance_30 (out : Nfa) (finish : Nat) (copied : Nfa) (receiver : Arena) :
    advance canonical build r body (.r30 out finish copied receiver) =
    (appendEpsilon r receiver copied.accept copied.start).bind fun next => some (.r31 out finish next) := rfl

private theorem advance_31 (out : Nfa) (finish : Nat) (receiver : Arena) :
    advance canonical build r body (.r31 out finish receiver) =
    some (.r32 (install out receiver finish)) := rfl

private theorem unbounded_blocks (out : Nfa) (last : Option RustNfaBuilderBoundedRepeat.Fragment)
    (minimum : Nat) :
    exec canonical build r body 10 (.r7 ⟨out,last,minimum,none⟩) =
      Compiler.unbounded Compiler.canonical build r body ⟨out,last⟩ := by
  cases last <;>
    simp only [exec, follow, advance_7, advance_10, advance_22_none, advance_22_some,
      advance_23, advance_24, advance_25, advance_26, advance_27, advance_28, advance_29,
      advance_30, advance_31, Option.bind_some, Option.bind_assoc, Bind.bind, Pure.pure,
      Compiler.unbounded, Frame.result] <;> rfl

private theorem follow_required (n start : Nat) (ctx : Required) :
    follow canonical build r body (2+5*n) (.r3 ctx ⟨start,n⟩) =
      (Compiler.required Compiler.canonical build r body n ctx.out ctx.last).map
        (fun next => .r7 ⟨next.output,next.lastRequired,ctx.minimum,ctx.maximum⟩) := by
  induction n generalizing start ctx with
  | zero =>
    rw [required_finished]
    cases ctx
    rfl
  | succ n ih =>
    rw [show 2+5*(n+1) = (2+5*n)+5 by omega, follow_prefix, required_block_step,
      Compiler.required]
    simp only [show Compiler.canonical.requiredCopies.select 1 = 6 by rfl, ↓reduceIte,
      Bind.bind, Pure.pure, Option.bind_assoc, Option.map_bind, Function.comp_apply,
      Option.bind_some, ih]
    rfl

private theorem follow_optional (n start : Nat) (out : Nfa) :
    follow canonical build r body (3+8*n) (.r13 out ⟨start,n⟩) =
      (Compiler.optional Compiler.canonical build r body n out).map Frame.r32 := by
  induction n generalizing start out with
  | zero =>
    rw [optional_finished]
    rfl
  | succ n ih =>
    rw [show 3+8*(n+1) = (3+8*n)+8 by omega, follow_prefix, optional_block_step,
      Compiler.optional]
    simp only [show Compiler.canonical.optionalCopies.select 1 = 15 by rfl, ↓reduceIte,
      Bind.bind, Option.map_bind, Function.comp_apply, Option.bind_map, ih]

private theorem exec_entry_required (arena : Arena) (minimum fuel : Nat) (maximum : Option Nat) :
    exec canonical build r body (fuel + (2+5*minimum) + 3) (.r0 arena minimum maximum) =
      (do
        let initial ← Compiler.atom Compiler.canonical r arena .epsilon
        let mandatory ← Compiler.required Compiler.canonical build r body minimum initial none
        exec canonical build r body fuel
          (.r7 ⟨mandatory.output,mandatory.lastRequired,minimum,maximum⟩)) := by
  rw [exec_prefix, entry_blocks]
  simp only [Bind.bind, Option.bind_map, Function.comp_apply, exec_prefix, follow_required]

private theorem exec_finite (out : Nfa) (last : Option RustNfaBuilderBoundedRepeat.Fragment)
    (minimum maximum : Nat) :
    exec canonical build r body (7+8*(maximum-minimum)) (.r7 ⟨out,last,minimum,some maximum⟩) =
      Compiler.optional Compiler.canonical build r body (maximum-minimum) out := by
  rw [show 7+8*(maximum-minimum) = 1+(3+8*(maximum-minimum))+3 by omega,
    exec_prefix, finite_entry, Option.bind_some, exec_prefix, follow_optional,
    Option.bind_map]
  simp only [Function.comp_apply, exec_return]
  cases Compiler.optional Compiler.canonical build r body (maximum-minimum) out <;> rfl

/-- Executing the typed MIR continuations gives the compiler repeat result,
including failure propagation from any call and invalid finite bounds. -/
theorem run_exact (build : Builder) (r : Resources) (arena : Arena) (body : Expr)
    (minimum : Nat) (maximum : Option Nat) :
    run canonical build r arena body minimum maximum =
      Compiler.repeatExpr Compiler.canonical build r arena body minimum maximum := by
  cases maximum with
  | none =>
    change exec canonical build r body (5*minimum+15) (.r0 arena minimum none) = _
    rw [show 5*minimum+15 = 10+(2+5*minimum)+3 by omega, exec_entry_required]
    simp only [unbounded_blocks]
    rfl
  | some upper =>
    change (if minimum ≤ upper then
      exec canonical build r body (5*minimum+8*(upper-minimum)+12)
        (.r0 arena minimum (some upper)) else none) =
      (if minimum ≤ upper then
        (do
          let initial ← Compiler.atom Compiler.canonical r arena .epsilon
          let mandatory ← Compiler.required Compiler.canonical build r body minimum initial none
          Compiler.optional Compiler.canonical build r body (upper-minimum) mandatory.output)
        else none)
    rw [show 5*minimum+8*(upper-minimum)+12 = (7+8*(upper-minimum))+(2+5*minimum)+3 by omega,
      exec_entry_required]
    simp only [exec_finite]

end BlockSegments

/-- A successful repeat-block decode supplies the executable program whose
execution agrees with the canonical compiler. -/
theorem run_from_exact {mir : String} {program : Program} (checked : decode mir = some program)
    (build : Builder) (r : Resources) (arena : Arena) (body : Expr)
    (minimum : Nat) (maximum : Option Nat) :
    run program build r arena body minimum maximum =
      Compiler.repeatExpr Compiler.canonical build r arena body minimum maximum := by
  rw [admitted checked]
  exact run_exact build r arena body minimum maximum

end RegexRel.SourceMatch.Trust.RepeatBlocks
