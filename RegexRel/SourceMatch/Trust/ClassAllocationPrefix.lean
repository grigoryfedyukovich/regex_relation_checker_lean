module

public import RegexRel.SourceMatch.Trust.ClassAllocation

/-! Bracket scanning preserves completed members on a later fault. The two
class union calls consume raw Rust interval vectors. In particular,
`from_interval` constructs one interval spanning its endpoints, including
any intervening surrogate code points. Alphabet projection belongs to
the closing clip or complement, after the union reservations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassAllocationPrefix

open ClassAllocation (Request Refusal request)
open MatchRelB2MirEndpoint (Address)
open ParserSites (Fault Result abortAt)
open RecursiveCleanup (Run)
open RegexSourceLanguage (Policy ClassItem)
open RustParserClass (ClassWalk)
open RustParserStream (sourceSpan)

open PublicPin (pin29421 pin29484 pin58163)

def operandCalls (image : List String) : Option (List String) := do
  let atom ← RecursiveCleanup.readBody image pin58163
  let singleton ← RecursiveCleanup.readBody image pin29421
  let range ← RecursiveCleanup.readBody image pin29484
  return [ (← atom[0]?).terminator, (← singleton[1]?).terminator,
    (← range[1]?).terminator, (← range[6]?).terminator, (← range[3]?).terminator ]

def expectedCalls : List String :=
  ["_3 = CharSet::singleton(copy _1) -> [return: bb1, unwind unreachable];",
   "_5 = Interval::new(copy _2, copy _2) -> [return: bb2, unwind unreachable];",
   "_5 = Interval::new(move _6, move _7) -> [return: bb2, unwind unreachable];",
   "_3 = std::boxed::box_assume_init_into_vec_unsafe::<Interval, 1>(copy _4) -> [return: bb3, unwind unreachable];",
   "_0 = CharSet::from_u32_intervals(move _3) -> [return: bb4, unwind unreachable];"]

def decode (mir : String) : Bool :=
  let rows := Artifact.rows mir
  (operandCalls rows == some expectedCalls) &&
    [pin29421,pin29484,pin58163].all (·.check rows)

theorem decoded_operands {mir : String} (checked : decode mir = true) :
    operandCalls (Artifact.rows mir) = some expectedCalls ∧
      ∀ b ∈ [pin29421,pin29484,pin58163], PublicPin.Bound b (Artifact.rows mir) := by
  unfold decode at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨read,body⟩ := checked
  exact ⟨eq_of_beq read, fun b member => PublicPin.Body.check_iff.mp (List.all_eq_true.mp body b member)⟩

structure Scan where
  members : List (ClassItem × CharClass) := []
  ending : Result Nat
  events : List RecursiveCleanup.Event := []

def Scan.output (scanned : Scan) : Result ClassWalk :=
  scanned.ending.map fun stop => ⟨scanned.members, stop⟩

def Scan.failed (r : Run ClassWalk) : Scan :=
  ⟨[],r.output.map (·.stop),r.events⟩

def Scan.prepend (scanned : Scan) (tok : ClassItem) (value : CharClass)
    (events : List RecursiveCleanup.Event) : Scan :=
  ⟨(tok,value) :: scanned.members,scanned.ending,events ++ scanned.events⟩

theorem Scan.prepend_output (scanned : Scan) (tok : ClassItem) (value : CharClass)
    (events : List RecursiveCleanup.Event) :
    (scanned.prepend tok value events).output =
      scanned.output.map (fun tail => ⟨(tok,value) :: tail.entries,tail.stop⟩) := by
  cases scanned with
  | mk members ending old =>
    cases ending <;> rfl

def walk (p : ClassCleanup.Program) (im : EscapeRoute.Image mir) (policy : Policy)
    (s : ClassRoute.Ready) (start : Nat) : Nat → Bool → Nat → Nat → Scan
  | 0, _, i, _ => ⟨[],.error (ParserSites.bad .unterminatedClass
      (sourceSpan s.state.input start i) "unterminated character class"),[]⟩
  | n + 1, seen, i, count =>
    let prog := im.cls.program
    let cursor := im.cls.cursor.program
    let cfg := ClassRoute.controls im.cls
    let bad := Scan.mk [] (.error (abortAt s.state.input i)) []
    if prog.headPeek = 15 then
      match ClassLoop.head cfg seen (ClassRoute.peek cursor s.state i) with
      | 17 => Scan.failed (ClassCleanup.rejectClass p s.state.input i count []
          (ParserSites.bad .unterminatedClass (sourceSpan s.state.input start i) "unterminated character class"))
      | 19 =>
        match ClassRoute.take cursor s.state i with
        | some (_, next) => if prog.closeBump = 20 then ⟨[],.ok next,[]⟩ else bad
        | none => bad
      | 27 =>
        match ClassRoute.item prog cursor cfg s.state seen i with
        | none =>
          let (fault,temps) := ClassCleanup.incomplete im policy s (!seen) i
          Scan.failed (ClassCleanup.rejectClass p s.state.input i count temps fault)
        | some (tok,k) =>
          let called := ClassCleanup.member im policy s.state.input (!seen) i k tok
          match called.output with
          | .error hit => Scan.failed (ClassCleanup.rejectClass p s.state.input i count called.temporary
              ⟨⟨hit.why,sourceSpan s.state.input i k⟩,hit.output⟩)
          | .ok value =>
            match ClassCleanup.commit p tok count with
            | none => bad
            | some events => (walk p im policy s start n true k (count + 1)).prepend tok value events
      | _ => bad
    else bad

private theorem failed_exact (p : ClassCleanup.Program) (input : String) (i count : Nat)
    (temporaries : List RecursiveCleanup.Owner) (fault : Fault) :
    (ClassCleanup.rejectClass p input i count temporaries fault : Run ClassWalk) =
      ⟨(Scan.failed (ClassCleanup.rejectClass p input i count temporaries fault)).output,
       (Scan.failed (ClassCleanup.rejectClass p input i count temporaries fault)).events⟩ := by
  have returning_exact (released : Option (List RecursiveCleanup.Event)) :
      let r := RecursiveCleanup.returning input i (.error fault : Result ClassWalk) released
      r = ⟨(Scan.failed r).output,(Scan.failed r).events⟩ := by
    cases released <;> rfl
  unfold ClassCleanup.rejectClass
  apply returning_exact

/-- Dropping the retained successes from a faulty scan recovers the original
checked scanner, including its cleanup order. -/
theorem walk_projects (p : ClassCleanup.Program) (im : EscapeRoute.Image mir) (policy : Policy)
    (s : ClassRoute.Ready) (start fuel : Nat) (seen : Bool) (i count : Nat) :
    let scanned := walk p im policy s start fuel seen i count
    ClassCleanup.walk p im policy s start fuel seen i count = ⟨scanned.output,scanned.events⟩ := by
  induction fuel generalizing seen i count with
  | zero => rfl
  | succ n ih =>
    rw [walk, ClassCleanup.walk]
    dsimp only
    by_cases head : im.cls.program.headPeek = 15
    · simp only [head, ite_true]
      generalize ClassLoop.head (ClassRoute.controls im.cls) seen
        (ClassRoute.peek im.cls.cursor.program s.state i) = edge
      by_cases eof : edge = 17
      · subst edge
        exact failed_exact _ _ _ _ _ _
      by_cases close : edge = 19
      · subst edge
        cases ClassRoute.take im.cls.cursor.program s.state i with
        | none => rfl
        | some pulled =>
          obtain ⟨_,next⟩ := pulled
          by_cases good : im.cls.program.closeBump = 20 <;> simp only [good, ite_true, ite_false] <;> rfl
      by_cases item : edge = 27
      · subst edge
        cases ClassRoute.item im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state seen i with
        | none =>
          cases ClassCleanup.incomplete im policy s (!seen) i with
          | mk fault temps => exact failed_exact _ _ _ _ _ _
        | some pair =>
          obtain ⟨tok,k⟩ := pair
          dsimp only
          cases (ClassCleanup.member im policy s.state.input (!seen) i k tok).output with
          | error hit => exact failed_exact _ _ _ _ _ _
          | ok value =>
            cases ClassCleanup.commit p tok count with
            | none => rfl
            | some issued =>
              let scanned := walk p im policy s start n true k (count + 1)
              change (Run.prepend issued
                ((ClassCleanup.walk p im policy s start n true k (count + 1)).map
                  (fun tail => ⟨(tok,value) :: tail.entries,tail.stop⟩))) =
                ⟨(scanned.prepend tok value issued).output,(scanned.prepend tok value issued).events⟩
              rw [ih true k (count + 1), Scan.prepend_output]
              rfl
      · split <;> split <;> first | contradiction | rfl
    · simp only [head, ite_false]
      rfl

structure Bracket where
  inverted : Bool
  scan : Scan

def entries (p : ClassCleanup.Program) (im : EscapeRoute.Image mir) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) : Bracket :=
  match ClassRoute.negate im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state i with
  | none => ⟨false, ⟨[],.error (abortAt s.state.input i),[]⟩⟩
  | some (inverted,j) => ⟨inverted,walk p im policy s i (s.state.input.toList.length + 1) false j 0⟩

def Bracket.output (b : Bracket) : Result (Bool × ClassWalk) :=
  b.scan.output.map (b.inverted, ·)

theorem entries_projects (p : ClassCleanup.Program) (im : EscapeRoute.Image mir) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    let bracket := entries p im policy s i
    ClassCleanup.entries p im policy s i = ⟨bracket.output,bracket.scan.events⟩ := by
  unfold ClassCleanup.entries entries
  cases ClassRoute.negate im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state i with
  | none => rfl
  | some pair =>
    obtain ⟨inverted,j⟩ := pair
    dsimp only
    rw [walk_projects]
    rfl

/-- The Rust range constructor first forms a singleton vector and normalizes
it. The checked scanner has already validated both endpoints and their
order before reaching this arm. A moved shorthand set uses the checked
shorthand constructor and any required complement. -/
def lower (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (entry : ClassItem × CharClass) : Except ShorthandRoute.CallFault (ClassItem × List Interval) :=
  match entry with
  | (tok@(.range _ _), .interval bounds) => .ok (tok,ClassMatch.normalized im.norm [bounds])
  | (tok@(.unit (.raw _)), .interval bounds) => .ok (tok,[bounds])
  | (tok@(.unit (.escaped code)), .interval bounds) =>
    match CharsetMatch.runShorthand im.ops.program im.norm.program im.norm.classes.sh.program
      policy.alphabet (some a.value) code with
    | some (.ok ranges) => .ok (tok,ranges.getD [bounds])
    | some (.error fault) => .error fault
    | none => .error (.inl .allocation)
  | _ => CharsetMatch.lower im a policy entry

theorem raw_singleton (im : CharsetMatch.Image mir) (a : Address) (policy : Policy) (c : Char) :
    lower im a policy (.unit (.raw c),RegexRel.literal c.toNat) =
      .ok (.unit (.raw c),[⟨c.toNat,c.toNat⟩]) := rfl

theorem raw_range (im : CharsetMatch.Image mir) (a : Address) (policy : Policy)
    (x y : RegexSourceLanguage.ClassToken) (r : Interval) :
    lower im a policy (.range x y,.interval r) = .ok (.range x y,[r]) := by
  simp [lower, ClassMatch.normalized_exact, RustCharsetNormalize.normalizeIntervals,
    RustCharsetNormalize.sortIntervals, RustCharsetNormalize.pushMerged]

inductive RefusalSite where
  | operand (fault : ShorthandRoute.CallFault)
  | union (cause : Refusal)
  deriving DecidableEq

abbrev Operand := ClassItem × CharClass
abbrev Step := List Interval → Operand → Except RefusalSite (List Interval × Request)

/-- One request uses the current normalized accumulator, and uses the raw
operand's vector length before either is merged or projected. -/
def step (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (limit : Nat) : Step := fun acc item => do
  let entry ← (lower im.base.base a policy item).mapError .operand
  let (next,_) ← (ClassAllocation.accumulate im.base.base.norm.classes.program limit acc [entry]).mapError .union
  return (next,request entry.1 acc entry.2)

/-- A lowered operand has one checked union demand. With canonical
caller ownership the only reservation refusals are the 64-bit sum check
and the supplied slot limit, in that order. -/
theorem step_exact (im : ClassAllocation.Image mir) (a : Address) (policy : Policy) (limit : Nat)
    (acc incoming : List Interval) (item : Operand) (tok : ClassItem)
    (lowered : lower im.base.base a policy item = .ok (tok,incoming)) :
    let cut := request tok acc incoming
    step im a policy limit acc item =
      if 2^64 ≤ cut.slots then .error (.union (.overflow cut))
      else if limit < cut.slots then .error (.union (.limit cut))
      else .ok (RustCharsetUnion.union RustCharsetPrimitives.u32Max acc incoming,cut) := by
  let cut := request tok acc incoming
  change step im a policy limit acc item = _
  unfold step
  rw [lowered]
  dsimp only [Except.mapError, Bind.bind,Except.bind]
  rw [im.base.base.norm.classes.expected]
  have owners : (ClassCompilation.frame ClassCompilation.canonical tok).1.owned
      (ClassCompilation.frame ClassCompilation.canonical tok).2 = true := by
    cases tok <;> rfl
  change ((ClassAllocation.accumulate ClassCompilation.canonical limit acc [(tok,incoming)]).mapError
    RefusalSite.union >>= _) = _
  rw [ClassAllocation.accumulate]
  change (Except.mapError RefusalSite.union (if !(ClassCompilation.frame ClassCompilation.canonical tok).1.owned
      (ClassCompilation.frame ClassCompilation.canonical tok).2 then _ else _) >>= _) = _
  simp only [owners,Bool.not_true,Bool.false_eq_true,ite_false]
  change (Except.mapError RefusalSite.union (if 2^64 ≤ cut.slots then _ else if limit < cut.slots then _ else _) >>= _) =
    (if 2^64 ≤ cut.slots then .error (.union (.overflow cut))
      else if limit < cut.slots then .error (.union (.limit cut))
      else .ok (RustCharsetUnion.union RustCharsetPrimitives.u32Max acc incoming,cut))
  by_cases wide : 2^64 ≤ cut.slots
  · simp only [wide,ite_true]
    rfl
  · simp only [wide,ite_false]
    by_cases cramped : limit < cut.slots
    · simp only [cramped,ite_true]
      rfl
    · simp only [cramped,ite_false]
      have fits : acc.length + incoming.length < 2^64 := Nat.lt_of_not_ge wide
      rw [show ClassCompilation.canonical.union = MatchRelA3Charset.pinnedUnion by rfl,
        MatchRelA3Charset.pinned_union_exact _ _ fits]
      rfl

structure Meter where
  accepted : List Request
  result : Except RefusalSite (List Interval)

def meter (acquire : Step) : List Interval → List Operand → Meter
  | acc, [] => ⟨[],.ok acc⟩
  | acc, item :: rest =>
    match acquire acc item with
    | .error refusal => ⟨[],.error refusal⟩
    | .ok (next,cut) =>
      let onward := meter acquire next rest
      ⟨cut :: onward.accepted,onward.result⟩

theorem meter_append (acquire : Step) (acc : List Interval) (before after : List Operand)
    (middle : List Interval) (trace : List Request)
    (ran : meter acquire acc before = ⟨trace,.ok middle⟩) :
    meter acquire acc (before ++ after) =
      ⟨trace ++ (meter acquire middle after).accepted,(meter acquire middle after).result⟩ := by
  induction before generalizing acc trace with
  | nil =>
    cases ran
    rfl
  | cons item before ih =>
    rw [meter] at ran
    cases one : acquire acc item with
    | error refusal => rw [one] at ran; cases ran
    | ok success =>
      obtain ⟨next,cut⟩ := success
      rw [one] at ran
      cases tail : meter acquire next before with
      | mk rest result =>
        simp only [tail] at ran
        cases ran
        simp only [List.cons_append, meter, one, ih next rest tail]

/-- A refusal has one exact position in the scanner's ordered item stream.
Its prefix ran to completion, and attempting that item with the prefix's
actual merged accumulator returns the reported refusal. -/
theorem first_refusal (acquire : Step) (acc : List Interval) (items : List Operand)
    (trace : List Request) (refusal : RefusalSite) :
    meter acquire acc items = ⟨trace,.error refusal⟩ ↔
      ∃ before current after middle,
        items = before ++ current :: after ∧
        meter acquire acc before = ⟨trace,.ok middle⟩ ∧
        acquire middle current = .error refusal := by
  constructor
  · intro ran
    induction items generalizing acc trace with
    | nil => cases ran
    | cons item rest ih =>
      rw [meter] at ran
      cases one : acquire acc item with
      | error err =>
        rw [one] at ran
        cases ran
        exact ⟨[],item,rest,acc,rfl,rfl,one⟩
      | ok made =>
        obtain ⟨next,cut⟩ := made
        rw [one] at ran
        cases onward : meter acquire next rest with
        | mk history result =>
          simp only [onward] at ran
          cases ran
          obtain ⟨before,current,after,middle,split,completed,blocked⟩ := ih next history onward
          refine ⟨item :: before,current,after,middle,congrArg (item :: ·) split,?_,blocked⟩
          simp only [meter,one,completed]
  · rintro ⟨before,current,after,middle,rfl,completed,denied⟩
    simp only [meter_append acquire acc before (current :: after) middle trace completed,
      meter,denied,List.append_nil]

private theorem singleton_trace (p : ClassCompilation.Program) (limit : Nat) (acc values next : List Interval)
    (tok : ClassItem) (recorded : List Request)
    (ran : ClassAllocation.accumulate p limit acc [(tok,values)] = .ok (next,recorded)) :
    recorded = [request tok acc values] := by
  let caller := (ClassCompilation.frame p tok).1
  let range := (ClassCompilation.frame p tok).2
  change (if !caller.owned range then _ else _) = _ at ran
  by_cases own : (!caller.owned range) = true
  · rw [ite_eq_left own] at ran
    cases ran
  · rw [ite_eq_right own] at ran
    dsimp only at ran
    by_cases fit : 2 ^ 64 ≤ (request tok acc values).slots
    · rw [ite_eq_left fit] at ran
      cases ran
    · rw [ite_eq_right fit] at ran
      by_cases room : limit < (request tok acc values).slots
      · rw [ite_eq_left room] at ran
        cases ran
      · rw [ite_eq_right room] at ran
        cases merged : p.union.run acc values with
        | error fault => rw [merged] at ran; cases ran
        | ok out =>
          rw [merged] at ran
          have same := Except.ok.inj ran
          exact (congrArg Prod.snd same).symm

theorem step_projects (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (limit : Nat) (acc : List Interval) (item : Operand) (next : List Interval) (cut : Request)
    (ok : step im a policy limit acc item = .ok (next,cut)) :
    ∃ entry, lower im.base.base a policy item = .ok entry ∧
      ClassCompilation.accumulate im.base.base.norm.classes.program acc [entry] = some (.ok next) ∧
      cut = request entry.1 acc entry.2 ∧ cut.slots < 2^64 ∧ cut.slots ≤ limit := by
  unfold step at ok
  cases lowered : lower im.base.base a policy item with
  | error fault => simp [lowered, Except.mapError, Bind.bind, Except.bind] at ok
  | ok entry =>
    simp only [lowered, Except.mapError, Bind.bind, Except.bind] at ok
    cases ran : ClassAllocation.accumulate im.base.base.norm.classes.program limit acc [entry] with
    | error fault => simp [ran] at ok
    | ok pair =>
      obtain ⟨merged,recorded⟩ := pair
      simp only [ran] at ok
      have same : (merged,request entry.1 acc entry.2) = (next,cut) := Except.ok.inj ok
      cases same
      have sized : recorded = [request entry.1 acc entry.2] :=
        singleton_trace _ _ _ _ _ _ _ ran
      obtain ⟨projection,every⟩ := ClassAllocation.accumulate_projects _ _ _ _ ran
      obtain ⟨fits,room⟩ := every _ (by simp [sized] : request entry.1 acc entry.2 ∈ recorded)
      exact ⟨entry,rfl,projection,rfl,fits,room⟩

theorem meter_admitted (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (limit : Nat) (acc : List Interval) (items : List Operand) :
    ∀ r ∈ (meter (step im a policy limit) acc items).accepted, r.slots < 2^64 ∧ r.slots ≤ limit := by
  induction items generalizing acc with
  | nil => simp [meter]
  | cons item rest ih =>
    rw [meter]
    cases got : step im a policy limit acc item with
    | error refusal => simp
    | ok result =>
      obtain ⟨next,cut⟩ := result
      intro r present
      rcases List.mem_cons.mp present with equal | tail
      · subst r
        obtain ⟨_,_,_,_,fit,room⟩ := step_projects im a policy limit acc item next cut got
        exact ⟨fit,room⟩
      · exact ih next r tail

private theorem merge_cons (p : ClassCompilation.Program) (acc mid final : List Interval)
    (first : ClassItem × List Interval) (rest : List (ClassItem × List Interval))
    (head : ClassCompilation.accumulate p acc [first] = some (.ok mid))
    (tail : ClassCompilation.accumulate p mid rest = some (.ok final)) :
    ClassCompilation.accumulate p acc (first :: rest) = some (.ok final) := by
  obtain ⟨item,values⟩ := first
  rw [ClassCompilation.accumulate] at head ⊢
  let owned := (ClassCompilation.frame p item).1.owned (ClassCompilation.frame p item).2
  change (guard owned >>= _) = _ at head ⊢
  cases valid : owned
  · simp [valid,guard,Bind.bind,Option.bind] at head
  · simp only [valid,guard,ite_true,pure,Bind.bind,Option.bind_some] at head ⊢
    cases merged : p.union.run acc values with
    | error fault => simp [merged] at head
    | ok out =>
      rw [merged] at head
      cases head
      exact tail

theorem meter_projects (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (limit : Nat) (acc : List Interval) (items : List Operand) (merged : List Interval)
    (ran : (meter (step im a policy limit) acc items).result = .ok merged) :
    ∃ lowered,
      items.mapM (lower im.base.base a policy) = .ok lowered ∧
      ClassCompilation.accumulate im.base.base.norm.classes.program acc lowered = some (.ok merged) := by
  induction items generalizing acc with
  | nil =>
    cases ran
    exact ⟨[],rfl,rfl⟩
  | cons item rest ih =>
    rw [meter] at ran
    cases attempted : step im a policy limit acc item with
    | error refusal => rw [attempted] at ran; cases ran
    | ok result =>
      obtain ⟨next,cut⟩ := result
      rw [attempted] at ran
      obtain ⟨one,lowered,completed,_,_,_⟩ := step_projects im a policy limit acc item next cut attempted
      obtain ⟨many,remaining,combined⟩ := ih next ran
      refine ⟨one :: many,?_,merge_cons _ _ _ _ _ _ completed combined⟩
      simp [List.mapM_cons,lowered,remaining,Bind.bind,Except.bind,Pure.pure,Except.pure]

structure Checked where
  accepted : List Request
  output : Except RefusalSite (Result (List Interval × Nat))

/-- The checked union calls precede the scanner's closing or rejection arm.
Publishing traverses the checked final clip or complement from the raw
merged accumulator. -/
def run (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (limit : Nat) (s : ClassRoute.Ready) (i : Nat) : Checked :=
  let base := im.base.base
  let bracket := entries im.base.program base.norm.classes.sh.esc policy s i
  let measured := meter (step im a policy limit) [] bracket.scan.members
  ⟨measured.accepted, do
    let accum ← measured.result
    return do
      let stop ← bracket.scan.ending
      match CharsetMatch.publish base.ops.program base.norm.program base.norm.classes.program
        base.norm.classes.sh.program policy.alphabet bracket.inverted accum with
      | some (.ok result) => .ok (result,stop)
      | _ => .error (abortAt s.state.input i)⟩

/-- A later bracket fault survives exactly if the committed prefix gets
through its requests. This includes inherited MIR diagnostic payloads. -/
theorem run_fault (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (limit : Nat) (s : ClassRoute.Ready) (i : Nat) (fault : Fault)
    (bad : (ClassCleanup.entries im.base.program im.base.base.norm.classes.sh.esc policy s i).output =
      .error fault)
    (accum : List Interval)
    (admitted : (meter (step im a policy limit) []
      (entries im.base.program im.base.base.norm.classes.sh.esc policy s i).scan.members).result = .ok accum) :
    (run im a policy limit s i).output = .ok (.error fault) := by
  rw [entries_projects] at bad
  cases ended : (entries im.base.program im.base.base.norm.classes.sh.esc policy s i).scan.ending with
  | ok stop => simp [Bracket.output, Scan.output, ended, Except.map] at bad
  | error stopped =>
    simp [Bracket.output, Scan.output, ended, Except.map] at bad
    cases bad
    simp [run,admitted,ended,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- An earlier denied request takes precedence even when the bracket
scanner would eventually return a syntax or unsupported-feature error. -/
theorem run_first_refusal (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (limit : Nat) (s : ClassRoute.Ready) (i : Nat) (refusal : RefusalSite) :
    let items := (entries im.base.program im.base.base.norm.classes.sh.esc policy s i).scan.members
    let acquire := step im a policy limit
    (run im a policy limit s i).output = .error refusal ↔
      ∃ before current after middle,
        items = before ++ current :: after ∧
        meter acquire [] before = ⟨(run im a policy limit s i).accepted,.ok middle⟩ ∧
        acquire middle current = .error refusal := by
  dsimp only
  rw [← first_refusal]
  unfold run
  dsimp only
  cases measured : meter (step im a policy limit) []
      (entries im.base.program im.base.base.norm.classes.sh.esc policy s i).scan.members with
  | mk accepted result =>
    cases result <;> simp [Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- Closing a metered bracket publishes the checked raw merge via the
original MIR clip or complement. -/
theorem run_published (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (limit : Nat) (s : ClassRoute.Ready) (i stop : Nat) (ranges : List Interval)
    (returned : (run im a policy limit s i).output = .ok (.ok (ranges,stop))) :
    let base := im.base.base
    let bracket := entries im.base.program base.norm.classes.sh.esc policy s i
    ∃ lowered,
      bracket.scan.ending = .ok stop ∧
      bracket.scan.members.mapM (lower base a policy) = .ok lowered ∧
      CharsetMatch.executeClass base.ops.program base.norm.program base.norm.classes.program
        base.norm.classes.sh.program policy.alphabet bracket.inverted lowered = some (.ok ranges) := by
  let base := im.base.base
  let bracket := entries im.base.program base.norm.classes.sh.esc policy s i
  change (do
    let accum ← (meter (step im a policy limit) [] bracket.scan.members).result
    return (do
      let close ← bracket.scan.ending
      match CharsetMatch.publish base.ops.program base.norm.program base.norm.classes.program
        base.norm.classes.sh.program policy.alphabet bracket.inverted accum with
      | some (.ok published) => .ok (published,close)
      | _ => .error (abortAt s.state.input i))) = _ at returned
  cases measured : (meter (step im a policy limit) [] bracket.scan.members).result with
  | error denial => rw [measured] at returned; cases returned
  | ok accum =>
    rw [measured] at returned
    have inner := Except.ok.inj returned
    obtain ⟨lowered,read,merged⟩ := meter_projects im a policy limit [] bracket.scan.members accum measured
    cases ended : bracket.scan.ending with
    | error fault => rw [ended] at inner; cases inner
    | ok close =>
      rw [ended] at inner
      dsimp only [Bind.bind,Except.bind] at inner
      cases published : CharsetMatch.publish base.ops.program base.norm.program base.norm.classes.program
          base.norm.classes.sh.program policy.alphabet bracket.inverted accum with
      | none => rw [published] at inner; cases inner
      | some outcome =>
        rw [published] at inner
        cases outcome with
        | error fault => cases inner
        | ok out =>
          cases inner
          have init : (base.norm.classes.program.init == 9 && base.norm.classes.program.initEdge == 10) = true := by
            rw [base.norm.classes.expected]
            rfl
          refine ⟨lowered,ended,read,?_⟩
          change CharsetMatch.executeClass base.ops.program base.norm.program base.norm.classes.program
            base.norm.classes.sh.program policy.alphabet bracket.inverted lowered = _
          simp only [CharsetMatch.executeClass,init,guard,ite_true,pure,Bind.bind,Option.bind_some]
          change ClassCompilation.accumulate base.norm.classes.program [] lowered = some (.ok accum) at merged
          rw [merged]
          dsimp only [Option.bind_some]
          rw [published]
          rfl

end RegexRel.SourceMatch.Trust.ClassAllocationPrefix
