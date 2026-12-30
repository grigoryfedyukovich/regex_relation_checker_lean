import RegexRel.OneReader.BaseReport

/-! Value-level specification of the timed Match worker. Clock samples
are elapsed nanoseconds indexed by the exact order of calls. The trace
records actual samples and the previous values of dropped locals. -/
namespace RegexRel.OneReader.TimedWorker

abbrev Key := List Nat

structure Ops where
  start : Option Key
  step : Key → Char → Option Key
  accept : Key → Option Bool

structure Args where
  subject : String
  cap : Nat
  deadline : Nat
  nanos : Nat → Nat

structure State where
  subset : Key
  seen : List Key
  generated : Nat
  reads : Nat
  trace : List Val

structure Output where
  report : MatchReport.RawResult
  reads : Nat
  trace : List Val

def vec (ids : Key) : Val := .node "slice" (ids.map .nat)

def getId : Val → Option Nat
  | .nat n => some n
  | _ => none
def getVec : Val → Option Key
  | .node "slice" values => values.mapM getId
  | _ => none
@[simp] theorem getVec_vec (ids : Key) : getVec (vec ids) = some ids := by
  change (ids.map Val.nat).mapM getId = some ids
  induction ids with
  | nil => rfl
  | cons n rest ih => simp [List.mapM_cons, getId, ih]

def table (seen : List Key) : Val := .node "HashSet" (seen.map vec)
def chars (word : List Char) : Val := .node "Chars" (word.map .char)
def elapsedEvent (ns : Nat) : Val := .node "elapsed" [.nat ns]
def dropEvent (slot : Nat) (v : Val) : Val := .node "drop" [.nat slot,v]

def poll (a : Args) (s : State) : State :=
  {s with reads := s.reads+1, trace := s.trace ++ [elapsedEvent (a.nanos s.reads)]}

def charge (s : State) : State := {s with generated := s.generated+1}

def advanceState (s : State) (next : Key) : State :=
  {s with
    subset := next
    seen := if next ∈ s.seen then s.seen else next :: s.seen
    trace := s.trace ++ [dropEvent 7 (vec s.subset)]}

def finish (a : Args) (s : State) (status : MatchReport.Code)
    (witness relation : Option String) (extra : List Val) : Output :=
  ⟨⟨status,witness,relation,s.seen.length,s.generated,a.nanos s.reads / 1000000,0⟩,
   s.reads + 1, ((s.trace ++ [elapsedEvent (a.nanos s.reads)]) ++ extra) ++
      [dropEvent 8 (table s.seen),dropEvent 7 (vec s.subset)]⟩

def timeout (a : Args) (s : State) : Output := finish a s .timeout none none []
def limit (a : Args) (s : State) (candidate : Key) : Output :=
  finish a s .limit none none [dropEvent 37 (vec candidate)]

def final (m : Ops) (a : Args) (s : State) : Option Output := do
  let accepted ← m.accept s.subset
  if accepted then
    return finish a s .found (some a.subject) (some "in_language") []
  else return finish a s .exhausted none none []

def loop (m : Ops) (a : Args) : List Char → State → Option Output
  | [], s => final m a s
  | c :: cs, s => do
    let polled := poll a s
    if a.deadline * 1000000 ≤ a.nanos s.reads then return timeout a polled
    if 18446744073709551616 ≤ s.generated + 1 then none else
    let next ← m.step s.subset c
    let charged := charge polled
    if next ∉ s.seen ∧ a.cap ≤ s.seen.length then return limit a charged next
    loop m a cs (advanceState charged next)

def initial (key : Key) : State := ⟨key,[key],0,0,[]⟩

def execute (m : Ops) (a : Args) : Option Output :=
  m.start.bind fun key => loop m a a.subject.toList (initial key)

def expected (o : Output) : Val × Nat × List Val :=
  (BaseReport.outcomeValue o.report,o.reads,o.trace)

end RegexRel.OneReader.TimedWorker
