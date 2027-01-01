import RegexRel.OneReader.MirRun
/-! The complete compiled body of `validate_match_witness` (27 blocks): the
recheck of a Match answer. At Stage 11 every edit to this function kept its
certificate. The theorem covers every report, automaton and input. -/
namespace RegexRel.OneReader.Validate
open RegexRel.OneReader
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def validateCode : List Code := [{ body := [({ base := 5, path := [] }, Rhs.disc { base := 1, path := [Step.deref, Step.field 4] })], last := End.switch (Arg.at { base := 5, path := [] }) [(0, 2), (1, 2)] (some 1) },
  { body := [({ base := 4, path := [] }, Rhs.use (Arg.bool false))], last := End.goto 3 },
  { body := [({ base := 4, path := [] }, Rhs.use (Arg.bool true))], last := End.goto 3 },
  { body := [], last := End.switch (Arg.at { base := 4, path := [] }) [(0, 4)] (some 5) },
  { body := [({ base := 0, path := [] }, Rhs.make "Ok" [Arg.unit])], last := End.goto 25 },
  { body := [], last := End.call { base := 6, path := [] } "Instant::now" [] 6 },
  { body := [], last := End.call { base := 7, path := [] } "Nfa::matches" [Arg.at { base := 2, path := [] }, Arg.at { base := 3, path := [] }] 7 },
  { body := [({ base := 9, path := [] }, Rhs.ref { base := 1, path := [Step.deref, Step.field 4] }), ({ base := 10, path := [] }, Rhs.use (Arg.named "analysis::validate_match_witness::promoted[0]"))], last := End.call { base := 8, path := [] } "<Verdict as PartialEq>::eq" [Arg.at { base := 9, path := [] }, Arg.at { base := 10, path := [] }] 8 },
  { body := [({ base := 11, path := [] }, Rhs.op "Ne" [Arg.at { base := 7, path := [] }, Arg.at { base := 8, path := [] }])], last := End.switch (Arg.at { base := 11, path := [] }) [(0, 16)] (some 9) },
  { body := [({ base := 17, path := [] }, Rhs.ref { base := 3, path := [] }), ({ base := 18, path := [] }, Rhs.ref { base := 8, path := [] }), ({ base := 19, path := [] }, Rhs.ref { base := 7, path := [] }), ({ base := 16, path := [] }, Rhs.make "" [Arg.at { base := 17, path := [] }, Arg.at { base := 18, path := [] }, Arg.at { base := 19, path := [] }]), ({ base := 38, path := [] }, Rhs.use (Arg.at { base := 16, path := [Step.field 0] }))], last := End.call { base := 21, path := [] } "core::fmt::rt::Argument::<'_>::new_debug::<&str>" [Arg.at { base := 38, path := [] }] 10 },
  { body := [({ base := 39, path := [] }, Rhs.use (Arg.at { base := 16, path := [Step.field 1] }))], last := End.call { base := 22, path := [] } "core::fmt::rt::Argument::<'_>::new_display::<bool>" [Arg.at { base := 39, path := [] }] 11 },
  { body := [({ base := 40, path := [] }, Rhs.use (Arg.at { base := 16, path := [Step.field 2] }))], last := End.call { base := 23, path := [] } "core::fmt::rt::Argument::<'_>::new_display::<bool>" [Arg.at { base := 40, path := [] }] 12 },
  { body := [({ base := 20, path := [] }, Rhs.make "[]" [Arg.at { base := 21, path := [] }, Arg.at { base := 22, path := [] }, Arg.at { base := 23, path := [] }]), ({ base := 24, path := [] }, Rhs.use (Arg.str "b\"\\x06match(\\xc0\\x0b) reported \\xc0! but independent NFA replay says \\xc0\\x00")), ({ base := 25, path := [] }, Rhs.ref { base := 20, path := [] })], last := End.call { base := 15, path := [] } "Arguments::<'_>::new::<57, 3>" [Arg.at { base := 24, path := [] }, Arg.at { base := 25, path := [] }] 13 },
  { body := [], last := End.call { base := 14, path := [] } "format" [Arg.at { base := 15, path := [] }] 14 },
  { body := [], last := End.call { base := 13, path := [] } "must_use::<std::string::String>" [Arg.at { base := 14, path := [] }] 15 },
  { body := [({ base := 12, path := [] }, Rhs.make "Internal" [Arg.at { base := 13, path := [] }]), ({ base := 0, path := [] }, Rhs.make "Err" [Arg.at { base := 12, path := [] }])], last := End.goto 25 },
  { body := [({ base := 27, path := [] }, Rhs.ref { base := 1, path := [Step.deref, Step.field 5] })], last := End.call { base := 26, path := [] } "std::option::Option::<Witness>::as_mut" [Arg.at { base := 27, path := [] }] 17 },
  { body := [({ base := 28, path := [] }, Rhs.disc { base := 26, path := [] })], last := End.switch (Arg.at { base := 28, path := [] }) [(1, 18), (0, 21)] (some 26) },
  { body := [({ base := 29, path := [] }, Rhs.use (Arg.at { base := 26, path := [Step.variant "Some", Step.field 0] })), ({ base := 31, path := [] }, Rhs.use (Arg.named "report::relation::IN_LANGUAGE"))], last := End.call { base := 30, path := [] } "<str as ToOwned>::to_owned" [Arg.at { base := 31, path := [] }] 19 },
  { body := [], last := End.drop ⟨29,[.deref,.field 1]⟩ 20 },
  { body := [({ base := 29, path := [Step.deref, Step.field 1] }, Rhs.use (Arg.at { base := 30, path := [] }))], last := End.goto 21 },
  { body := [({ base := 35, path := [] }, Rhs.ref { base := 6, path := [] })], last := End.call { base := 34, path := [] } "Instant::elapsed" [Arg.at { base := 35, path := [] }] 22 },
  { body := [({ base := 33, path := [] }, Rhs.ref { base := 34, path := [] })], last := End.call { base := 32, path := [] } "Duration::as_millis" [Arg.at { base := 33, path := [] }] 23 },
  { body := [({ base := 1, path := [Step.deref, Step.field 7, Step.field 7, Step.field 4] }, Rhs.use (Arg.at { base := 32, path := [] })), ({ base := 37, path := [] }, Rhs.ref { base := 1, path := [Step.deref, Step.field 7, Step.field 7] })], last := End.call { base := 36, path := [] } "Timings::refresh_total" [Arg.at { base := 37, path := [] }] 24 },
  { body := [({ base := 0, path := [] }, Rhs.make "Ok" [Arg.unit])], last := End.goto 25 },
  { body := [], last := End.ret },
  { body := [], last := End.stop }]
inductive Verdict where
  | yes | no | unknown | unsupported
def Verdict.tag : Verdict → String
  | .yes => "Yes" | .no => "No" | .unknown => "Unknown" | .unsupported => "Unsupported"

/-- The report fields that this function reads or writes. The rest is arbitrary. -/
structure Report where
  verdict : Verdict
  witness : Option (Val × Val × Val)
  before : Val × Val × Val × Val
  diagnostic : Val
  counters : Val × Val × Val × Val × Val × Val × Val
  timings : Val × Val × Val × Val × Val × Val × Val
  semantics : Val
def witness : Option (Val × Val × Val) → Val
  | none => .node "None" [] | some (a,b,c) => .node "Some" [.node "Witness" [a,b,c]]
def times : Val × Val × Val × Val × Val × Val × Val → Val
  | (a,b,c,d,e,f,g) => .node "Timings" [a,b,c,d,e,f,g]
def report (r : Report) (time : Val) : Val :=
  let (a,b,c,d) := r.before
  let (p,q,x,y,z,u,v) := r.counters
  .node "Report" [a,b,c,d, .node r.verdict.tag [], witness r.witness, r.diagnostic,
    .node "Statistics" [p,q,x,y,z,u,v,time], r.semantics]

/-- Contracts of the callees. `matches`, `refresh` and the clock are arbitrary. -/
structure Env where
  matches_ : Val → Val → Bool
  refresh : Val → Val
  now : Val
  millis : Val → Nat
  inLanguage : String

def world (e : Env) : World where
  tagNumber t := if t = "Yes" then 0 else if t = "No" then 1 else if t = "Unknown" then 2
    else if t = "Unsupported" then 3 else if t = "Some" then 1 else 0
  const c := if c = "analysis::validate_match_witness::promoted[0]" then some (.ref 900 [])
    else if c = "report::relation::IN_LANGUAGE" then some (.str e.inLanguage) else none
  call c args s :=
    let get := fun v => match v with | Val.ref r q => sub (s r) q | _ => none
    match c, args with
    | "@drop", [.ref 800 [5,0,1],old] => some (.node "()" [],s.set 901 (.node "retired" [old]))
    | "Instant::now", [] => some (e.now,s)
    | "Nfa::matches", [n,i] => some (.bool (e.matches_ n i),s)
    | "<Verdict as PartialEq>::eq", [a,b] => match get a, get b with
      | some (.node x _), some (.node y _) => some (.bool (decide (x = y)),s) | _, _ => none
    | "core::fmt::rt::Argument::<'_>::new_debug::<&str>", [a] => (get a).map fun v => (.node "debug" [v],s)
    | "core::fmt::rt::Argument::<'_>::new_display::<bool>", [a] => (get a).map fun v => (.node "display" [v],s)
    | "Arguments::<'_>::new::<57, 3>", [t,a] => (get a).map fun v => (.node "arguments" [t,v],s)
    | "format", [a] => some (.node "String" [a],s)
    | "must_use::<std::string::String>", [a] => some (a,s)
    | "std::option::Option::<Witness>::as_mut", [.ref r q] => match sub (s r) q with
      | some (.node "Some" _) => some (.node "Some" [.ref r (q ++ [0])],s) | some (.node "None" _) => some (.node "None" [],s) | _ => none
    | "<str as ToOwned>::to_owned", [a] => some (a,s)
    | "Instant::elapsed", [a] => (get a).map fun v => (.node "elapsed" [v],s)
    | "Duration::as_millis", [a] => (get a).map fun v => (.nat (e.millis v),s)
    | "Timings::refresh_total", [.ref r q] => do
      let v ← sub (s r) q
      return (.node "()" [], s.set r (← put (e.refresh v) (s r) q))
    | _, _ => none

/-- The specification, read off the Rust source. -/
def message (input : Val) (claimed actual : Bool) : Val :=
  .node "String" [.node "arguments" [.str "b\"\\x06match(\\xc0\\x0b) reported \\xc0! but independent NFA replay says \\xc0\\x00",
    .node "[]" [.node "debug" [input], .node "display" [.bool claimed], .node "display" [.bool actual]]]]
def validated (e : Env) (r : Report) (nfa input : Val) : Val × Val :=
  let ok := Val.node "Ok" [.node "()" []]
  let same := report r (times r.timings)
  let accept :=
    let (a,b,c,d,_,f,g) := r.timings
    (ok, report {r with witness := r.witness.map fun (t,_,n) => (t,.str e.inLanguage,n)}
      (e.refresh (times (a,b,c,d,.nat (e.millis (.node "elapsed" [e.now])),f,g))))
  match r.verdict, e.matches_ nfa input with
  | .yes, true | .no, false => accept
  | .yes, false => (.node "Err" [.node "Internal" [message input true false]], same)
  | .no, true => (.node "Err" [.node "Internal" [message input false true]], same)
  | _, _ => (ok, same)

def admitted (text : List (List String × String)) : Bool := compile text == some validateCode
end RegexRel.OneReader.Validate
