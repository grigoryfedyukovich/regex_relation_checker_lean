import RegexRel.OneReader.GroupDepthCode

namespace RegexRel.OneReader.GroupDepth

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def iterator (offset : Nat) (chars : List Char) : Val :=
  .node "CharIndices" [.nat offset, .str (String.ofList chars)]

def tags : String → Nat
  | "Some" | "Open" => 1
  | "First" => 2
  | "Rest" => 3
  | _ => 0

def constants (name : String) : Option Val :=
  if name = "parser::MAX_GROUP_DEPTH" then some (.nat 128)
  else if name = "parser::check_group_depth::promoted[0]" then some (.ref 80 [])
  else none

def blank : Store := fun _ => .released

def limitPayload (img : Array String) : Option Val :=
  (Promotions.runChecked img #[] .groupLimit blank).map (· 1)

def message (n : Nat) : String :=
  "group nesting exceeds the supported limit of " ++ toString n

def okValue : Val := .node "Ok" [.node "()" []]

def errorValue (offset : Nat) : Val :=
  .node "Err" [FrontendErrors.error (.node "Unsupported" []) (message 128)
    offset (offset+1) (FrontendErrors.present "reduce nested grouping")]

/-- Only the iterator and the precise standard-library operations appearing
in this capture are serviced. The first-party error constructors and span
constructor execute their own checked MIR bodies. -/
def call (img : Array String) (name : String) (argv : List Val) (s : Store) : Option (Val × Store) :=
  match name, argv with
  | "core::str::<impl str>::char_indices", [.str text] =>
    some (iterator 0 text.toList, s)
  | "<CharIndices<'_> as IntoIterator>::into_iter", [v@(.node "CharIndices" _)] => some (v,s)
  | "<CharIndices<'_> as Iterator>::next", [.ref 7 []] =>
    match s 7 with
    | .node "CharIndices" [.nat offset, .str text] =>
      match text.toList with
      | [] => some (.node "None" [],s)
      | ch :: rest => if offset + ch.utf8Size < 2^64 then
          some (.node "Some" [.node "" [.nat offset,.char ch]],
            s.set 7 (iterator (offset + ch.utf8Size) rest))
        else none
    | _ => none
  | "core::num::<impl usize>::saturating_sub", [.nat a,.nat b] =>
    some (.nat (a-b),s)
  | "core::fmt::rt::Argument::<'_>::new_display::<usize>", [.ref r path] =>
    match sub (s r) path with
    | some (.nat n) => some (.node "display" [.nat n],s)
    | _ => none
  | "Arguments::<'_>::new::<48, 1>", [.str template,.ref r path] =>
    if template = "b\"-group nesting exceeds the supported limit of \\xc0\\x00" then
      match sub (s r) path with
      | some (.node "[]" [.node "display" [.nat n]]) => some (.node "format" [.nat n],s)
      | _ => none
    else none
  | "format", [.node "format" [.nat n]] => some (.str (message n),s)
  | "must_use::<std::string::String>", [v@(.str _)] => some (v,s)
  | "Span::new", [.nat start,.nat stop] =>
    (Leaves.runChecked Leaves.Id.spanNew.capture img Leaves.world
      ((blank.set 1 (.nat start)).set 2 (.nat stop))).map (·,s)
  | "FrontendError::unsupported::<std::string::String>", [.str msg,sp] =>
    (FrontendErrors.unsupported img msg sp).map (·,s)
  | "FrontendError::with_hint::<&str>", [err,.str hint] =>
    (FrontendErrors.withHint img err hint).map (fun v => (v.1,s))
  | _,_ => none

def world (img : Array String) : World := ⟨tags,constants,call img⟩

def initialFrame (img : Array String) (text : String) : Option Store :=
  (limitPayload img).map fun v => (blank.set 80 v).set 1 (.str text)

theorem limitPayload_exact {img : Array String}
    (ok : Promotions.check img #[] .groupLimit = true) :
    limitPayload img = some (.nat 128) := by
  have h := congrArg (Option.map (fun v : Val × Val × Option Val => v.1))
    (Promotions.checked_exact img #[] .groupLimit blank ok)
  simpa [limitPayload,Promotions.observe,Function.comp_def,Promotions.Id.value] using h

inductive Position where
  | outside | opened | negated | inside
  deriving DecidableEq

def posVal : Position → Val
  | .outside => .node "Outside" []
  | .opened => .node "Open" []
  | .negated => .node "First" []
  | .inside => .node "Rest" []

structure ScanState where
  pos : Position
  escaped : Bool
  depth : Nat

def initial : ScanState := ⟨.outside,false,0⟩

def opening (p : Position) (e : Bool) (ch : Char) : Bool :=
  match p,e with
  | .outside,false => ch == '('
  | _,_ => false

def step (s : ScanState) (ch : Char) : ScanState :=
  if s.escaped then { s with escaped := false }
  else
    let next := {s with escaped := ch == '\\'}
    match s.pos with
    | .outside =>
      if ch = '[' then {next with pos := .opened}
      else if ch = '(' then {next with depth := s.depth+1}
      else if ch = ')' then {next with depth := s.depth-1}
      else next
    | .opened => {next with pos := if ch = '^' then .negated else .inside}
    | .negated => {next with pos := .inside}
    | .inside => {next with pos := if ch = ']' then .outside else .inside}

def scan (s : ScanState) (off : Nat) : List Char → Val
  | [] => okValue
  | ch :: rest =>
    if opening s.pos s.escaped ch && s.depth == 128 then errorValue off
    else scan (step s ch) (off + ch.utf8Size) rest

def bytes (cs : List Char) : Nat := (cs.map Char.utf8Size).sum

def Inv (s : Store) (st : ScanState) (off : Nat) (cs : List Char) : Prop :=
  s 2 = posVal st.pos ∧ s 3 = .bool st.escaped ∧ s 4 = .nat st.depth ∧
  s 7 = iterator off cs ∧ s 80 = .nat 128

end RegexRel.OneReader.GroupDepth
