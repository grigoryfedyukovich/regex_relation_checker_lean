module

public import RegexRel.SourceMatch.Fix04.PublicPinBodies
public import RegexRel.MatchCLI

/-! Decode the Fix 04 CLI run's syntax-help guard and ordinary post-write
exit tail. The policy_fails callee is supplied by its model contract;
the native exit process and publication remain external. The decoder reads
the CLI image, not the library image. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CommandExit13

open PublicPin (Body Block)
open MatchCLI (Rule Status)

structure Code where
  helpTag : Nat
  helpFalse : Bool
  helpTrue : Bool
  helpZero : Nat
  helpOther : Nat
  exitZero : Nat
  exitOther : Nat
  success : Nat
  deriving DecidableEq, Repr

def canonical : Code := ⟨5,false,true,40,36,128,127,0⟩

def between (s lead suffix : String) : Option String := do
  let ["",tail] := s.splitOn lead | none
  let [value,""] := tail.splitOn suffix | none
  return value

def readBool (b : Block) (slot : String) : Option Bool := do
  let [s] := b.statements | none
  guard (b.terminator == "goto -> bb35;")
  let v ← between s (slot ++ " = const ") ";"
  if v == "true" then return true else if v == "false" then return false else none

def readSwitch (b : Block) (slot : String) : Option (Nat × Nat × Nat) := do
  let part ← between b.terminator ("switchInt(move " ++ slot ++ ") -> [") "];"
  let [one,other] := part.splitOn ", otherwise: bb" | none
  let [tag,first] := one.splitOn ": bb" | none
  return (← tag.toNat?,← first.toNat?,← other.toNat?)

def read (body : Body) : Option Code := do
  guard (body.signature == "fn run(_1: Cli) -> Result<u8, (u8, std::string::String)> {" &&
    body.occurrences == 1)
  let head ← body.blocks[32]?
  guard (head.statements ==
    ["_47 = &(((_1.17: std::option::Option<Command>) as Some).0: Command);",
      "_50 = &_47;", "_209 = no_retag copy (*_50);", "_51 = discriminant((*_209));"])
  let (tag,yes,no) ← readSwitch head "_51"
  guard (yes == 34 && no == 33)
  let f ← readBool (← body.blocks[33]?) "_49"
  let t ← readBool (← body.blocks[34]?) "_49"
  let help ← body.blocks[35]?
  guard help.statements.isEmpty
  let (zeroTag,helpZero,helpOther) ← readSwitch help "_49"
  guard (zeroTag == 0)
  let policy ← body.blocks[125]?
  guard (policy.statements == ["_204 = copy (_1.9: FailOn);","_205 = copy (_99.4: regexrel::Verdict);"] &&
    policy.terminator == "_203 = policy_fails(move _204, move _205) -> [return: bb126, unwind unreachable];")
  let next ← body.blocks[126]?
  guard next.statements.isEmpty
  let (exitTag,exitZero,exitOther) ← readSwitch next "_203"
  guard (exitTag == 0)
  let failure ← body.blocks[127]?
  guard (failure.statements == ["_207 = copy (_2.5: i32);", "_206 = move _207 as u8 (IntToInt);",
    "_0 = Result::<u8, (u8, std::string::String)>::Ok(move _206);"] &&
    failure.terminator == "goto -> bb129;")
  let success ← body.blocks[128]?
  let [line] := success.statements | none
  let n ← (← between line "_0 = Result::<u8, (u8, std::string::String)>::Ok(const " "_u8);").toNat?
  guard (n < 256 && success.terminator == "goto -> bb129;")
  let d1 ← body.blocks[129]?
  let d2 ← body.blocks[130]?
  let d3 ← body.blocks[131]?
  let ret ← body.blocks[136]?
  guard (d1.statements.isEmpty && d1.terminator == "drop(_99) -> [return: bb130, unwind unreachable];" &&
    d2.statements.isEmpty && d2.terminator == "drop(_94) -> [return: bb131, unwind unreachable];" &&
    d3.statements.isEmpty && d3.terminator == "drop(_1) -> [return: bb136, unwind unreachable];" &&
    ret.statements.isEmpty && ret.terminator == "return;")
  return ⟨tag,f,t,helpZero,helpOther,exitZero,exitOther,n⟩

def select (bodies : List Body) : Option Body := do
  let [b] := bodies.filter (·.signature == "fn run(_1: Cli) -> Result<u8, (u8, std::string::String)> {") | none
  return b

def decodeBodies (bodies : List Body) : Option Code := select bodies >>= read

def admit (bodies : List Body) : Bool := decodeBodies bodies == some canonical

def helpDestination (p : Code) (tag : Nat) : Nat :=
  let check := if tag == p.helpTag then p.helpTrue else p.helpFalse
  if check then p.helpOther else p.helpZero

def exit (p : Code) (policy : Bool) (failure : UInt8) : Option UInt8 :=
  match (if policy then p.exitOther else p.exitZero) with
  | 127 => some failure
  | 128 => some (UInt8.ofNat p.success)
  | _ => none

theorem help_exact (tag : Nat) :
    helpDestination canonical tag = if tag = 5 then 36 else 40 := by
  by_cases h : tag = 5 <;> simp [helpDestination, canonical, h]

theorem exit_exact (rule : Rule) (status : Status) (failure : UInt8) :
    exit canonical (MatchCLI.fails rule status) failure =
      some (if MatchCLI.fails rule status then failure else 0) := by
  cases rule <;> cases status <;> rfl

structure Image (rows : List String) where
  body : Body
  code : Code
  selected : select Fix04.PublicPin.cliBodies = some body
  decoded : read body = some code
  expected : code = canonical
  bound : PublicPin.Bound body rows

def load (rows : List String) : Option (Image rows) := do
  match hs : select Fix04.PublicPin.cliBodies with
  | none => none
  | some body =>
    match hd : read body with
    | none => none
    | some code =>
      if hc : code = canonical then
        if hb : body.check rows = true then some ⟨body,code,hs,hd,hc,Body.check_iff.mp hb⟩
        else none
      else none

theorem Image.admitted (im : Image rows) : admit Fix04.PublicPin.cliBodies = true := by
  simp [admit,decodeBodies,im.selected,im.decoded,im.expected]

theorem Image.exit_exact (im : Image rows) (rule : Rule) (status : Status) (failure : UInt8) :
    exit im.code (MatchCLI.fails rule status) failure =
      some (if MatchCLI.fails rule status then failure else 0) := by
  rw [im.expected]; exact CommandExit13.exit_exact rule status failure

theorem Image.help_exact (im : Image rows) (tag : Nat) :
    helpDestination im.code tag = if tag = 5 then 36 else 40 := by
  rw [im.expected]; exact CommandExit13.help_exact tag

end RegexRel.SourceMatch.Trust.CommandExit13
