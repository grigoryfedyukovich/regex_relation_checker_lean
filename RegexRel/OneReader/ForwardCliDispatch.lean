import RegexRel.OneReader.ForwardCliSites
import RegexRel.OneReader.ClosedCliSlices

/-! The ordinary command switch and all String loans in the captured
runner. The only open executable operation in this dispatch interval
is the analysis call on the operands read by the actual terminator. -/
namespace RegexRel.OneReader.ForwardCli.Dispatch
open ClosedCli
open RelationCli (runnerCode)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

inductive Command where
  | empty (pattern : String)
  | membership (pattern input : String)
  | overlap (left right : String)
  | inclusion (left right : String)
  | equivalence (left right : String)

def number : Command → Nat
  | .empty .. => 0
  | .membership .. => 1
  | .overlap .. => 2
  | .inclusion .. => 3
  | .equivalence .. => 4

def packet : Command → Val
  | .empty p => .node "Empty" [.str p]
  | .membership p i => .node "Match" [.str p,.str i]
  | .overlap l r => .node "Overlap" [.str l,.str r]
  | .inclusion l r => .node "Includes" [.str l,.str r]
  | .equivalence l r => .node "Equivalent" [.str l,.str r]

def name : Command → String
  | .empty .. => emptyName
  | .membership .. => matchName
  | _ => binaryName

def cliReceiver : Val := .dynRef "regexrel::RelationBackend" 94 []

def operands (cmd : Command) : List Val :=
  (match cmd with
    | .empty p => [.str p]
    | .membership p i => [.str p,.str i]
    | .overlap l r => [.node "Overlap" [],.str l,.str r]
    | .inclusion l r => [.node "Includes" [],.str l,.str r]
    | .equivalence l r => [.node "Equivalent" [],.str l,.str r]) ++ [.ref 2 [],cliReceiver]

abbrev Service := String → List Val → Store → Option (Val × Store)

def tags : String → Nat
  | "Empty" => 0 | "Match" => 1 | "Overlap" => 2 | "Includes" => 3 | "Equivalent" => 4
  | _ => 7

def world (analysis : Service) : World where
  tagNumber := tags
  const _ := none
  call n args s :=
    if publicName n then analysis n args s else
    match n,args with
    | "<std::string::String as Deref>::deref",[r] => do
      let (none,.str text) ← receiver s r | none
      return (.str text,s)
    | _,_ => none

def argument (header : Fin 17 → Val) (cmd : Command) : Val :=
  .node "Cli" (List.ofFn header ++ [.node "Some" [packet cmd]])

def entered (s : Store) (header : Fin 17 → Val) (cmd : Command) (cfg : Val) (ownerTag : String) (owner : List Val) : Store :=
  (((s.set 1 (argument header cmd)).set 2 cfg).set 47 (.ref 1 [17,0])).set 94 (.node ownerTag owner)

def switched (s : Store) (cmd : Command) : Store :=
  ((s.set 98 (.ref 94 [])).set 97 cliReceiver).set 103 (.nat (number cmd))

def beforeCall (s : Store) (cmd : Command) : Store :=
  let b := switched s cmd
  match cmd with
  | .empty p => b |>.set 104 (.ref 1 [17,0,0]) |>.set 105 (.str p) |>.set 106 (.ref 2 [])
  | .membership p i => b |>.set 107 (.ref 1 [17,0,0]) |>.set 108 (.ref 1 [17,0,1]) |>.set 109 (.str p) |>.set 110 (.str i) |>.set 111 (.ref 2 [])
  | .overlap l r => b |>.set 112 (.ref 1 [17,0,0]) |>.set 113 (.ref 1 [17,0,1]) |>.set 114 (.node "Overlap" []) |>.set 115 (.str l) |>.set 116 (.str r) |>.set 117 (.ref 2 [])
  | .inclusion l r => b |>.set 118 (.ref 1 [17,0,0]) |>.set 119 (.ref 1 [17,0,1]) |>.set 120 (.node "Includes" []) |>.set 121 (.str l) |>.set 122 (.str r) |>.set 123 (.ref 2 [])
  | .equivalence l r => b |>.set 124 (.ref 1 [17,0,0]) |>.set 125 (.ref 1 [17,0,1]) |>.set 126 (.node "Equivalent" []) |>.set 127 (.str l) |>.set 128 (.str r) |>.set 129 (.ref 2 [])

private theorem until_step {w p q fuel s t c} (notAt : p ≠ 83) (at_ : runnerCode[p]? = some c)
    (moved : advance w c s = some (q,t)) :
    runTo w runnerCode 83 (fuel+1) p s = runTo w runnerCode 83 fuel q t := by
  simp [runTo,notAt,at_,moved]

private theorem until_call {w p fuel s c} (notAt : p ≠ 83) (at_ : runnerCode[p]? = some c)
    (call : Option (Val × Store))
    (moved : advance w c s = call.bind (fun (v,t) => some (83,t.set 102 v))) :
    runTo w runnerCode 83 (fuel+1) p s = call.map (fun (v,t) => t.set 102 v) := by
  rw [runTo]
  simp only [notAt,ite_false,at_,Bind.bind,Option.bind_some,moved]
  cases call <;> cases fuel <;> simp [runTo]

/-- The exact bounded dispatcher. The reply is read from the supplied
analysis interpreter once, on the live packet and store. -/
theorem exact (analysis : Service) (seed : Store) (header : Fin 17 → Val)
    (cmd : Command) (cfg : Val) (ownerTag : String) (owner : List Val) :
    let s := entered seed header cmd cfg ownerTag owner
    runTo (world analysis) runnerCode 83 4 67 s =
      (analysis (name cmd) (operands cmd) (beforeCall s cmd)).map (fun (v,t) => t.set 102 v) := by
  let w := world analysis
  cases cmd with
  | empty p =>
    let s := entered seed header (.empty p) cfg ownerTag owner
    let b := switched s (.empty p)
    let c := (b.set 104 (.ref 1 [17,0,0])).set 105 (.str p)
    change runTo w runnerCode 83 4 67 s = _
    rw [until_step (p:=67) (fuel:=3) (by decide) rfl (show advance w runnerCode[67] s = some (73,b) from rfl)]
    rw [until_step (p:=73) (fuel:=2) (by decide) rfl (show advance w runnerCode[73] b = some (74,c) from rfl)]
    exact until_call (p:=74) (fuel:=1) (by decide) rfl _ rfl
  | membership p i =>
    let s := entered seed header (.membership p i) cfg ownerTag owner
    let b := switched s (.membership p i)
    let c := b |>.set 107 (.ref 1 [17,0,0]) |>.set 108 (.ref 1 [17,0,1]) |>.set 109 (.str p)
    let d := c.set 110 (.str i)
    change runTo w runnerCode 83 4 67 s = _
    rw [until_step (p:=67) (fuel:=3) (by decide) rfl (show advance w runnerCode[67] s = some (72,b) from rfl)]
    rw [until_step (p:=72) (fuel:=2) (by decide) rfl (show advance w runnerCode[72] b = some (75,c) from rfl)]
    rw [until_step (p:=75) (fuel:=1) (by decide) rfl (show advance w runnerCode[75] c = some (76,d) from rfl)]
    exact until_call (p:=76) (fuel:=0) (by decide) rfl _ rfl
  | overlap l r =>
    let s := entered seed header (.overlap l r) cfg ownerTag owner
    let b := switched s (.overlap l r)
    let c := b |>.set 112 (.ref 1 [17,0,0]) |>.set 113 (.ref 1 [17,0,1]) |>.set 114 (.node "Overlap" []) |>.set 115 (.str l)
    let d := c.set 116 (.str r)
    change runTo w runnerCode 83 4 67 s = _
    rw [until_step (p:=67) (fuel:=3) (by decide) rfl (show advance w runnerCode[67] s = some (71,b) from rfl)]
    rw [until_step (p:=71) (fuel:=2) (by decide) rfl (show advance w runnerCode[71] b = some (77,c) from rfl)]
    rw [until_step (p:=77) (fuel:=1) (by decide) rfl (show advance w runnerCode[77] c = some (78,d) from rfl)]
    exact until_call (p:=78) (fuel:=0) (by decide) rfl _ rfl
  | inclusion l r =>
    let s := entered seed header (.inclusion l r) cfg ownerTag owner
    let b := switched s (.inclusion l r)
    let c := b |>.set 118 (.ref 1 [17,0,0]) |>.set 119 (.ref 1 [17,0,1]) |>.set 120 (.node "Includes" []) |>.set 121 (.str l)
    let d := c.set 122 (.str r)
    change runTo w runnerCode 83 4 67 s = _
    rw [until_step (p:=67) (fuel:=3) (by decide) rfl (show advance w runnerCode[67] s = some (70,b) from rfl)]
    rw [until_step (p:=70) (fuel:=2) (by decide) rfl (show advance w runnerCode[70] b = some (79,c) from rfl)]
    rw [until_step (p:=79) (fuel:=1) (by decide) rfl (show advance w runnerCode[79] c = some (80,d) from rfl)]
    exact until_call (p:=80) (fuel:=0) (by decide) rfl _ rfl
  | equivalence l r =>
    let s := entered seed header (.equivalence l r) cfg ownerTag owner
    let b := switched s (.equivalence l r)
    let c := b |>.set 124 (.ref 1 [17,0,0]) |>.set 125 (.ref 1 [17,0,1]) |>.set 126 (.node "Equivalent" []) |>.set 127 (.str l)
    let d := c.set 128 (.str r)
    change runTo w runnerCode 83 4 67 s = _
    rw [until_step (p:=67) (fuel:=3) (by decide) rfl (show advance w runnerCode[67] s = some (69,b) from rfl)]
    rw [until_step (p:=69) (fuel:=2) (by decide) rfl (show advance w runnerCode[69] b = some (81,c) from rfl)]
    rw [until_step (p:=81) (fuel:=1) (by decide) rfl (show advance w runnerCode[81] c = some (82,d) from rfl)]
    exact until_call (p:=82) (fuel:=0) (by decide) rfl _ rfl

end RegexRel.OneReader.ForwardCli.Dispatch
