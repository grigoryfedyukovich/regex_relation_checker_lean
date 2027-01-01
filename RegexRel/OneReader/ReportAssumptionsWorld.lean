import RegexRel.OneReader.ReportAssumptionsLowered
import RegexRel.MatchRelA4AssumptionsImage
import RegexRel.OneReader.BuilderLeavesWorld

namespace RegexRel.OneReader.ReportAssumptions
open ReportAssumptionsCapture
open MatchJSON (Settings dec)
open Decimal (bound readRef)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def blank : Store := fun _ => .released
def unit := Val.node "()" []
def alphabetVal (b : Bool) := Val.node (if b then "Ascii" else "Unicode") []
def configVal (c : Settings) : Val := .node "Config" [alphabetVal c.ascii,.nat c.cap,.nat c.timeout,.nat c.repeatBound,.bool c.dotNewline]

def alphabetWorld : World where
  tagNumber t := if t = "Ascii" then 0 else if t = "Unicode" then 1 else 2
  const _ := none
  call name args s := match name,args with
    | "Formatter::<'_>::write_str",[.ref 81 [],.str text] =>
      some (.node "Ok" [unit],s.set 81 (.str text))
    | _,_ => none

def alphabetFrame (v : Val) : Store :=
  (((blank.set 80 v).set 81 (.str "")).set 1 (.ref 80 [])).set 2 (.ref 81 [])

def runAlphabet (img : Array String) (v : Val) : Option String := do
  guard (alphabetFmtCheck img)
  let g ← alphabetFmtRead
  let t ← run alphabetWorld g 4 0 (alphabetFrame v)
  let .node "Ok" [.node "()" []] := t 0 | none
  let .str text := t 81 | none
  return text

theorem alphabet_exact {img} (cap : alphabetFmtCheck img = true) (ascii : Bool) :
    runAlphabet img (alphabetVal ascii) = some (if ascii then "Ascii" else "Unicode") := by
  unfold runAlphabet
  rw [cap,alphabetFmtLowered cap]
  cases ascii <;> rfl

def template : String → String → Option (String × String × String)
  | "Arguments::<'_>::new::<20, 1>","b\"\\x11alphabet mode is \\xc0\\x00" => some ("alphabet mode is ","","DebugAlphabet")
  | "Arguments::<'_>::new::<34, 1>","b\"\\x1fNFA and product-state limit is \\xc0\\x00" => some ("NFA and product-state limit is ","","DisplayUsize")
  | "Arguments::<'_>::new::<18, 1>","b\"\\x0btimeout is \\xc0\\x03 ms\\x00" => some ("timeout is "," ms","DisplayU64")
  | "Arguments::<'_>::new::<17, 1>","b\"\\x0emax_repeat is \\xc0\\x00" => some ("max_repeat is ","","DisplayUsize")
  | "Arguments::<'_>::new::<26, 1>","b\"\\x17dot_matches_newline is \\xc0\\x00" => some ("dot_matches_newline is ","","DisplayBool")
  | _,_ => none

def formatScalar (img : Array String) (kind : String) (v : Val) : Option String := do
  match kind,v with
  | "DebugAlphabet",a => runAlphabet img a
  | "DisplayUsize",.nat n | "DisplayU64",.nat n => do
    guard (n < bound)
    return String.ofList (dec n)
  | "DisplayBool",.bool x => some (toString x)
  | _,_ => none

def formatCall (img : Array String) (s : Store) (v : Val) : Option Val := do
  let .node "FmtArgs" [.str pre,.str post,.node kind [r]] := v | none
  let value ← readRef s r
  let content ← formatScalar img kind value
  return .str (String.ofList (pre.toList ++ content.toList ++ post.toList))

def argument (kind : String) (s : Store) (r : Val) : Option Val := do
  let v ← readRef s r
  let ok : Bool := match kind,v with
    | "DebugAlphabet", .node "Ascii" [] | "DebugAlphabet",.node "Unicode" [] => true
    | "DisplayUsize",.nat n | "DisplayU64",.nat n => decide (n < bound)
    | "DisplayBool",.bool _ => true
    | _,_ => false
  guard (ok = true)
  return .node kind [r]

def boxType := "std::mem::MaybeUninit<[std::string::String; 6]>"
def slot : Nat := 90
def boxVal (address : Nat) := Val.node "Box" [.boxPointer boxType address slot []]
def backing := Val.node "MaybeUninit" [.released,.node "ManuallyDrop" [.node "[]" (List.replicate 6 .released)]]
def isText : Val → Bool | .str _ => true | _ => false

def world (img : Array String) (address : Nat := 8) : World where
  tagNumber _ := 0
  const name := if name = layoutName boxType "ALIGN" then some (.nat 8)
    else if name = layoutName boxType "SIZE" then some (.nat 144) else none
  call name args s := do
    match name,args with
    | "Box::<[std::string::String; 6]>::new_uninit",[] => do
      let .released := s slot | none
      return (boxVal address,s.set slot backing)
    | "<str as ToOwned>::to_owned",[v@(.str _)] => some (v,s)
    | "core::fmt::rt::Argument::<'_>::new_debug::<Alphabet>",[r] => return (← argument "DebugAlphabet" s r,s)
    | "core::fmt::rt::Argument::<'_>::new_display::<usize>",[r] => return (← argument "DisplayUsize" s r,s)
    | "core::fmt::rt::Argument::<'_>::new_display::<u64>",[r] => return (← argument "DisplayU64" s r,s)
    | "core::fmt::rt::Argument::<'_>::new_display::<bool>",[r] => return (← argument "DisplayBool" s r,s)
    | "format",[v] => return (← formatCall img s v,s)
    | "must_use::<std::string::String>",[v@(.str _)] => some (v,s)
    | "<std::string::String as Deref>::deref",[r] => do
      let v@(.str _) ← readRef s r | none
      return (v,s)
    | "std::str::<impl str>::to_lowercase",[.str v] => some (.str v.toLower,s)
    | "std::boxed::box_assume_init_into_vec_unsafe::<std::string::String, 6>",[.node "Box" [.boxPointer ty a root path]] => do
      guard (ty = boxType ∧ a = address ∧ root = slot ∧ path = [])
      let .node "[]" xs ← sub (s root) [1,0] | none
      guard (xs.length = 6 ∧ xs.all isText)
      return (.node "slice" xs,s.set root .released)
    | "@drop",[.ref 8 [],v@(.str _)] => return (unit,s.set 91 (.node "Drop" [.ref 8 [],v]))
    | name,[.str bytes,r] => do
      let (pre,post,kind) ← template name bytes
      let .node "[]" [arg@(.node actual [_])] ← readRef s r | none
      guard (actual = kind)
      return (.node "FmtArgs" [.str pre,.str post,arg],s)
    | _,_ => none

def frame (c : Settings) : Store := (blank.set 80 (configVal c)).set 1 (.ref 80 [])
def gate (img : Array String) := assumptionsCheck img && alphabetFmtCheck img

def run (img : Array String) (c : Settings) (address : Nat := 8) : Option (Val × Val × Val × Val) := do
  guard (gate img)
  let g ← assumptionsRead
  let t ← OneReader.run (world img address) g 29 0 (frame c)
  return (t 0,t slot,t 8,t 91)

def expectedVec (c : Settings) : Val := .node "slice" ((MatchRelA4BaseReport.runAssumptions MatchRelA4BaseReport.pinnedAssumptions c).map Val.str)
def oldAlphabet (c : Settings) : String := "alphabet mode is " ++ if c.ascii then "Ascii" else "Unicode"
def expectedDrop (c : Settings) : Val := .node "Drop" [.ref 8 [],.str (oldAlphabet c)]

end RegexRel.OneReader.ReportAssumptions
