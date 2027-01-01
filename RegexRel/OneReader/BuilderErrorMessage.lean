import RegexRel.OneReader.ParserGroupCode

/-! The construction error helper has three enum arms and no library calls.
The exact capture includes the impossible default and both normal-return
branches. The value tags correspond to the pinned NfaBuildError enum. -/
namespace RegexRel.OneReader.BuilderErrorMessage
open LinkedBodies (Capture)
open ParserGroupCode (Body)

def capture : Capture := ⟨78099,78104,
  "fn nfa::<impl at src/nfa.rs:306:1: 306:19>::message(_1: NfaBuildError) -> &str {",[
    (["_2 = discriminant(_1);"],"switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, otherwise: bb1];"),
    ([],"unreachable;"),
    (["_0 = const \"automata construction reached the AST nesting limit\";"],"goto -> bb5;"),
    (["_0 = const \"automata construction reached the configured timeout\";"],"goto -> bb5;"),
    (["_0 = const \"automata construction reached the NFA state limit\";"],"goto -> bb5;"),
    ([],"return;")]⟩

def header : Array String := #["    debug self => _1;","    let mut _0: &str;","    let mut _2: isize;",""]
def body : Body := ⟨capture,header,[(1,"NfaBuildError"),(0,"&str"),(2,"isize")]⟩
def read := body.lower
def code : List Code :=
  [⟨[(⟨2,[]⟩,.disc ⟨1,[]⟩)],.switch (.at ⟨2,[]⟩) [(0,4),(1,3),(2,2)] (some 1)⟩,
   ⟨[],.stop⟩,
   ⟨[(⟨0,[]⟩,.use (.str "automata construction reached the AST nesting limit"))],.goto 5⟩,
   ⟨[(⟨0,[]⟩,.use (.str "automata construction reached the configured timeout"))],.goto 5⟩,
   ⟨[(⟨0,[]⟩,.use (.str "automata construction reached the NFA state limit"))],.goto 5⟩,
   ⟨[],.ret⟩]

def check (img : Array String) := body.check img && decide (read = some code)
theorem lowered {img} (gate : check img = true) : read = some code :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp gate).2

inductive Kind where
  | stateLimit | timeout | depthLimit
  deriving DecidableEq

def tag : Kind → Val
  | .stateLimit => .node "StateLimit" []
  | .timeout => .node "Timeout" []
  | .depthLimit => .node "DepthLimit" []

def world : World := ⟨
  fun s => if s = "StateLimit" then 0 else if s = "Timeout" then 1 else if s = "DepthLimit" then 2 else 3,
  fun _ => none,fun _ _ _ => none⟩

def runMessage (img : Array String) (kind : Val) : Option Val := do
  guard (check img)
  let g ← read
  let t ← run world g 3 0 (Store.set (fun _ => Val.released : Store) 1 kind)
  return t 0

def message : Kind → String
  | .stateLimit => "automata construction reached the NFA state limit"
  | .timeout => "automata construction reached the configured timeout"
  | .depthLimit => "automata construction reached the AST nesting limit"

theorem exact {img} (gate : check img = true) (kind : Kind) :
    runMessage img (tag kind) = some (.str (message kind)) := by
  unfold runMessage
  rw [gate,lowered gate]
  cases kind <;> rfl

theorem refusedUnknown {img} (gate : check img = true) (s : String)
    (a : s ≠ "StateLimit") (b : s ≠ "Timeout") (c : s ≠ "DepthLimit") :
    runMessage img (.node s []) = none := by
  unfold runMessage
  rw [gate,lowered gate]
  simp [guard,run,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,world,truth,Store.set,a,b,c]

end RegexRel.OneReader.BuilderErrorMessage
