import RegexRel.OneReader.ParserGroupCode

namespace RegexRel.OneReader.BuilderEntry
open LinkedBodies (Capture)
open ParserGroupCode (Body)
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def capture : Capture := ⟨51253,51270,"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::from_expr(_1: &Expr) -> Nfa {",[
  ([],"_3 = Vec::<State>::new() -> [return: bb1, unwind unreachable];"),
  (["_2 = nfa::Builder { states: move _3 };","_5 = &mut _2;"],"_4 = nfa::Builder::build(move _5, copy _1) -> [return: bb2, unwind unreachable];"),
  (["_6 = move (_2.0: std::vec::Vec<nfa::State>);","_7 = copy (_4.0: usize);","_8 = copy (_4.1: usize);",
    "_0 = Nfa { states: move _6, start: move _7, accept: move _8 };"],"return;")]⟩
def header : Array String := #[
  "    debug expr => _1;",
  "    let mut _0: nfa::Nfa;",
  "    let mut _2: nfa::Builder;",
  "    let mut _3: std::vec::Vec<nfa::State>;",
  "    let mut _5: &mut nfa::Builder;",
  "    let mut _6: std::vec::Vec<nfa::State>;",
  "    let mut _7: usize;",
  "    let mut _8: usize;",
  "    scope 1 {",
  "        debug builder => _2;",
  "        let _4: nfa::Fragment;",
  "        scope 2 {",
  "            debug fragment => _4;",
  "        }",
  "    }",
  ""]
def types : List (Nat × String) := [(0,"nfa::Nfa"),(1,"&Expr"),(2,"nfa::Builder"),
  (3,"std::vec::Vec<nfa::State>"),(4,"nfa::Fragment"),(5,"&mut nfa::Builder"),
  (6,"std::vec::Vec<nfa::State>"),(7,"usize"),(8,"usize")]
def body : Body := ⟨capture,header,types⟩
def code : List Code := [
  ⟨[],.call ⟨3,[]⟩ "Vec::<State>::new" [] 1⟩,
  ⟨[(⟨2,[]⟩,.make "Builder" [.at ⟨3,[]⟩]),(⟨5,[]⟩,.ref ⟨2,[]⟩)],
    .call ⟨4,[]⟩ "nfa::Builder::build" [.at ⟨5,[]⟩,.at ⟨1,[]⟩] 2⟩,
  ⟨[(⟨6,[]⟩,.use (.at ⟨2,[.field 0]⟩)),(⟨7,[]⟩,.use (.at ⟨4,[.field 0]⟩)),
    (⟨8,[]⟩,.use (.at ⟨4,[.field 1]⟩)),(⟨0,[]⟩,.make "Nfa" [.at ⟨6,[]⟩,.at ⟨7,[]⟩,.at ⟨8,[]⟩])],.ret⟩]
#guard body.lower == some code

def check (img : Array String) : Bool := body.check img && body.lower == some code
abbrev BuildCall := Val → Val → Option (Val × Val)
def vec (xs : List Val) : Val := .node "slice" xs
def builder (xs : List Val) : Val := .node "Builder" [vec xs]
def fragment (a b : Nat) : Val := .node "Fragment" [.nat a,.nat b]
def nfa (xs : List Val) (a b : Nat) : Val := .node "Nfa" [vec xs,.nat a,.nat b]
def frame (e : Val) : Store := ((Store.set (fun _ => .released) 100 e).set 1 (.ref 100 []))
def world (build : BuildCall) : World := ⟨fun _ => 0,fun _ => none,fun name args s =>
  match name,args with
  | "Vec::<State>::new",[] => some (vec [],s)
  | "nfa::Builder::build",[.ref 2 [],.ref 100 []] =>
    (build (s 100) (s 2)).map fun (fragment,builder) => (fragment,s.set 2 builder)
  | _,_ => none⟩
def runEntry (img : Array String) (fuel : Nat) (build : BuildCall) (expr : Val) : Option Val :=
  if check img then (run (world build) code fuel 0 (frame expr)).map (· 0) else none

/-- The complete from_expr wrapper constructs the empty owner, invokes the
actual build child contract and returns its updated state arena and exact
fragment endpoints. The child is not assumed to complete the wrapper. -/
theorem entry_exact {img : Array String} (checked : check img = true)
    (build : BuildCall) (expr : Val) (states : List Val) (a b : Nat)
    (called : build expr (builder []) = some (fragment a b,builder states)) :
    ∃ fuel, ∀ k, runEntry img (fuel+k) build expr = some (nfa states a b) := by
  let s := frame expr
  let t := s.set 3 (vec [])
  let u := (((t.set 2 (builder [])).set 5 (.ref 2 [])).set 2 (builder states)).set 4 (fragment a b)
  let v := ((((u.set 6 (vec states)).set 7 (.nat a)).set 8 (.nat b)).set 0 (nfa states a b))
  have h0 : advance (world build) code[0] s = some (1,t) := rfl
  have hc : build expr (.node "Builder" [.node "slice" []]) = some (fragment a b,builder states) := called
  have h1 : advance (world build) code[1] t = some (2,u) := by
    simp [s,t,u,frame,advance,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,
      End.next,world,Store.set,builder,vec,hc,fragment]
  have h2 : assignAll (world build) u code[2].body = some v := by
    simp [u,v,advance,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,world,Store.set,builder,fragment,nfa,vec]
  have ret : Returns (world build) code 0 s (fun t => t 0 = nfa states a b) :=
    Returns.back rfl (by decide) h0 (Returns.back rfl (by decide) h1
      (Returns.done rfl rfl h2 (by simp [v,Store.set])))
  obtain ⟨fuel,result,out,ran⟩ := ret
  exact ⟨fuel,fun k => by simp [runEntry,checked,s,ran k,out]⟩

end RegexRel.OneReader.BuilderEntry
