import RegexRel.OneReader.AlphabetFmt
import RegexRel.RustPublicRoutes
namespace RegexRel.OneReader.QueryFmt
open LinkedBodies (Capture)
open RustPublicRoutes (Query)
open ParserGroupCode (Body)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-- The complete nine-block derived Debug body at pin line 5391. -/
def capture : Capture := ⟨5391,5398,
  "fn analysis::<impl at src/analysis.rs:15:23: 15:28>::fmt(_1: &Query, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {",[
  (["_4 = discriminant((*_1));"],"switchInt(move _4) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"),
  ([],"unreachable;"),
  (["_3 = const \"Match\";"],"goto -> bb7;"),
  (["_3 = const \"Equivalent\";"],"goto -> bb7;"),
  (["_3 = const \"Includes\";"],"goto -> bb7;"),
  (["_3 = const \"Overlap\";"],"goto -> bb7;"),
  (["_3 = const \"Empty\";"],"goto -> bb7;"),
  ([],"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb8, unwind unreachable];"),
  ([],"return;")]⟩

def header : Array String := #["    debug self => _1;","    debug f => _2;",
  "    let mut _0: std::result::Result<(), std::fmt::Error>;",
  "    let mut _3: &str;","    let mut _4: isize;",""]
def types : List (Nat × String) := [(0,"std::result::Result<(), std::fmt::Error>"),
    (1,"&Query"),(2,"&mut Formatter<'_>"),(3,"&str"),(4,"isize")]
def body : Body := ⟨capture,header,types⟩
def code : List Code := [
  ⟨[(⟨4,[]⟩,.disc ⟨1,[.deref]⟩)],.switch (.at ⟨4,[]⟩) [(0,6),(1,5),(2,4),(3,3),(4,2)] (some 1)⟩,
  ⟨[],.stop⟩,
  ⟨[(⟨3,[]⟩,.use (.str "Match"))],.goto 7⟩,
  ⟨[(⟨3,[]⟩,.use (.str "Equivalent"))],.goto 7⟩,
  ⟨[(⟨3,[]⟩,.use (.str "Includes"))],.goto 7⟩,
  ⟨[(⟨3,[]⟩,.use (.str "Overlap"))],.goto 7⟩,
  ⟨[(⟨3,[]⟩,.use (.str "Empty"))],.goto 7⟩,
  ⟨[],.call ⟨0,[]⟩ "Formatter::<'_>::write_str" [.at ⟨2,[]⟩,.at ⟨3,[]⟩] 8⟩,
  ⟨[],.ret⟩]
#guard body.lower == some code
def check (img : Array String) : Bool := body.check img && body.lower == some code

def label : Query → String
  | .empty => "Empty" | .overlap => "Overlap" | .includes => "Includes"
  | .equivalent => "Equivalent" | .membership => "Match"
def packet (q : Query) : Val := .node (label q) []
abbrev Write := String → String → Option (Val × String)
def tag : String → Nat
  | "Empty" => 0
  | "Overlap" => 1
  | "Includes" => 2
  | "Equivalent" => 3
  | "Match" => 4
  | _ => 5

def frame (q : Query) (buf : String) : Store :=
  (((Store.set (fun _ => Val.released) 100 (packet q)).set 101 (.str buf)).set 1 (.ref 100 [])).set 2 (.ref 101 [])
def world (write : Write) : World := ⟨tag,fun _ => none,fun name args s =>
  match name,args,s 101 with
  | "Formatter::<'_>::write_str",[.ref 101 [],.str text],.str buf =>
      (write buf text).map fun (r,next) => (r,s.set 101 (.str next))
  | _,_,_ => none⟩

def runFmt (img : Array String) (write : Write) (q : Query) (buf : String) (fuel : Nat) :
    Option (Val × Val) :=
  if check img then
    (run (world write) code fuel 0 (frame q buf)).map (fun s => (s 0,s 101))
  else none

/-- Complete captured formatter body. It selects the source Query Debug label
and performs exactly one direct write_str with that string. The library
service may succeed, produce an error/partial buffer, or be unavailable;
the first-party selection is not delegated to it. -/
theorem fmt_exact (img : Array String) (gate : check img = true)
    (write : Write) (q : Query) (buf : String) (extra : Nat) :
    runFmt img write q buf (extra+4) =
      (write buf (label q)).map (fun (r,next) => (r,.str next)) := by
  cases q <;>
    (simp only [runFmt,gate,if_pos, label]
     rw [run.eq_2]
     simp [code,advance,frame,packet,label,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,world,tag,truth,List.find?_cons]
     rw [run.eq_2]
     simp [code,advance,frame,packet,label,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,world,tag,truth]
     rw [run.eq_2]
     simp [code,advance,frame,packet,label,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,world,tag,truth]
     try rfl)
  case empty => cases h : write buf "Empty" <;> simp [h,run.eq_2,assignAll,Store.set]
  case overlap => cases h : write buf "Overlap" <;> simp [h,run.eq_2,assignAll,Store.set]
  case includes => cases h : write buf "Includes" <;> simp [h,run.eq_2,assignAll,Store.set]
  case equivalent => cases h : write buf "Equivalent" <;> simp [h,run.eq_2,assignAll,Store.set]
  case membership => cases h : write buf "Match" <;> simp [h,run.eq_2,assignAll,Store.set]

def appendWrite : Write := fun buf text => some (.node "Ok" [.node "" []],buf++text)

theorem fmt_append (img : Array String) (gate : check img = true)
    (q : Query) (buf : String) (extra : Nat) :
    runFmt img appendWrite q buf (extra+4) =
      some (.node "Ok" [.node "" []],.str (buf++label q)) := by
  rw [fmt_exact img gate]; rfl

end RegexRel.OneReader.QueryFmt
