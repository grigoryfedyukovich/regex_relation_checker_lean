import RegexRel.OneReader.ParserGroupCode
import RegexRel.OneReader.AnchorProof
namespace RegexRel.OneReader.AlphabetFmt
open LinkedBodies (Capture)
open ParserGroupCode (Body)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def capture : Capture := ⟨32523,32530,
  "fn config::<impl at src/config.rs:7:23: 7:28>::fmt(_1: &Alphabet, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {",[
  (["_4 = discriminant((*_1));"],"switchInt(move _4) -> [0: bb3, 1: bb2, otherwise: bb1];"),
  ([],"unreachable;"),
  (["_3 = const \"Unicode\";"],"goto -> bb4;"),
  (["_3 = const \"Ascii\";"],"goto -> bb4;"),
  ([],"_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb5, unwind unreachable];"),
  ([],"return;")]⟩

def header : Array String := #["    debug self => _1;","    debug f => _2;",
  "    let mut _0: std::result::Result<(), std::fmt::Error>;",
  "    let mut _3: &str;","    let mut _4: isize;",""]
def types : List (Nat × String) := [(0,"std::result::Result<(), std::fmt::Error>"),
    (1,"&Alphabet"),(2,"&mut Formatter<'_>"),(3,"&str"),(4,"isize")]
def body : Body := ⟨capture,header,types⟩
def code : List Code := [
  ⟨[(⟨4,[]⟩,.disc ⟨1,[.deref]⟩)],.switch (.at ⟨4,[]⟩) [(0,3),(1,2)] (some 1)⟩,
  ⟨[],.stop⟩,
  ⟨[(⟨3,[]⟩,.use (.str "Unicode"))],.goto 4⟩,
  ⟨[(⟨3,[]⟩,.use (.str "Ascii"))],.goto 4⟩,
  ⟨[],.call ⟨0,[]⟩ "Formatter::<'_>::write_str" [.at ⟨2,[]⟩,.at ⟨3,[]⟩] 5⟩,
  ⟨[],.ret⟩]
#guard body.lower == some code
def check (img : Array String) : Bool := body.check img && body.lower == some code

def label (ascii : Bool) : String := if ascii then "Ascii" else "Unicode"
abbrev Write := String → String → Option (Val × String)
def tag : String → Nat | "Ascii" => 0 | "Unicode" => 1 | _ => 2

def frame (ascii : Bool) (buf : String) : Store :=
  (((Store.set (fun _ => Val.released) 100 (.node (label ascii) [])).set 101 (.str buf)).set 1 (.ref 100 [])).set 2 (.ref 101 [])
def world (write : Write) : World := ⟨tag,fun _ => none,fun name args s =>
  match name,args,s 101 with
  | "Formatter::<'_>::write_str",[.ref 101 [],.str text],.str buf =>
      (write buf text).map fun (r,next) => (r,s.set 101 (.str next))
  | _,_,_ => none⟩

def runFmt (img : Array String) (write : Write) (ascii : Bool) (buf : String) (fuel : Nat) :
    Option (Val × Val) :=
  if check img then
    (run (world write) code fuel 0 (frame ascii buf)).map (fun s => (s 0,s 101))
  else none

/-- Complete captured formatter body. It selects the source alphabet name
and performs exactly one direct write_str with that string. The library
service may succeed, produce an error/partial buffer, or be unavailable;
the first-party selection is not delegated to it. -/
theorem fmt_exact (img : Array String) (gate : check img = true)
    (write : Write) (ascii : Bool) (buf : String) (extra : Nat) :
    runFmt img write ascii buf (extra+4) =
      (write buf (label ascii)).map (fun (r,next) => (r,.str next)) := by
  cases ascii <;>
    (simp only [runFmt,gate,if_pos, label]
     rw [run.eq_2]
     simp [code,advance,frame,label,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,world,tag,truth,List.find?_cons]
     rw [run.eq_2]
     simp [code,advance,frame,label,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,world,tag,truth]
     rw [run.eq_2]
     simp [code,advance,frame,label,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,world,tag,truth]
     try rfl)
  case false => cases h : write buf "Unicode" <;> simp [h,run.eq_2,assignAll,Store.set]
  case true => cases h : write buf "Ascii" <;> simp [h,run.eq_2,assignAll,Store.set]

def appendWrite : Write := fun buf text => some (.node "Ok" [.node "" []],buf++text)

theorem fmt_append (img : Array String) (gate : check img = true)
    (ascii : Bool) (buf : String) (extra : Nat) :
    runFmt img appendWrite ascii buf (extra+4) =
      some (.node "Ok" [.node "" []],.str (buf++label ascii)) := by
  rw [fmt_exact img gate]; rfl

end RegexRel.OneReader.AlphabetFmt
