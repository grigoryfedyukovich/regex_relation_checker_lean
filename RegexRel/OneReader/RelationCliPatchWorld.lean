import RegexRel.OneReader.RelationCliPatchCode
import RegexRel.SourceMatch.JsonOutEdit
import RegexRel.OneReader.MatchRouteCode

/-! Actual JSON numeric patch services. String formatting, byte length,
first-match str::find, UTF-8 replace_range and destructor are E3 calls.
The first-party choice of needle, replacement, branch and range is made
only by the captured Rust body. -/
namespace RegexRel.OneReader.RelationCliPatch
open RegexRel.SourceMatch.JsonOut
open MatchJSON (marker lit dec)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def needle (field : String) (n : Nat) : String := String.ofList (marker (lit field) ++ dec n)
def errMsg (field : String) : String := String.ofList (missing field).message
def numberFmt : String := "b\"\\x01\\\"\\xc0\\x03\\\": \\xc0\\x00"
def errorFmt : String := "b\"2internal error while finalizing JSON timing field \\xc0\\x00"
def display (v : Val) := Val.node "Display" [v]
def debug (v : Val) := Val.node "Debug" [v]
def args (fmt : String) (vs : List Val) : Val := .node "Arguments" [.str fmt,.node "[]" vs]
def unitVal : Val := .node "()" []
def dropSlot : Nat := 90
def tags : String → Nat | "Some" => 1 | _ => 0

def world : World where
  tagNumber := tags
  const name := if name == "INTERNAL_ERROR_EXIT" then some (.nat 3) else none
  call name xs s :=
    match name,xs with
    | "core::fmt::rt::Argument::<'_>::new_display::<&str>",[r] => do
      let (none,.str v) ← receiver s r | none
      return (display (.str v),s)
    | "core::fmt::rt::Argument::<'_>::new_display::<u128>",[r] => do
      let (none,.nat v) ← receiver s r | none
      return (display (.nat v),s)
    | "core::fmt::rt::Argument::<'_>::new_debug::<&str>",[r] => do
      let (none,.str v) ← receiver s r | none
      return (debug (.str v),s)
    | "Arguments::<'_>::new::<9, 2>",[.str fmt,r] => do
      let (none,.node "[]" vs) ← receiver s r | none
      guard (fmt == numberFmt && vs.length == 2)
      return (args fmt vs,s)
    | "Arguments::<'_>::new::<53, 1>",[.str fmt,r] => do
      let (none,.node "[]" vs) ← receiver s r | none
      guard (fmt == errorFmt && vs.length == 1)
      return (args fmt vs,s)
    | "format",[.node "Arguments" [.str fmt,.node "[]" [.node "Display" [.str f],.node "Display" [.nat n]]]] =>
      if fmt == numberFmt then some (.str (needle f n),s) else none
    | "format",[.node "Arguments" [.str fmt,.node "[]" [.node "Debug" [.str f]]]] =>
      if fmt == errorFmt then some (.str (errMsg f),s) else none
    | "must_use::<std::string::String>",[.str v] => some (.str v,s)
    | "<std::string::String as Deref>::deref",[r] => do
      let (none,.str v) ← receiver s r | none
      return (.str v,s)
    | "core::str::<impl str>::find::<&std::string::String>",[.str v,r] => do
      let (none,.str p) ← receiver s r | none
      let ix := find v.toByteArray p.toByteArray
      return ((match ix with | none => .node "None" [] | some i => .node "Some" [.nat i]),s)
    | "std::string::String::len",[r] => do
      let (none,.str v) ← receiver s r | none
      return (.nat v.toByteArray.size,s)
    | "std::string::String::replace_range::<std::ops::Range<usize>>",[.ref owner [],.node "Range" [.nat i,.nat j],.str replacement] => do
      let .str draft := s owner | none
      let out ← MatchBytes.replaceRange draft.toByteArray replacement.toByteArray i j
      let text ← String.fromUTF8? out
      return (unitVal,s.set owner (.str text))
    | "@drop",[.ref owner [],.str v] =>
      if owner = 5 || owner = 16 then
        some (unitVal,s.set dropSlot (MatchRoute.record (s dropSlot) owner (.str v)))
      else none
    | _,_ => none

def frame (draft field : String) (old new : Nat) : Store :=
  let seed : Store := fun _ => .released
  ((((seed.set 1 (.ref 80 [])).set 2 (.str field)).set 3 (.nat old)).set 4 (.nat new)).set 80 (.str draft)

def observe (s : Store) : Val × Val × Val := (s 0,s 80,s dropSlot)

def invoke (cli : Array String) (draft field : String) (old new : Nat) : Option (Val × Val × Val) := do
  guard (check cli && (field == "rendering_ms" || field == "total_ms") &&
    decide (old < 2^128 ∧ new < 2^128 ∧ draft.toByteArray.size < 2^64))
  let code ← compileTyped localTypes patchCapture.text
  (run world code 27 0 (frame draft field old new)).map observe

theorem needle_bytes (field : String) (n : Nat) :
    (needle field n).toByteArray = formatArg field n := by
  rw [format_arg]
  rfl


def f0 (s : Store) (field : String) : Store :=
  s |>.set 9 (.ref 2 []) |>.set 10 (.ref 3 []) |>.set 8 (.node "" [.ref 2 [],.ref 3 []]) |>.set 51 (.ref 2 []) |>.set 12 (display (.str field))
def f1 (s : Store) (old : Nat) : Store := (s.set 52 (.ref 3 [])).set 13 (display (.nat old))
def f2 (s : Store) (field : String) (old : Nat) : Store :=
  let p := display (.str field)
  let o := display (.nat old)
  s |>.set 11 (.node "[]" [p,o]) |>.set 14 (.str numberFmt) |>.set 15 (.ref 11 []) |>.set 7 (args numberFmt [p,o])
def f3 (s : Store) (field : String) (old : Nat) : Store := s.set 6 (.str (needle field old))
def f4 (s : Store) (field : String) (old : Nat) : Store := s.set 5 (.str (needle field old))
def f5 (s : Store) (field : String) : Store :=
  s |>.set 20 (.ref 2 []) |>.set 21 (.ref 4 []) |>.set 19 (.node "" [.ref 2 [],.ref 4 []]) |>.set 53 (.ref 2 []) |>.set 23 (display (.str field))
def f6 (s : Store) (new : Nat) : Store := (s.set 54 (.ref 4 [])).set 24 (display (.nat new))
def f7 (s : Store) (field : String) (new : Nat) : Store :=
  let p := display (.str field)
  let n := display (.nat new)
  s |>.set 22 (.node "[]" [p,n]) |>.set 25 (.str numberFmt) |>.set 26 (.ref 22 []) |>.set 18 (args numberFmt [p,n])
def f8 (s : Store) (field : String) (new : Nat) : Store := s.set 17 (.str (needle field new))
def f9 (s : Store) (field : String) (new : Nat) : Store := s.set 16 (.str (needle field new))
def f10 (s : Store) (draft : String) : Store := (s.set 40 (.ref 80 [])).set 39 (.str draft)

def afterFormat (draft field : String) (old new : Nat) : Store :=
  let s := frame draft field old new
  f10 (f9 (f8 (f7 (f6 (f5 (f4 (f3 (f2 (f1 (f0 s field) old) field old) field old) field old) field) new) field new) field new) field new) draft

private theorem run_step {w code p q s t c fuel} (at_ : code[p]? = some c)
    (live : c.last ≠ .ret) (moved : advance w c s = some (q,t)) :
    run w code (fuel+1) p s = run w code fuel q t := by
  unfold advance at moved
  obtain ⟨mid,body,step⟩ := Option.bind_eq_some_iff.mp moved
  simp [run,at_,live,body,step]

theorem format_prefix (draft field : String) (old new : Nat) :
    run world patchCode 27 0 (frame draft field old new) =
      run world patchCode 16 15 (afterFormat draft field old new) := by
  let s0 := frame draft field old new
  let s1 := f0 s0 field
  let s2 := f1 s1 old
  let s3 := f2 s2 field old
  let s4 := f3 s3 field old
  let s5 := f4 s4 field old
  let s6 := f5 s5 field
  let s7 := f6 s6 new
  let s8 := f7 s7 field new
  let s9 := f8 s8 field new
  let s10 := f9 s9 field new
  let s11 := f10 s10 draft
  change run world patchCode 27 0 s0 = run world patchCode 16 15 s11
  have step0 : advance world patchCode[0] s0 = some (1,s1) := rfl
  rw [run_step (code:=patchCode) (p:=0) (fuel:=26) rfl (by decide) step0]
  have step1 : advance world patchCode[1] s1 = some (2,s2) := rfl
  rw [run_step (code:=patchCode) (p:=1) (fuel:=25) rfl (by decide) step1]
  have step2 : advance world patchCode[2] s2 = some (3,s3) := rfl
  rw [run_step (code:=patchCode) (p:=2) (fuel:=24) rfl (by decide) step2]
  have step3 : advance world patchCode[3] s3 = some (4,s4) := rfl
  rw [run_step (code:=patchCode) (p:=3) (fuel:=23) rfl (by decide) step3]
  have step4 : advance world patchCode[4] s4 = some (5,s5) := rfl
  rw [run_step (code:=patchCode) (p:=4) (fuel:=22) rfl (by decide) step4]
  have step5 : advance world patchCode[5] s5 = some (6,s6) := rfl
  rw [run_step (code:=patchCode) (p:=5) (fuel:=21) rfl (by decide) step5]
  have step6 : advance world patchCode[6] s6 = some (7,s7) := rfl
  rw [run_step (code:=patchCode) (p:=6) (fuel:=20) rfl (by decide) step6]
  have step7 : advance world patchCode[7] s7 = some (8,s8) := rfl
  rw [run_step (code:=patchCode) (p:=7) (fuel:=19) rfl (by decide) step7]
  have step8 : advance world patchCode[8] s8 = some (9,s9) := rfl
  rw [run_step (code:=patchCode) (p:=8) (fuel:=18) rfl (by decide) step8]
  have step9 : advance world patchCode[9] s9 = some (10,s10) := rfl
  rw [run_step (code:=patchCode) (p:=9) (fuel:=17) rfl (by decide) step9]
  have step10 : advance world patchCode[10] s10 = some (15,s11) := rfl
  rw [run_step (code:=patchCode) (p:=10) (fuel:=16) rfl (by decide) step10]

end RegexRel.OneReader.RelationCliPatch
