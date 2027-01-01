import RegexRel.OneReader.ReportHelpers

/-! Actual shared terminal report construction, used by both relation
searches for exhaustion, timeout and state limit. Only the supplied clock
observation and its standard-library conversion remain service values. -/
namespace RegexRel.OneReader.RelationStopped
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)

def capture : Capture := ⟨14477,14490,
  "fn analysis::stopped_result(_1: BackendStatus, _2: usize, _3: usize, _4: Instant) -> BackendResult {",
  [(["_5 = std::option::Option::<std::string::String>::None;",
     "_6 = std::option::Option::<std::string::String>::None;","_10 = &_4;"],
     "_9 = Instant::elapsed(move _10) -> [return: bb1, unwind unreachable];"),
   (["_8 = &_9;"],"_7 = Duration::as_millis(move _8) -> [return: bb2, unwind unreachable];"),
   (["_0 = BackendResult { status: copy _1, witness: move _5, relation: move _6, visited_states: copy _2, generated_transitions: copy _3, analysis_ms: move _7, witness_extraction_ms: const 0_u128 };"],
     "return;")]⟩

private def arg (i : Nat) : Arg := .at ⟨i,[]⟩
def body : CheckedBody := ⟨capture,
  [⟨[(⟨5,[]⟩,.make "None" []),(⟨6,[]⟩,.make "None" []),(⟨10,[]⟩,.ref ⟨4,[]⟩)],
      .call ⟨9,[]⟩ "Instant::elapsed" [arg 10] 1⟩,
   ⟨[(⟨8,[]⟩,.ref ⟨9,[]⟩)],.call ⟨7,[]⟩ "Duration::as_millis" [arg 8] 2⟩,
   ⟨[(⟨0,[]⟩,.make "BackendResult" [arg 1,arg 5,arg 6,arg 2,arg 3,arg 7,.nat 0])],.ret⟩]⟩
#guard decide (compile capture.text = some body.code)

def frame (status : Val) (visited generated started : Nat) : Store
  | 1 => status
  | 2 => .nat visited
  | 3 => .nat generated
  | 4 => .nat started
  | _ => .released

def world (elapsed : Nat) : World :=
  ⟨fun _ => 0, fun _ => none, fun name args s =>
    match name,args with
    | "Instant::elapsed",[.ref 4 []] => some (.node "Duration" [.nat elapsed],s)
    | "Duration::as_millis",[.ref 9 []] =>
      match s 9 with
      | .node "Duration" [.nat ns] => some (.nat (ns/1000000),s)
      | _ => none
    | _,_ => none⟩

def expected (status : Val) (visited generated elapsed : Nat) : Val :=
  .node "BackendResult" [status,.node "None" [],.node "None" [],.nat visited,
    .nat generated,.nat (elapsed/1000000),.nat 0]

def invoke (img : Array String) (status : Val) (visited generated started elapsed : Nat) : Option Val :=
  body.invoke img (world elapsed) (frame status visited generated started)

theorem exact {img : Array String} (ok : body.check img = true) (status : Val)
    (visited generated started elapsed : Nat) :
    invoke img status visited generated started elapsed = some (expected status visited generated elapsed) := by
  rw [invoke,body.invoke_eq ok]
  rfl

theorem denied {img : Array String} (bad : body.check img = false) (status : Val)
    (visited generated started elapsed : Nat) :
    invoke img status visited generated started elapsed = none := by simp [invoke,CheckedBody.invoke,bad]

end RegexRel.OneReader.RelationStopped
