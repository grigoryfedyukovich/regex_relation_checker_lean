import RegexRel.OneReader.SizeCountRepeatModel
namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
open RustAstAdapter (Expr)

def decodeOutcome : Val → Option (Except Refusal Nat)
  | .node "Ok" [.nat n] => some (.ok n)
  | .node "Err" [.node "DepthLimit" []] => some (.error .depthLimit)
  | .node "Err" [.node "StateLimit" []] => some (.error .stateLimit)
  | _ => none

theorem decode_outcome (r : Except Refusal Nat) : decodeOutcome (outcome r) = some r := by
  cases r with
  | ok n => rfl
  | error why => cases why <;> rfl

/-- Actual captured wrapper followed by checked result decoding. Failure to
admit the capture, word range, interpreter budget or result shape is none;
a compiled program's Size/Depth refusal is an explicit Except error. -/
def checkedRequired (img : Array String) (e : Expr) (cap fuel : Nat) :
    Option (Except Refusal Nat) :=
  (execute img e cap fuel).bind decodeOutcome

theorem checkedRequired_exact (img : Array String) (e : Expr) (cap fuel : Nat)
    (gate : check img = true) (width : cap < word) (enough : 2*sizeOf e+1 ≤ fuel) :
    checkedRequired img e cap (fuel+1) = some (required e cap) := by
  simp [checkedRequired,required_tree_checked img e cap fuel gate width enough,decode_outcome]

/-- Uniform continuation for parser/builder/worker integration; the count or
diagnostic is obtained by actually running the certified size wrapper. -/
def withCheckedSize {α : Type} (img : Array String) (e : Expr) (cap fuel : Nat)
    (ok : Nat → α) (err : Refusal → α) : Option α :=
  (checkedRequired img e cap fuel).map fun
    | .ok n => ok n
    | .error why => err why

theorem withCheckedSize_exact {α : Type} (img : Array String) (e : Expr) (cap fuel : Nat)
    (ok : Nat → α) (err : Refusal → α) (gate : check img = true)
    (width : cap < word) (enough : 2*sizeOf e+1 ≤ fuel) :
    withCheckedSize img e cap (fuel+1) ok err =
      some (match required e cap with | .ok n => ok n | .error why => err why) := by
  simp [withCheckedSize,checkedRequired_exact img e cap fuel gate width enough]

end RegexRel.OneReader.SizeRec
