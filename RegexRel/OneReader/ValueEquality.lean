import RegexRel.OneReader.MirRun

/-! An executable check on argument tuples when entering a typed callee.
Both implications are kernel checked, including aggregate fields and paths.
This is a linkage check, not Rust's implementation of PartialEq. -/
namespace RegexRel.OneReader.ValueEquality

mutual
def same : Val → Val → Bool
  | .nat a, .nat b => a == b
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .int a, .int b => a == b
  | .char a, .char b => a == b
  | .node a xs, .node b ys => a == b && fields xs ys
  | .ref a xs, .ref b ys => a == b && xs == ys
  | .dynRef t a xs, .dynRef u b ys => t == u && a == b && xs == ys
  | .boxPointer t p a xs, .boxPointer u q b ys => t == u && p == q && a == b && xs == ys
  | .rawPointer w p a xs, .rawPointer z q b ys => w == z && p == q && a == b && xs == ys
  | .erasedPointer a, .erasedPointer b => a == b
  | .released,.released => true
  | _,_ => false
def fields : List Val → List Val → Bool
  | [],[] => true
  | x :: xs, y :: ys => same x y && fields xs ys
  | _,_ => false
end

mutual
@[simp] theorem same_iff (x y : Val) : same x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [same, and_assoc]
  all_goals rw [fields_iff]; intros; rfl
@[simp] theorem fields_iff (x y : List Val) : fields x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [fields]
  rw [same_iff,fields_iff]
end
end RegexRel.OneReader.ValueEquality
