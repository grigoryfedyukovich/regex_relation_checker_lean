import RegexRel.OneReader.SizeRecArithmetic

namespace RegexRel.OneReader.SizeRec
open RustAstAdapter (Expr)

set_option maxHeartbeats 6000000

theorem frame_override (s : Store) (a b c : Val) :
    frame ((s.set 1 a).set 2 b) [a,b,c] = frame s [a,b,c] := by
  rw [frame3,frame3]
  funext i
  by_cases h₁ : i = 1 <;> by_cases h₂ : i = 2 <;> by_cases h₃ : i = 3 <;>
    simp [Store.set,h₁,h₂,h₃]

theorem required_exact (e : Expr) (cap fuel : Nat) :
    requiredRun e cap (fuel+1) = count e cap 1 fuel := by
  rw [requiredRun,declared_wrapper,count]
  simp only [invoke,frame_override,Option.map_map,Function.comp_def]

theorem required_checked (img : Array String) (e : Expr) (cap fuel : Nat)
    (admitted : check img = true) (width : cap < word) :
    execute img e cap (fuel+1) = count e cap 1 fuel := by
  simp [execute,admitted,width,required_exact]

end RegexRel.OneReader.SizeRec
