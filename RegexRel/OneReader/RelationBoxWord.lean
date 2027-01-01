import RegexRel.OneReader.MirRun

/-! Generic width proof prevents kernel expansion of enormous fixed-width
modular arithmetic in the two BFS Box alignment blocks. -/
namespace RegexRel.OneReader
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

theorem wordSubOneWidth (width p : Nat) (pos : 0 < p) (bound : p < 2 ^ width)
    (enabled : width ∈ [8,16,32,64,128]) (below : 1 < (2 : Nat)^width) :
    wordBinary "Sub" width p 1 = some (.nat (p-1)) := by
  have remains : p-1 < 2^width := by omega
  have step : p+2^width-1 = p-1+2^width := by omega
  have modulo : (p+2^width-1)%(2^width) = p-1 := by
    rw [step,Nat.add_mod_right,Nat.mod_eq_of_lt remains]
  simp [wordBinary,enabled,bound,below,modulo]

theorem wordSubOne64 (a : Nat) (positive : 0 < a) (fits : a < 2^64) :
    wordBinary "Sub" 64 a 1 = some (.nat (a-1)) :=
  wordSubOneWidth 64 a positive fits (by decide) (by decide)

end RegexRel.OneReader
