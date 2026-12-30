import RegexRel.OneReader.NumberLoop

namespace RegexRel.OneReader.Decimal
open RustParserStream RustParserNumber
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

/-- The independent existing source-model result, including the original
byte span and the position of the first offending digit on overflow. -/
def encodeModel : Except Overflow (Option Nat × Nat) → Val × Nat
  | .ok (a,pos) => (okVal (optionVal a),pos)
  | .error o => (errVal (overflowValue o.span.start o.span.stop),o.offendingCursor)

theorem model_exact (input : String) (pos : Nat) :
    readResult input (currentOffset input pos) pos 0 false =
    encodeModel (parseNumber input maximum pos) := by
  unfold readResult parseNumber encodeModel
  cases sc : scan maximum 0 (input.toList.drop pos) with
  | ok packet =>
    obtain ⟨n,a⟩ := packet
    by_cases h : n = 0 <;> simp [successful,h]
  | error n => simp [sourceSpan]

def runNumber (img : Array String) (s : Store) (fuel : Nat) : Option (Val × Val) := do
  guard (check img)
  let g ← numberRead
  let t ← run (world img) g fuel 0 (s.set 1 (.ref 40 []))
  return (t 0,t 40)

theorem linked {img : Array String} (ok : check img = true) (input : String) (pos : Nat)
    (cfg : Val) (s : Store) (held : s 40 = (Cursor.parser input pos cfg).encoded)
    (len : (charIndices input).length < bound) (fits : pos < bound)
    (bytes : input.utf8ByteSize < bound) :
    ∃ fuel, ∀ extra, runNumber img s (fuel+extra) =
      some ((encodeModel (parseNumber input maximum pos)).1,
        (Cursor.parser input (encodeModel (parseNumber input maximum pos)).2 cfg).encoded) := by
  have ran : Returns (world img) numberCode 0 (s.set 1 (.ref 40 []))
      (resultAt input cfg (readResult input (currentOffset input pos) pos 0 false)) := by
    have off (t : Store) (h : t 40 = (Cursor.parser input pos cfg).encoded) :=
      offsetService_exact ok input pos cfg t h len fits
    refine Returns.back rfl (by decide) (by
      simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
        End.next,truth,tags,world,Store.set,held,off]
      exact ⟨rfl,rfl⟩) ?_
    refine Returns.back rfl (by decide) (by
      simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
        End.next,truth,tags,world,Store.set]
      exact ⟨rfl,rfl⟩) ?_
    apply loop ok input cfg (currentOffset input pos) pos 0 false _ ?_ len fits bytes
    simp [loopInvariant,Store.set,held]
  obtain ⟨fuel, t, ⟨out,owner⟩, ran⟩ := ran
  refine ⟨fuel,fun extra => ?_⟩
  unfold runNumber
  rw [ok,numberLowered (available ok).2.2.1]
  change (run (world img) numberCode (fuel+extra) 0 (s.set 1 (.ref 40 []))).bind (fun u => some (u 0,u 40)) = _
  rw [ran extra]
  simp only [Option.bind_some,out,owner,model_exact]
end RegexRel.OneReader.Decimal
