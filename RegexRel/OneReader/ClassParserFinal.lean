import RegexRel.OneReader.ClassParserGate
import RegexRel.OneReader.ClassParserModel
import RegexRel.OneReader.ClassParserAtomFinal

namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RegexSourceLanguage (Policy)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

/-- Complete compiled parse_class success, unbounded by fixture or a
chosen number of loop iterations, exactly the existing source-model
interval vector, span, returned parser cursor. -/
theorem class_model_linked {img : Array String} (gate : fullCheck img = true)
    (p : Policy) (fields : List Val) (input : String) (classStart : Nat)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) (ranges : List Interval) (stop : Nat)
    (parsed : RustParserClass.parseClass p input classStart = .ok (ranges,stop)) :
    ∃ clipFuel fuel, ∀ extra, checkedClass img clipFuel (fuel+extra) (ownerValue input (classStart+1))
      (cfgValue p.alphabet fields) (currentOffset input classStart) =
      some (ok (expr (.node "CharSet" [CharSets.charset ranges]) (currentOffset input classStart)
        (currentOffset input stop)),ownerValue input stop) := by
  simp only [fullCheck,Bool.and_eq_true] at gate
  obtain ⟨⟨⟨cls,esc⟩,_⟩,_⟩ := gate
  exact classSuccess_linked (classModel_of_check cls) (total_to_success (escapeBridge_exact esc))
    p fields input classStart len scalarFits bytes ranges stop parsed

end RegexRel.OneReader.ClassParser
