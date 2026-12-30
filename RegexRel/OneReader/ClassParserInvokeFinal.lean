import RegexRel.OneReader.ClassParserInvoke
import RegexRel.OneReader.ClassParserFinal
import RegexRel.OneReader.ClassParserDiagnosticFinal

/-! Public child-call adapter for a foreign parser frame. This theorem is
the handoff to parse_atom/recursive parser proofs; Config rebasing is
proved, not a hidden first-party execution premise. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RegexSourceLanguage (Policy)

theorem invokeClass_model_linked {img : Array String} (gate : fullCheck img = true)
    (p : Policy) (fields : List Val) (input : String) (classStart : Nat) (originalConfig : Val)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) (ranges : List Interval) (stop : Nat)
    (parsed : RustParserClass.parseClass p input classStart = .ok (ranges,stop)) :
    ∃ clipFuel fuel, ∀ extra, invokeClass img clipFuel (fuel+extra)
      (Cursor.parser input (classStart+1) originalConfig).encoded (cfgValue p.alphabet fields) (currentOffset input classStart) =
      some (ok (expr (.node "CharSet" [CharSets.charset ranges]) (currentOffset input classStart)
        (currentOffset input stop)),(Cursor.parser input stop originalConfig).encoded) := by
  obtain ⟨clipFuel,fuel,ran⟩ := class_model_linked gate p fields input classStart len scalarFits bytes ranges stop parsed
  exact ⟨clipFuel,fuel,fun extra => invokeClass_exact_of_local input (classStart+1) stop (currentOffset input classStart)
    (cfgValue p.alphabet fields) originalConfig _ (ran extra)⟩

theorem invokeClass_body_exact {img : Array String} (gate : fullCheck img = true)
    (mode : Alphabet) (fields : List Val) (input : String) (start pos : Nat) (originalConfig : Val)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) (bounded : pos ≤ input.toList.length) :
    ∃ out stop clip fuel, classSpec mode input pos start = some (out,stop) ∧
      ∀ extra, invokeClass img clip (fuel+extra) (Cursor.parser input pos originalConfig).encoded (cfgValue mode fields) start =
        some (out,(Cursor.parser input stop originalConfig).encoded) := by
  obtain ⟨out,stop,clip,fuel,spec,ran⟩ := class_body_exact gate mode fields input start pos len scalarFits bytes bounded
  exact ⟨out,stop,clip,fuel,spec,fun extra => invokeClass_exact_of_local input pos stop start
    (cfgValue mode fields) originalConfig out (ran extra)⟩

end RegexRel.OneReader.ClassParser
