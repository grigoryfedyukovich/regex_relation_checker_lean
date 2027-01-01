import RegexRel.OneReader.RelationValidatorPrefix
import RegexRel.OneReader.RelationValidatorSuffix

namespace RegexRel.OneReader.RelationValidator
open Validate (Report report witness times)
open RustSearchMachine (ProductQuery)
open MatchValidatorService (replay refreshInput)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def binaryExpected (r : Report) (text : String) (a b : Bool) (tag : Option String)
    (updated old : Val) : Val × Val × Val :=
  match tag with
  | none => (binaryError text a b,report r (times r.timings),.released)
  | some t => (okValue,report (relabel r t) updated,.node "retired" [old])

def emptyExpected (r : Report) (text : String) (a : Bool)
    (updated old : Val) : Val × Val × Val :=
  if a then (okValue,report (relabel r "in_language") updated,.node "retired" [old])
  else (emptyError text,report r (times r.timings),.released)

/-- All binary validator input reports without a witness terminate in
the bypass. Neither graph replay nor timing refresh is reached. -/
theorem invoke_binary_bypass {image : Array String} (gate : binaryCheck image = true)
    (elapsed : Nat) (r : Report) (rawLeft rawRight : Val) (q : ProductQuery)
    (missing : r.witness = none) :
    ∃ fuel, ∀ k,
      invokeBinary image elapsed (report r (times r.timings)) rawLeft rawRight q (fuel+k) =
        some (okValue,report r (times r.timings),.released) :=
  binaryInvoke_of_returns gate (binary_bypass_returns image elapsed r rawLeft rawRight q missing)

theorem invoke_empty_bypass {image : Array String} (gate : emptyCheck image = true)
    (elapsed : Nat) (r : Report) (raw : Val) (missing : r.witness = none) :
    ∃ fuel, ∀ k, invokeEmpty image elapsed (report r (times r.timings)) raw (fuel+k) =
      some (okValue,report r (times r.timings),.released) :=
  emptyInvoke_of_returns gate (empty_bypass_returns image elapsed r raw missing)

/-- Exact all-present paths of the actual binary validator, with
refresh success required only when the classifier accepts. -/
theorem binary_present_returns {image : Array String} (classifierGate : RelationClassifier.check image = true)
    (elapsed : Nat) (r : Report) (rawLeft rawRight : Val) (q : ProductQuery)
    (text : String) (old length updated : Val) (a b : Bool)
    (present : r.witness = some (.str text,old,length))
    (leftReplay : replay image rawLeft text = some (.bool a))
    (rightReplay : replay image rawRight text = some (.bool b))
    (refreshed : (RelationClassifier.label q a b).isSome = true →
      BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    Returns (world image elapsed) binaryCode 0
      (binaryStart (report r (times r.timings)) rawLeft rawRight q)
      (fun t => returnTriple t = binaryExpected r text a b (RelationClassifier.label q a b) updated old) := by
  have classified := RelationClassifier.exact classifierGate q a b
  apply binary_present_prefix image elapsed r _ rawLeft rawRight q text old length .released a b
    (RelationClassifier.label q a b) present rfl rfl rfl rfl rfl rfl leftReplay rightReplay classified
  intro t one five nine ten thirteen classified' held history
  cases eq : RelationClassifier.label q a b with
  | none =>
    simp [eq,binaryExpected]
    exact binary_mismatch_suffix image elapsed t r text old length .released a b present five ten thirteen held history
  | some tag =>
    simp [eq, binaryExpected]
    apply binary_accept_suffix image elapsed t r text tag old length updated present one five nine
      _ held
    · exact refreshed (by simp [eq])
    · simpa [eq,RelationClassifier.optValue] using classified'

theorem empty_present_returns (image : Array String) (elapsed : Nat) (r : Report)
    (raw : Val) (text : String) (old length updated : Val) (a : Bool)
    (present : r.witness = some (.str text,old,length))
    (replayed : replay image raw text = some (.bool a))
    (refreshed : a = true → BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    Returns (world image elapsed) emptyCode 0 (emptyStart (report r (times r.timings)) raw)
      (fun t => returnTriple t = emptyExpected r text a updated old) := by
  apply empty_present_prefix image elapsed r _ raw text old length .released a present rfl rfl rfl rfl replayed
  intro t one three seven eight held history
  cases a
  · exact empty_mismatch_suffix image elapsed t r text old length .released present three held history
  · exact empty_accept_suffix image elapsed t r text old length updated present one three seven held (refreshed rfl)

theorem invoke_binary_present {image : Array String} (gate : binaryCheck image = true)
    (elapsed : Nat) (r : Report) (rawLeft rawRight : Val) (q : ProductQuery)
    (text : String) (old length updated : Val) (a b : Bool)
    (present : r.witness = some (.str text,old,length))
    (leftReplay : replay image rawLeft text = some (.bool a))
    (rightReplay : replay image rawRight text = some (.bool b))
    (refreshed : (RelationClassifier.label q a b).isSome = true →
      BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    ∃ fuel, ∀ k,
      invokeBinary image elapsed (report r (times r.timings)) rawLeft rawRight q (fuel+k) =
        some (binaryExpected r text a b (RelationClassifier.label q a b) updated old) :=
  binaryInvoke_of_returns gate (binary_present_returns (binaryCheck_parts gate).2 elapsed r rawLeft rawRight q
    text old length updated a b present leftReplay rightReplay refreshed)

theorem invoke_empty_present {image : Array String} (gate : emptyCheck image = true)
    (elapsed : Nat) (r : Report) (raw : Val) (text : String) (old length updated : Val) (a : Bool)
    (present : r.witness = some (.str text,old,length)) (replayed : replay image raw text = some (.bool a))
    (refreshed : a = true → BaseReport.refreshValue image (refreshInput r elapsed) = some updated) :
    ∃ fuel, ∀ k, invokeEmpty image elapsed (report r (times r.timings)) raw (fuel+k) =
      some (emptyExpected r text a updated old) :=
  emptyInvoke_of_returns gate (empty_present_returns image elapsed r raw text old length updated a present replayed refreshed)

end RegexRel.OneReader.RelationValidator
