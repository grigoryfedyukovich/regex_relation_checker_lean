module

public import RegexRel.MatchRelA4OutputCapacity

@[expose] public section
namespace RegexRel.MatchRelA4TextCapacity

open MatchCLI (Reply)
open MatchJSON (Text lit dec)
open MatchRelA4NumericWidths (MachineReport)
open MatchRelA4OutputCapacity (bytes bytes_append utf_bytes decimal_bytes quoted_capacity)

set_option maxRecDepth 8192

theorem single_byte (c : Char) : bytes [c] = c.utf8Size := by
  simp only [bytes, List.utf8Encode_singleton, List.size_toByteArray, String.length_utf8EncodeChar]

theorem bytes_cons (c : Char) (tail : Text) : bytes (c :: tail) = c.utf8Size + bytes tail := by
  change bytes ([c] ++ tail) = _
  rw [bytes_append, single_byte]

theorem literal_bytes (s : String) : bytes (lit s) = s.utf8ByteSize := by
  rw [← utf_bytes, MatchCLI.utf, lit, String.ofList_toList, String.size_toByteArray]

theorem word_digits (n : Nat) (width : n < 2^64) : bytes (dec n) ≤ 20 := by
  rw [decimal_bytes, dec]
  exact (Nat.length_toDigits_le_iff (by decide) (by decide)).2 (width.trans (by decide))

theorem stats_capacity (reply : Reply) (typed : MachineReport reply) :
    bytes (MatchText.states (MatchText.metrics reply).1) ≤ 162 := by
  let f := (MatchText.metrics reply).1
  have cap : f.cap < 2^64 := by cases reply <;> exact typed.cap
  have timeout : f.timeout < 2^64 := by cases reply <;> exact typed.timeout
  have l := word_digits f.counters.left typed.left
  have v := word_digits f.counters.visited typed.visited
  have g := word_digits f.counters.generated typed.generated
  have c := word_digits f.cap cap
  have t := word_digits f.timeout timeout
  change bytes (MatchText.states f) ≤ 162
  simp only [MatchText.states, bytes_append]
  have a : bytes (lit "states: left=") = 13 := by decide +kernel
  have b : bytes (lit ", right=-, product=") = 19 := by decide +kernel
  have d : bytes (lit " / ") = 3 := by decide +kernel
  have e : bytes (lit "; transitions=") = 14 := by decide +kernel
  have m : bytes (lit "; timeout=") = 10 := by decide +kernel
  have z : bytes (lit " ms") = 3 := by decide +kernel
  rw [a,b,d,e,m,z]
  omega

def bodyBudget : Reply → Nat
  | .normal doc =>
    match doc.pre.d with
    | .yes subject => 6 * subject.utf8ByteSize + 21
    | .no subject => subject.utf8ByteSize + 56
    | .unknown _ => 67
  | .declined doc => doc.issue.message.utf8ByteSize + (MatchCLI.hint doc.issue.tip).utf8ByteSize + 99

theorem body_capacity (reply : Reply) (typed : MachineReport reply) :
    bytes (MatchText.body reply) ≤ bodyBudget reply := by
  cases reply with
  | normal doc =>
    rcases doc with ⟨⟨decision, settings, counters, phases⟩, rendering⟩
    cases decision with
    | yes subject =>
      change bytes (MatchText.yesLead ++ MatchJSON.quoted subject) ≤ 6 * subject.utf8ByteSize + 21
      rw [bytes_append, show bytes MatchText.yesLead = 19 by decide +kernel]
      have := quoted_capacity subject
      omega
    | no subject =>
      change bytes (MatchText.noLead ++ lit subject) ≤ subject.utf8ByteSize + 56
      rw [bytes_append, show bytes MatchText.noLead = 56 by decide +kernel, literal_bytes]
      omega
    | unknown exceeded =>
      cases exceeded
      · change bytes (MatchText.stopLead ++ MatchText.reason false) ≤ 67
        decide +kernel
      · change bytes (MatchText.stopLead ++ MatchText.reason true) ≤ 67
        decide +kernel
  | declined doc =>
    have start := word_digits doc.issue.loc.start typed.detail.1
    have stop := word_digits doc.issue.loc.stop typed.detail.2
    change bytes (MatchText.rejectLead ++ (lit doc.issue.message ++ MatchText.issueTail doc.issue)) ≤ _
    simp only [MatchText.issueTail, bodyBudget, bytes_append]
    have a : bytes MatchText.rejectLead = 20 := by decide +kernel
    have d : bytes (lit "\ninput: regex\nlocation: bytes ") = 30 := by decide +kernel
    have e : bytes (lit "..") = 2 := by decide +kernel
    have h : bytes (lit "\nhint: ") = 7 := by decide +kernel
    rw [a, d, e, h, literal_bytes, literal_bytes]
    omega

theorem draft_text_capacity (stats : Bool) (reply : Reply) (typed : MachineReport reply) :
    bytes (MatchText.beforeTiming stats reply) ≤
      bodyBudget reply + (if MatchText.verbose stats reply then 189 else 1) := by
  have body := body_capacity reply typed
  have states := stats_capacity reply typed
  unfold MatchText.beforeTiming
  split
  · simp only [bytes_append, bytes_cons]
    have marker : bytes MatchText.slot = 24 := by decide +kernel
    have nl : '\n'.utf8Size = 1 := by decide
    rw [marker, nl, show bytes [] = 0 from rfl]
    omega
  · rw [bytes_append, show bytes ['\n'] = 1 by decide +kernel]
    omega

theorem source_text_budget (stats : Bool) (reply : Reply) (typed : MachineReport reply)
    (fits : MatchCLI.FitsTime (.result reply)) (cap : Nat)
    (room : bodyBudget reply + (if MatchText.verbose stats reply then 526 else 338) ≤ cap)
    (addressable : cap < 2^64) : (MatchText.bytes stats reply).size ≤ cap := by
  have draft := draft_text_capacity stats reply typed
  apply (MatchRelA4OutputCapacity.pinned_text_capacity stats reply fits cap _ addressable).1
  split at room <;> rename_i h
  · rw [ite_eq_left h] at draft
    omega
  · rw [ite_eq_right h] at draft
    omega

/-- Without a footer marker or a collision in compact text, only the
    terminal LF contributes beyond the unmodified report body. -/
theorem compact_marker_absent_budget (stats : Bool) (reply : Reply)
    (quiet : MatchText.verbose stats reply = false)
    (absent : MatchText.locate MatchText.slot (MatchText.body reply ++ ['\n']) = none) :
    (MatchText.bytes stats reply).size = bytes (MatchText.body reply) + 1 := by
  rw [MatchText.bytes, utf_bytes, MatchText.render, MatchText.beforeTiming, quiet]
  change bytes (MatchText.finishText _ _ (MatchText.body reply ++ ['\n'])) = _
  rw [MatchText.finishText, MatchText.replaceLast, absent, bytes_append]
  rfl

end RegexRel.MatchRelA4TextCapacity
