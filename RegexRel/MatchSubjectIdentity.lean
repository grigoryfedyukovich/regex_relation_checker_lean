module

public import RegexRel.MatchEarlyExit
public import RegexRel.RustPublicParsedMatch
public import RegexRel.RustUtf8Order

@[expose] public section
namespace RegexRel.MatchSubjectIdentity

open RustPublicParsedMatch (sourceWord)
open RustUtf8Order (bytes encodeChars charBytes)
open RustDebugChar (ofChar toChar)
open RustNfaArena

def encode (w : List Scalar) : List Nat :=
  encodeChars (w.map toChar)

theorem source_length (s : String) : (sourceWord s).length = s.length := by
  simp [sourceWord, String.length_toList]

theorem encode_source (s : String) : encode (sourceWord s) = bytes s := by
  rw [RustUtf8Order.bytes_eq_encodeChars]
  simp [encode, sourceWord, List.map_map, Function.comp_def]

theorem identity (s t : String) :
    sourceWord s = sourceWord t ↔ bytes s = bytes t := by
  constructor
  · intro h
    rw [← encode_source, ← encode_source, h]
  · intro h
    exact congrArg sourceWord (RustUtf8Order.bytes_injective h)

theorem split_at_cursor (s : String) (k : Nat) :
    encode ((sourceWord s).take k) ++ encode ((sourceWord s).drop k) = bytes s := by
  rw [← encode_source]
  unfold encode encodeChars
  rw [← List.flatMap_append, ← List.map_append, List.take_append_drop]

theorem scalar_le_bytes (w : List Scalar) : w.length ≤ (encode w).length := by
  induction w with
  | nil => simp
  | cons c rest ih =>
    have pos : 0 < (charBytes (toChar c)).length :=
      List.length_pos_of_ne_nil (RustUtf8Order.charBytes_ne_nil _)
    change (c :: rest).length ≤ (charBytes (toChar c) ++ encode rest).length
    rw [List.length_append, List.length_cons]
    omega

theorem replay_bytes {r g} (wf : NfaWF r g) (slots : Nat) (room : g.states.length ≤ slots)
    (s : String) :
    ∃ b k, MatchEarlyExit.replay g slots (sourceWord s) = some (b,k) ∧
      (b = true ↔ sourceWord s ∈ (interpret g wf).toMathlib.accepts) ∧
      k ≤ s.length ∧ k ≤ (encode ((sourceWord s).take k)).length ∧
      (encode ((sourceWord s).take k)).length ≤ (bytes s).length ∧
      (k < s.length → b = false) := by
  obtain ⟨b,k,ran,meaning,bound,early⟩ :=
    MatchEarlyExit.replay_total wf slots room (sourceWord s)
  have low := scalar_le_bytes ((sourceWord s).take k)
  rw [List.length_take, Nat.min_eq_left bound] at low
  rw [source_length] at early bound
  refine ⟨b,k,ran,meaning,bound,low,?_,early⟩
  rw [← split_at_cursor s k, List.length_append]
  exact Nat.le_add_right _ _

theorem multibyte_control : (sourceWord "雪a").length = 2 ∧
    encode ((sourceWord "雪a").take 1) = [233,155,170] := by decide +kernel

end RegexRel.MatchSubjectIdentity
