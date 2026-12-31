import RegexRel.OneReader.GroupDepthProof
import RegexRel.SourceMatch.Nesting
import RegexRel.OneReader.FrontendErrorModel

namespace RegexRel.OneReader.GroupDepth
open RegexRel.SourceMatch

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def projectPos : Nesting.ClassPosition → Position
  | .outside => .outside
  | .opened => .opened
  | .negated => .negated
  | .inside => .inside

def project (st : Nesting.State) : ScanState :=
  ⟨projectPos st.position, st.escaped, st.depth⟩

theorem opening_model (p : Nesting.ClassPosition) (e : Bool) (ch : Char) :
    opening (projectPos p) e ch = Nesting.opening p e ch := by
  cases p <;> cases e <;> rfl

theorem step_model (st : Nesting.State) (ch : Char) :
    project (Nesting.step st ch) = step (project st) ch := by
  rcases st with ⟨p,e,d,t⟩
  cases e
  · cases p
    · by_cases b : ch = '['
      · subst ch; rfl
      · by_cases o : ch = '('
        · subst ch; rfl
        · by_cases c : ch = ')'
          · subst ch; rfl
          · simp only [Nesting.step, Bool.false_eq_true,↓reduceIte]
            simp [project,projectPos,step,b,o,c]
    · by_cases c : ch = '^'
      · subst ch; rfl
      · simp only [Nesting.step,Bool.false_eq_true,↓reduceIte]
        split <;> simp_all [project,projectPos,step]
    · rfl
    · by_cases c : ch = ']'
      · subst ch; rfl
      · simp only [Nesting.step,Bool.false_eq_true,↓reduceIte]
        split <;> simp_all [project,projectPos,step]
  · rfl

def encodeResult : Except MatchRelA4Unsupported.FrontendError Unit → Val
  | .ok () => okValue
  | .error e => .node "Err" [FrontendErrors.encoded e]

theorem scan_model (st : Nesting.State) (off : Nat) (cs : List Char) :
    scan (project st) off cs = encodeResult (Nesting.scanFrom st off cs) := by
  induction cs generalizing st off with
  | nil => rfl
  | cons ch rest ih =>
    simp only [scan,Nesting.scanFrom,Nesting.scanAt,project,
      opening_model]
    split
    · rename_i h
      have k : (Nesting.opening st.position st.escaped ch && st.depth == Nesting.limit) = true := h
      simp only [if_pos k]
      rfl
    · rename_i h
      have k : ¬ (Nesting.opening st.position st.escaped ch && st.depth == Nesting.limit) = true := h
      simp only [if_neg k]
      simpa [project,Nesting.scanFrom] using (show scan (step (project st) ch) (off+ch.utf8Size) rest =
          encodeResult (Nesting.scanFrom (Nesting.step st ch) (off+ch.utf8Size) rest) by
            rw [← step_model]; exact ih _ _)

theorem bytes_model (cs : List Char) : bytes cs = RustParserStream.byteWidth cs := by
  induction cs with
  | nil => rfl
  | cons ch cs ih => simp [bytes,RustParserStream.byteWidth] at ih ⊢; rw [ih]

theorem bytes_width (text : String) : bytes text.toList = text.utf8ByteSize := by
  rw [bytes_model,RustParserStream.byte_width_exact]
  simp

/-- The complete compiled guard returns the independent existing front-end
model on every representable input. No first-party scanner result is a
premise; the only fuel is an interpreter progress bound. -/
theorem linked_existing {img : Array String} (ok : check img = true)
    (text : String) (width : text.utf8ByteSize < 2^64) :
    ∃ n, ∀ k, runChecked img (n+k) text = some (encodeResult (Nesting.scan text)) := by
  have model : scan initial 0 text.toList = encodeResult (Nesting.scan text) :=
    scan_model Nesting.initial 0 text.toList
  obtain ⟨n,h⟩ := checked_exact ok text (by simpa [bytes_width] using width)
  exact ⟨n,fun k => by rw [h k,model]⟩

end RegexRel.OneReader.GroupDepth
