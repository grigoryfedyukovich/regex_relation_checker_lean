import RegexRel.OneReader.ReportAssumptionsGroups

namespace RegexRel.OneReader.ReportAssumptions
open ReportAssumptionsCapture
open MatchJSON (Settings dec lit)
open MatchRelA4BaseReport (runAssumptions pinnedAssumptions renderAssumption formatSetting)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def texts (c : Settings) : List Val :=
  [.str fixedText,.str ((alphabetText c).toLower),
    .str (String.ofList ("NFA and product-state limit is ".toList ++ (String.ofList (dec c.cap)).toList ++ "".toList)),
    .str (String.ofList ("timeout is ".toList ++ (String.ofList (dec c.timeout)).toList ++ " ms".toList)),
    .str (String.ofList ("max_repeat is ".toList ++ (String.ofList (dec c.repeatBound)).toList ++ "".toList)),
    .str (String.ofList ("dot_matches_newline is ".toList ++ (toString c.dotNewline).toList ++ "".toList))]

def at27 (c : Settings) : Store :=
  ((((((st24 c).set 58 (.rawPointer 8 8 slot [])).set 59 (.erasedPointer 8)).set 60 (.nat 8)).set 61 (.nat 7)).set 62 (.nat 0)).set 63 (.bool true)
def at28 (c : Settings) : Store :=
  ((((((at27 c).set 64 (.erasedPointer 8)).set 65 (.nat 8)).set 66 (.bool true)).set 67 (.bool false)).set 68 (.bool false)).set 69 (.bool true)
def at25 (c : Settings) : Store :=
  (((at28 c).set slot (.node "MaybeUninit" [.released,.node "ManuallyDrop" [.node "[]" (texts c)]] )).set slot .released).set 0 (.node "slice" (texts c))
def at26 (c : Settings) : Store :=
  ((at25 c).set 91 (.node "Drop" [.ref 8 [],.str (alphabetText c)])).set 8 .released

theorem tail (img : Array String) (c : Settings) :
    OneReader.run (world img 8) assumptionsCode 5 24 (st24 c) = some (at26 c) := by
  have h24 : advance (world img 8) assumptionsCode[24] (st24 c) = some (27,at27 c) := rfl
  have h27 : advance (world img 8) assumptionsCode[27] (at27 c) = some (28,at28 c) := rfl
  have h28 : advance (world img 8) assumptionsCode[28] (at28 c) = some (25,at25 c) := by
    have body : assignAll (world img 8) (at28 c) assumptionsCode[28].body =
        some ((at28 c).set slot (.node "MaybeUninit" [.released,.node "ManuallyDrop" [.node "[]" (texts c)]])) := rfl
    rw [advance,body]
    rfl
  have h25 : advance (world img 8) assumptionsCode[25] (at25 c) = some (26,at26 c) := rfl
  rw [step 4 rfl (by decide) h24,step 3 rfl (by decide) h27,
    step 2 rfl (by decide) h28,step 1 rfl (by decide) h25]
  rfl

theorem model_texts (c : Settings) : Val.node "slice" (texts c) = expectedVec c := by
  have lower : (alphabetText c).toLower =
      String.ofList ("alphabet mode is ".toList ++ (if c.ascii then "ascii" else "unicode").toList) := by
    rcases c with ⟨a,w,x,y,d⟩
    cases a
    · change "alphabet mode is Unicode".toLower = "alphabet mode is unicode"
      apply String.toList_injective
      rw [String.toLower,String.toList_map]
      decide
    · change "alphabet mode is Ascii".toLower = "alphabet mode is ascii"
      apply String.toList_injective
      rw [String.toLower,String.toList_map]
      decide
  simp [texts,expectedVec,runAssumptions,pinnedAssumptions,renderAssumption,formatSetting,lit,
    String.toList_ofList,lower,fixedText]

theorem model_drop (c : Settings) : .node "Drop" [.ref 8 [],.str (alphabetText c)] = expectedDrop c := by
  rcases c with ⟨a,w,x,y,d⟩; cases a <;> rfl

end RegexRel.OneReader.ReportAssumptions
