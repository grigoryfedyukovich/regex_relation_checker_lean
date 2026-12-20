module

public import RegexRel.RelationModel.Endpoint
public import RegexRel.MatchText

@[expose] public section

/-! Admitted forward Automata output. Build sizes come from the prepared
graphs, counts and witness from the worker. All settings and times are inputs
to the formatter. The native Serde and duration contracts remain external. -/
namespace RegexRel.SourceRelation.Rendering

open RelationModel (Request)
open RustNfaBackend (BackendReport)
open RustSearchFound (RelationTag)
open MatchJSON
open RegexAbsenceCertificate (Prepared)

def name : Request → String
  | .empty _ => "empty"
  | .pair .inclusion .. => "includes"
  | .pair .overlap .. => "overlap"
  | .pair .equivalence .. => "equivalent"

def tagName : RelationTag → String
  | .accepted => "in_language"
  | .overlap => "in_both"
  | .leftOnly => "left_only"
  | .rightOnly => "right_only"

def verdict : Option Bool → String
  | some true => "YES"
  | some false => "NO"
  | none => "UNKNOWN"

def diagnostic (x : Request) (out : BackendReport) : String × String :=
  match out.status with
  | .timeout => ("RR_TIMEOUT", "analysis reached the configured timeout")
  | .stateLimit =>
    ("RR_STATE_LIMIT", match x with
      | .empty _ => "analysis reached the configured state limit"
      | _ => "analysis reached the configured product-state limit")
  | .decided =>
    match x, out.witness with
    | .empty _, none => ("RR_EMPTY", "the language is empty")
    | .empty _, some _ => ("RR_EMPTY_WITNESS", "the language is not empty")
    | .pair .inclusion .., none => ("RR_INCLUDED", "the left language is included in the right language")
    | .pair .inclusion .., some _ =>
      ("RR_INCLUDE_COUNTEREXAMPLE", "the left language is not included in the right language")
    | .pair .overlap .., none => ("RR_OVERLAP_EMPTY", "the two languages are disjoint")
    | .pair .overlap .., some _ => ("RR_OVERLAP_NONEMPTY", "the two languages overlap")
    | .pair .equivalence .., none => ("RR_EQUIVALENT", "the two languages are equivalent")
    | .pair .equivalence .., some _ => ("RR_EQUIV_COUNTEREXAMPLE", "the two languages are not equivalent")

def sizes (b : Prepared) : Nat × Option Nat :=
  match b.query with
  | .single n => (n.states.length, none)
  | .product _ l r => (l.states.length, some r.states.length)

def settings (p : RegexSourceLanguage.Policy) (cap deadline : Nat) : Settings :=
  ⟨decide (p.alphabet = .ascii),cap,deadline,p.maxRepeat,p.dotMatchesNewline⟩

def witnessLine (x : Request) (tag : Option RelationTag) : String :=
  match x with
  | .empty _ => "witness in language: "
  | .pair .overlap .. => "shortest witness: "
  | .pair .inclusion .. => "witness in left only: "
  | .pair .equivalence .. =>
    match tag with
    | some .leftOnly => "witness in left only: "
    | some .rightOnly => "witness in right only: "
    | _ => "distinguishing witness (" ++ ((tag.map tagName).getD "counterexample") ++ "): "

def heading (x : Request) (out : BackendReport) : Text :=
  lit (verdict out.verdict) ++ ['\n'] ++
  (match out.witness with
   | none => []
   | some s => lit (witnessLine x out.relation) ++ quoted s ++ ['\n']) ++
  (if out.verdict.isNone then lit ("reason: " ++ (diagnostic x out).2 ++ "\n") else [])

def statistics (s : Settings) (b : Prepared) (out : BackendReport) : Text :=
  let (l,r) := sizes b
  lit ("states: left=" ++ toString l ++ ", right=" ++ ((r.map toString).getD "-") ++
    ", product=" ++ toString out.nodes ++ " / " ++ toString s.cap ++ "; transitions=" ++
    toString out.transitions ++ "; timeout=" ++ toString s.timeout ++ " ms\n")

def text (x : Request) (s : Settings) (b : Prepared) (out : BackendReport)
    (stats : Bool) (t : Phases) (ms : Nat) : Text :=
  MatchText.finishText t ms
    (if stats || out.verdict.isNone then
       (heading x out ++ statistics s b out) ++ (MatchText.slot ++ ['\n'])
     else heading x out)

theorem detailed (x : Request) (s : Settings) (b : Prepared) (out : BackendReport)
    (stats : Bool) (t : Phases) (ms : Nat) (showStats : stats || out.verdict.isNone) :
    text x s b out stats t ms =
      (heading x out ++ statistics s b out) ++ (MatchText.timing t ms ++ ['\n']) := by
  rw [text, ite_eq_left showStats, MatchText.finishText, MatchText.stats_replace]

theorem compact (x : Request) (s : Settings) (b : Prepared) (out : BackendReport)
    (t : Phases) (ms : Nat) (done : out.verdict.isSome = true) :
    text x s b out false t ms = heading x out ↔ MatchText.Absent MatchText.slot (heading x out) := by
  have known : out.verdict.isNone = false := by cases v : out.verdict <;> simp_all
  simp only [text, known, Bool.or_self, Bool.false_eq_true, ↓reduceIte, MatchText.finish_iff]

def join : List MatchJSON.Fragment → MatchJSON.Fragment
  | [] => fixed "" (by decide +kernel)
  | a :: rest => cat a (join rest)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def lead : MatchJSON.Fragment :=
  fixed "{\n  \"schema_version\": \"1\",\n  \"tool_version\": \"0.1.2\",\n  \"backend\": {\n    \"name\": \"in_process_automata\",\n    \"version\": \"0.1.2\",\n    \"orientation\": \"forward\"\n  },\n  \"query\": " (by decide +kernel)

def witnessFields (out : BackendReport) : MatchJSON.Fragment :=
  match out.witness with
  | none => fixed "" (by decide +kernel)
  | some s => join [
      fixed "\n  \"witness\": {\n    \"value\": " (by decide +kernel), stringField s,
      fixed "\n    \"relation\": " (by decide +kernel), stringField ((out.relation.map tagName).getD "counterexample"),
      fixed "\n    \"codepoints\": " (by decide +kernel), number s.length, fixed "\n  }," (by decide +kernel)]

def secondCount : Option Nat → MatchJSON.Fragment
  | none => fixed "" (by decide +kernel)
  | some n => join [fixed "\n    \"right_nfa_states\": " (by decide +kernel), number n,
      fixed "," (by decide +kernel)]

def prefixJSON (x : Request) (s : Settings) (b : Prepared) (out : BackendReport) (t : Phases) :
    MatchJSON.Fragment :=
  let (id,msg) := diagnostic x out
  let (l,r) := sizes b
  join [lead, stringField (name x), fixed "\n  \"verdict\": " (by decide +kernel),
    stringField (verdict out.verdict), witnessFields out,
    fixed "\n  \"diagnostic\": {\n    \"id\": " (by decide +kernel), stringField id,
    fixed "\n    \"message\": " (by decide +kernel), stringField msg, fixed "\n" (by decide +kernel),
    ⟨assumptions.emit s, assumptions_clean _⟩, ⟨leftCount.emit l, leftCount_clean _⟩,
    secondCount r, ⟨visits.emit out.nodes, visits_clean _⟩, ⟨moves.emit out.transitions, moves_clean _⟩,
    ⟨copied.emit (limits s), copied_clean _⟩, ⟨times.emit t, times_clean _⟩,
    fixed "\n      " (by decide +kernel)]

def prettyJSON (x : Request) (s : Settings) (b : Prepared) (out : BackendReport) (t : Phases)
    (ms : Nat) : Text :=
  assembled (prefixJSON x s b out t) ms (sum t ms) ('\n' :: ending.emit s.dotNewline)

/-- The two numeric edits reach the real timing fields, even when an arbitrary
witness contains a quoted field name. The final LF models println!. -/
theorem refreshed (x : Request) (s : Settings) (b : Prepared) (out : BackendReport)
    (t : Phases) (old ms : Nat) :
    finalize t old ms (prettyJSON x s b out t old) = some (prettyJSON x s b out t ms) :=
  finalize_eq _ _ _ _ _

def bytes (x : Request) (s : Settings) (b : Prepared) (out : BackendReport)
    (json stats : Bool) (t : Phases) (ms : Nat) : ByteArray :=
  (String.ofList (if json then prettyJSON x s b out t ms else text x s b out stats t ms)).toUTF8

theorem json_independent_of_stats (x : Request) (s : Settings) (b : Prepared) (out : BackendReport)
    (t : Phases) (ms : Nat) :
    bytes x s b out true true t ms = bytes x s b out true false t ms := rfl

end RegexRel.SourceRelation.Rendering
