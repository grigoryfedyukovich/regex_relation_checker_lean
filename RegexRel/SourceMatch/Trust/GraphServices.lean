module

public import RegexRel.SourceMatch.Trust.EdgeRoute
public import RegexRel.SourceMatch.Trust.Outgoing
public import RegexRel.SourceMatch.Trust.PackedLabel

/-! One library capture supplies the closure, membership callback and ordered
label services. The worker and validator read the same ordered arena. The
relation workers can use the same interval callback to test their cuts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.GraphServices

open RustAstAdapter (CheckedSet)
open RustNfaArena (Nfa)
open RustSearchMachine (Query Key Profile)
open MatchRelA4Matches (Methods)
open MatchRelC3Timed (CallsAgree)
open MatchRelA1MirDecode (Lookup)
open MatchRelA1MirCaptured (captured)

structure Certificate (mir : String) where
  advance : EdgeRoute.Certificate mir
  interval : PackedLabel.Certificate mir
  outgoing : Outgoing.Program
  outgoingDecoded : Outgoing.decode mir = some outgoing

def certify (mir : String) : Option (Certificate mir) := do
  let advance ← EdgeRoute.decode mir
  let interval ← PackedLabel.certify mir
  match decoded : Outgoing.decode mir with
  | none => none
  | some outgoing => some ⟨advance, interval, outgoing, decoded⟩

def calls {mir : String} (edge : EdgeRoute.Certificate mir) (label : PackedLabel.Certificate mir) :
    AdvanceCalls :=
  {GraphRoute.calls edge.graph with contains := PackedLabel.contains label.program}

theorem contains_exact {mir : String} (label : PackedLabel.Certificate mir)
    (set : CheckedSet) (letter : Scalar) :
    PackedLabel.contains label.program set letter =
      NfaServices.intervalLookup Representatives.canonical.lookup set letter := by
  rw [label.exactProgram, PackedLabel.contains_exact]
  change (Execution.runBody captured set.val letter).toOption =
    (match Execution.runBody captured set.val letter with
     | .ok bit => some bit
     | .error _ => none)
  cases Execution.runBody captured set.val letter <;> rfl

theorem calls_exact {mir : String} (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) : calls edge label = GraphRoute.calls edge.graph := by
  have same := funext fun set => funext fun letter => contains_exact label set letter
  simp only [calls, GraphRoute.calls, same]

def methods {mir : String} (edge : EdgeRoute.Certificate mir) (label : PackedLabel.Certificate mir) :
    Methods :=
  ⟨GraphRoute.start edge.graph, fun g slots ids ch =>
    (EdgeRoute.execute edge.program (calls edge label) g slots ids ch).result,
    NfaServices.accept edge.graph.methods⟩

theorem methods_exact {mir : String} (edge : EdgeRoute.Certificate mir)
    (label : PackedLabel.Certificate mir) : methods edge label = EdgeRoute.methods edge := by
  simp only [methods, calls_exact, EdgeRoute.methods, EdgeRoute.checked]

theorem agrees {mir : String} (c : Certificate mir) (g : Nfa) (slots : Nat) :
    CallsAgree (methods c.advance c.interval) g slots := by
  rw [methods_exact]
  exact EdgeRoute.methods_agree c.advance g slots

/-- The existential test stops at the first observed containing label. The same
binary-search callback handles either a Match transition or an alphabet cut. -/
def any (lookup : Lookup) (ch : Scalar) : List CheckedSet → Option Bool
  | [] => some false
  | label :: tail => do
    let bit ← PackedLabel.contains lookup label ch
    if bit then some true else any lookup ch tail

theorem any_exact {mir : String} (label : PackedLabel.Certificate mir) (ch : Scalar)
    (sets : List CheckedSet) :
    any label.program ch sets = Representatives.hasLabel captured ch sets := by
  induction sets with
  | nil => rfl
  | cons set tail ih =>
    rw [any, contains_exact label, Representatives.hasLabel, ih]
    unfold NfaServices.intervalLookup
    change (do
      let bit ← (match Execution.runBody captured set.val ch with
        | .ok bit => some bit
        | .error _ => none)
      if bit then some true else Representatives.hasLabel captured ch tail) = _
    cases Execution.runBody captured set.val ch with
    | error => rfl
    | ok bit => cases bit <;> rfl

def filter (lookup : Lookup) (sets : List CheckedSet) : List Nat → Option (List Scalar)
  | [] => some []
  | n :: ns =>
    match Representatives.scalar n with
    | none => filter lookup sets ns
    | some letter => do
      let covered ← any lookup letter sets
      let more ← filter lookup sets ns
      return if covered then letter :: more else more

theorem filter_exact {mir : String} (label : PackedLabel.Certificate mir)
    (sets : List CheckedSet) (cuts : List Nat) :
    filter label.program sets cuts = Outgoing.filterChars captured sets cuts := by
  induction cuts with
  | nil => rfl
  | cons cut tail ih =>
    simp only [filter, Outgoing.filterChars, ih, any_exact label]
    rfl

def letters {mir : String} (c : Certificate mir) (q : Query) (key : Key q) : Option (List Scalar) := do
  let labels ← Outgoing.labels c.outgoing q key
  let cuts ← Outgoing.boundaries c.outgoing labels
  filter c.interval.program labels cuts

theorem letters_exact {mir : String} (c : Certificate mir) {q : Query}
    (profile : Profile q) (key : Key q) :
    letters c q key = (RustSearchExpand.outgoing q key).map RustSearchExpand.representatives := by
  rw [← Outgoing.letters_exact c.outgoingDecoded profile key]
  have pinned := (Outgoing.decode_iff.mp c.outgoingDecoded).2.1
  simp only [letters, Outgoing.letters, Outgoing.enumerate, filter_exact c.interval, pinned]
  rfl

theorem history_independent {mir : String} (c : Certificate mir) {q : Query}
    (profile : Profile q) {a b : Key q} (same : Outgoing.SameRows q a b)
    (valid : Outgoing.Addressable q a) :
    letters c q a = letters c q b := by
  have sameProgram (key : Key q) : letters c q key = Outgoing.letters c.outgoing q key :=
    (letters_exact c profile key).trans (Outgoing.letters_exact c.outgoingDecoded profile key).symm
  rw [sameProgram a, sameProgram b]
  have ⟨first, one⟩ := (Outgoing.outgoing_iff q a).mpr valid
  have ⟨second, two⟩ := (Outgoing.outgoing_iff q b).mpr ((Outgoing.same_arena same).mp valid)
  exact Outgoing.history_independent c.outgoingDecoded profile profile
    ((Outgoing.labels_exact c.outgoingDecoded q a).trans one)
    ((Outgoing.labels_exact c.outgoingDecoded q b).trans two)
    (fun set => Outgoing.same_rows same one two set)

theorem ordered_cover {mir : String} (c : Certificate mir) {q : Query}
    (profile : Profile q) (key : Key q) (valid : RustSearchMachine.Valid q key) :
    ∃ chars, letters c q key = some chars ∧ chars.Pairwise (fun a b => a.val < b.val) ∧
      ∀ stem ch, (∃ earlier ∈ chars, RustSearchOrder.Shortlex (stem ++ [earlier]) (stem ++ [ch]) ∧
        RustSearchMachine.step q profile key earlier = RustSearchMachine.step q profile key ch) ∨
        RustSearchMachine.step q profile key ch = some (RustSearchMachine.dead q) := by
  rw [letters_exact c profile key, ← Outgoing.letters_exact c.outgoingDecoded profile key]
  exact Outgoing.ordered_cover c.outgoingDecoded profile key valid

end RegexRel.SourceMatch.Trust.GraphServices
