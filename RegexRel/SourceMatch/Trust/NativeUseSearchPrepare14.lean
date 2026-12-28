module

public import RegexRel.SourceMatch.Trust.NativeUseSearchAlphabet14
public import RegexRel.SourceMatch.Trust.NativeUseSearchLetters14
public import RegexRel.SourceMatch.Trust.NativeUseSearchGenerate14

/-! Construct the input of the reached search iterator from the selected
node. The projection and all borrowed callbacks run before the descriptor
is installed. Their loan updates survive, and the graph and node table
are available for the following step. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchPrepare14

open NativeParserStore14 (Arena)
open NativeLoan14 (Place)
open NativeDomainOwners14 (State)
open NativeUseBorrow14 (Restored)
open NativeUseSearchNext14 (Views GraphsAt)
open NativeUseSearchKey14 (TableAt TableByte)
open NativeUseSearchFrames14 (GraphsByte)
open NativeUseSearchGenerate14 (Readable)
open NativeUseSearchLetters14 (Produced Fits)
open NativeUseCapture14 (address)
open NativeJointScoped14 (replace)
open RustSearchMachine (Query Profile)
open RustSearchStorage (Store Node nodeAt)
open RustSearchExpand (outgoing representatives)
open Representatives (scalar)

def decode : List Nat → Option (List Scalar)
  | [] => some []
  | n::ns => do
    let letter ← scalar n
    let tail ← decode ns
    return letter::tail

theorem decode_exact (letters : List Scalar) :
    decode (letters.map Subtype.val) = some letters := by
  induction letters with
  | nil => rfl
  | cons c cs ih =>
    have ok : scalar c.val = some c := by simp [scalar,c.property]
    simp [decode,ok,show decode cs.unattach = some cs from ih]

def prepare (a : Arena) (table id funds : Nat) (q : Query) (views : Views q) :
    Option (Arena × Nat) := do
  let (values,t) ← NativeUseSearchAlphabet14.run a table id q views
  let letters ← decode values
  NativeUseSearchLetters14.run (replace a t) funds letters

theorem graphs_later {s t : State} {places : List Place} {limit : Nat}
    {q : Query} {views : Views q} (graphs : GraphsAt s places q views)
    (post : Restored s t places limit) : GraphsAt t places q views := by
  cases q with
  | single g => exact NativeUseStep14.GraphAt.later graphs post
  | product kind g h =>
    obtain ⟨first,second⟩ := views
    exact ⟨graphs.1.later post,graphs.2.later post⟩

def Below (s : State) (table limit : Nat) (q : Query) (views : Views q) : Prop :=
  ∀ p, GraphsByte s q views p ∨ TableByte q s table p → p < limit

theorem kept {a b : Arena} {table : Nat} {letters : List Scalar}
    {q : Query} {views : Views q} {store : Store q}
    (v : a.Valid) (graphs : GraphsAt a.u a.kept q views) (nodes : TableAt a.u table store)
    (bounds : Below a.u table a.limit q views) (made : Produced a b letters) :
    Readable b.u b.kept b.limit table q views store := by
  have same (p : Nat) (lo : p < a.limit) : b.u.bytes p = a.u.bytes p :=
    made.outside p (.inl (lt_of_lt_of_le lo (NativeSuffix14.nextIndex_above _)))
  have frame : NativeUseSearchFrames14.Frame a.u b.u a.kept := by
    refine ⟨made.owners,?_⟩
    rintro p ⟨owner,inList,r,reg,part⟩
    exact same p (Nat.lt_of_not_ge (fun high => v.fence.outside owner inList r reg high part))
  refine ⟨made.valid.heap,made.valid.fence,?_,?_⟩
  · rw [made.kept]
    exact NativeUseSearchFrames14.graphs_frame graphs v.heap frame
      (fun p hit => same p (bounds p (.inl hit)))
  · exact NativeUseSearchKey14.table_frame nodes (fun p hit => same p (bounds p (.inr hit)))

theorem below_later {s t : State} {table limit : Nat} {q : Query} {views : Views q}
    (h : Below s table limit q views) (same : t.bytes = s.bytes) :
    Below t table limit q views := by
  cases s with
  | mk bytes owners =>
    cases t with
    | mk new changed =>
      change new = bytes at same
      subst new
      cases q with
      | single g => exact h
      | product k g g' =>
        obtain ⟨first,second⟩ := views
        exact h

theorem ready {a : Arena} {q : Query} {views : Views q} {table id cap funds : Nat}
    {before : RustSearchInit.State q} {node : Node q} (profile : Profile q)
    (v : a.Valid) (graphs : GraphsAt a.u a.kept q views) (nodes : TableAt a.u table before.store)
    (bounds : Below a.u table a.limit q views) (search : RustSearchExpand.Ready profile cap before)
    (selected : nodeAt before.store id = some node)
    (localRoom : address a+4 ≤ 2^64)
    (space : ∀ xs, outgoing q node.key = some xs →
      Fits (address a) (2+2*RustNfaOutgoing.intervals xs))
    (funded : ∀ xs, outgoing q node.key = some xs → 4*(2+2*RustNfaOutgoing.intervals xs) ≤ funds) :
    ∃ xs b left, outgoing q node.key = some xs ∧ prepare a table id funds q views = some (b,left) ∧
      left + 4*(representatives xs).length = funds ∧ b.Valid ∧ b.kept = a.kept ∧
      NativeUseSearchIterator14.At b.u (address a) (representatives xs) ∧
      Readable b.u b.kept b.limit table q views before.store ∧
      (∀ p, p < a.limit → b.u.bytes p = a.u.bytes p) := by
  obtain ⟨xs,t,actual,ran,post,valid,count⟩ :=
    NativeUseSearchAlphabet14.from_store profile v localRoom graphs nodes search selected
  obtain ⟨bound,offset⟩ := space xs actual
  have fit : Fits (address (replace a t)) (representatives xs).length := by
    change Fits (address a) _
    unfold Fits
    omega
  have paid : 4*(representatives xs).length ≤ funds := by have := funded xs actual; omega
  obtain ⟨b,ok,made⟩ := NativeUseSearchLetters14.run_exact valid fit paid
  have still := graphs_later graphs post
  have nodeImage : TableAt t table before.store := NativeUseSearchKey14.table_frame nodes
    (fun p _ => congrFun post.bytes p)
  have state := kept valid still nodeImage (below_later bounds post.bytes) made
  refine ⟨xs,b,_,actual,?_,Nat.sub_add_cancel paid,made.valid,made.kept,made.iter,state,?_⟩
  · simp only [prepare,ran,Option.bind_eq_bind,Option.bind_some,decode_exact]
    exact ok
  · intro p prior
    have low : p < address (replace a t) := lt_of_lt_of_le prior (NativeSuffix14.nextIndex_above _)
    exact (made.outside p (.inl low)).trans (congrFun post.bytes p)

end RegexRel.SourceMatch.Trust.NativeUseSearchPrepare14
