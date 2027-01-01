import RegexRel.OneReader.RelationAlphabetLinked
import RegexRel.OneReader.RelationAlphabetFits

/-! The installed checked representative service agrees with the existing
source search expander on the actual outgoing label vector. Width conditions
are inherited from well-formed NFA graph labels, not new assumptions. -/
namespace RegexRel.OneReader.RelationAlphabet
open RustAstAdapter (CheckedSet)
open RustNfaArena
open RustSearchMachine (Query)
open RelationSearch (Services)
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

private theorem decodeOutLabels (labels : List CheckedSet) :
    (labels.map RelationOutgoing.encodeLabel).mapM readCharSet = some (labels.map Subtype.val) := by
  induction labels with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mapM_cons]
    have head : readCharSet (RelationOutgoing.encodeLabel x) = some x.val := readCharSet_exact x.val
    rw [head,ih]
    rfl

theorem checkedRepresentatives_exact {img : Array String} (gate : representativeGate img = true)
    (address : Nat) (ok : AddressOK address) (labels : List CheckedSet) (fit : ∀ x ∈ labels, LabelFits x) :
    checkedRepresentatives img address (labels.map RelationOutgoing.encodeLabel) =
      some ((RustSearchExpand.representatives labels).map RustDebugChar.toChar) := by
  unfold checkedRepresentatives
  rw [decodeOutLabels]
  simp only [bind,Option.bind_some]
  rw [representative_model gate address ok labels fit]
  simp only [Option.bind_some,charVector,readChars_exact]


/-- Both product and subset BFS reach the exact existing scalar list from
their materialized outgoing label values, with the world calling the actual
nested representative interpreter. -/
theorem shared_call_exact {img : Array String} (gate : representativeGate img = true) (address : Nat)
    (ok : AddressOK address) (q : Query) (svc : Services) (s : Store) (ref : Val) (labels : List CheckedSet)
    (fit : ∀ x ∈ labels, LabelFits x)
    (seen : RelationSearch.deref s ref = some (.node "slice" (labels.map RelationOutgoing.encodeLabel))) :
    (RelationSearch.proofWorld img q (checkedServices img address svc)).call "representative_chars::<&CharSet>" [ref] s =
      some (.node "Chars" (((RustSearchExpand.representatives labels).map RustDebugChar.toChar).map Val.char),s) := by
  rw [checkedCall]
  simp [seen,checkedRepresentatives_exact gate address ok labels fit]

theorem single_call_exact {img : Array String} (gate : representativeGate img = true)
    (address : Nat) (ok : AddressOK address) (svc : Services) (s : Store) (ref : Val)
    (resources : Resources) (g : Nfa) (wf : NfaWF resources g) (ids : List Nat) (labels : List CheckedSet)
    (out : RustNfaOutgoing.outgoing g ids = some labels)
    (seen : RelationSearch.deref s ref = some (.node "slice" (labels.map RelationOutgoing.encodeLabel))) :
    (RelationSearch.proofWorld img (.single g) (checkedServices img address svc)).call "representative_chars::<&CharSet>" [ref] s =
      some (.node "Chars" (((RustSearchExpand.representatives labels).map RustDebugChar.toChar).map Val.char),s) :=
  shared_call_exact gate address ok _ svc s ref labels (outgoing_fits wf out) seen

theorem product_call_exact {img : Array String} (gate : representativeGate img = true)
    (address : Nat) (ok : AddressOK address) (svc : Services) (s : Store) (ref : Val)
    (resourcesL resourcesR : Resources) (kind : RustSearchMachine.ProductQuery)
    (l right : Nfa) (lw : NfaWF resourcesL l) (rw : NfaWF resourcesR right)
    (idsL idsR : List Nat) (labelsL labelsR : List CheckedSet)
    (outL : RustNfaOutgoing.outgoing l idsL = some labelsL) (outR : RustNfaOutgoing.outgoing right idsR = some labelsR)
    (seen : RelationSearch.deref s ref = some (.node "slice" ((labelsL++labelsR).map RelationOutgoing.encodeLabel))) :
    (RelationSearch.proofWorld img (.product kind l right) (checkedServices img address svc)).call "representative_chars::<&CharSet>" [ref] s =
      some (.node "Chars" (((RustSearchExpand.representatives (labelsL++labelsR)).map RustDebugChar.toChar).map Val.char),s) := by
  apply shared_call_exact gate address ok _ svc s ref (labelsL++labelsR) _ seen
  intro x member
  rcases List.mem_append.mp member with left | right
  · exact outgoing_fits lw outL x left
  · exact outgoing_fits rw outR x right

end RegexRel.OneReader.RelationAlphabet
