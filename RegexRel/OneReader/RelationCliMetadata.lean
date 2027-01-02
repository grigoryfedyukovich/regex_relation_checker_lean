import RegexRel.OneReader.RelationCliMetadataCode
import RegexRel.OneReader.ValueEquality

/-! Actual forward-oriented metadata on a live admitted receiver. The
dynamic call in each wrapper resolves the actual underlying AutomataBackend
and invokes the separately checked trait/concrete backend leaf. -/
namespace RegexRel.OneReader.RelationCliMetadata
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def Meta.method : Meta → String
  | .name => "name"
  | .version => "version"
  | .orientation => "orientation"
  | .witnessOrder => "witness_order"
def Meta.leaf : Meta → Leaves.Id
  | .name => .backendName
  | .version => .backendVersion
  | .orientation => .orientation
  | .witnessOrder => .witnessOrder
def Meta.expected : Meta → Val
  | .name => .str "in_process_automata"
  | .version => .str "0.1.2"
  | .orientation => .str "forward"
  | .witnessOrder => .str "shortest_codepoint_length_then_lowest_scalar_value"

def forward : Val := .node "Forward" []
def freeNone : Val := .node "RefCell" [.node "Free" [],.node "None" []]
def orientedOwner (inner : Val) : Val := .node "OrientedBackend" [inner,forward,freeNone]
def traitOK : Option (Option String × Val) → Bool
  | some (some "analysis::RelationBackend",.node "AutomataBackend" []) => true
  | some (some "regexrel::RelationBackend",.node "AutomataBackend" []) => true
  | _ => false

def invokeLeaf (img : Array String) (caller : Store) (inner : Val) (id : Meta) : Option Val := do
  guard (traitOK (receiver caller inner))
  ReportBackendMetadata.leaf img id.leaf

def metadataWorld (img : Array String) (caller : Store) : World where
  tagNumber := fun t => if t = "Forward" then 0 else if t = "Reversed" then 1 else 2
  const _ := none
  call name args s :=
    match args with
    | [inner] =>
      let id := ([Meta.name,.version,.orientation,.witnessOrder].find? fun id =>
        name = "<dyn RelationBackend as RelationBackend>::"++id.method)
      (id.bind (invokeLeaf img caller inner)).map (·,s)
    | _ => none

def localFrame (owner : Val) : Store := (BaseReport.scratch.set 20 owner).set 1 (.ref 20 [])

def invoke (img : Array String) (caller : Store) (r : Val) (id : Meta) : Option Val := do
  let (some _, .node "OrientedBackend" [inner,.node "Forward" [],cell]) ← receiver caller r | none
  guard (ValueEquality.same cell freeNone)
  id.body.invoke img (metadataWorld img caller) (localFrame (orientedOwner inner))

theorem leaf_exact {img caller inner} (gates : ReportBackendMetadata.Gates img)
    (live : traitOK (receiver caller inner) = true) (id : Meta) :
    invokeLeaf img caller inner id = some id.expected := by
  cases id
  · simp [invokeLeaf,guard,live,Meta.leaf,Meta.expected,ReportBackendMetadata.leaf_name gates]
  · simp [invokeLeaf,guard,live,Meta.leaf,Meta.expected,ReportBackendMetadata.leaf_version gates]
  · simp [invokeLeaf,guard,live,Meta.leaf,Meta.expected,ReportBackendMetadata.leaf_orientation gates]
  · simp [invokeLeaf,guard,live,Meta.leaf,Meta.expected,ReportBackendMetadata.leaf_witness gates]

theorem call_exact {img caller inner} (gates : ReportBackendMetadata.Gates img)
    (live : traitOK (receiver caller inner) = true) (id : Meta) (s : Store) :
    (metadataWorld img caller).call ("<dyn RelationBackend as RelationBackend>::"++id.method) [inner] s =
      some (id.expected,s) := by
  cases id <;> simp [metadataWorld,Meta.method,List.find?,leaf_exact gates live,Meta.expected]

private theorem run_advance {w code p q s t c fuel} (at_ : code[p]? = some c)
    (live : c.last ≠ .ret) (moved : advance w c s = some (q,t)) :
    run w code (fuel+1) p s = run w code fuel q t := by
  unfold advance at moved
  obtain ⟨mid,body,step⟩ := Option.bind_eq_some_iff.mp moved
  simp [run,at_,live,body,step]

theorem run_exact {img caller inner} (gates : ReportBackendMetadata.Gates img)
    (live : traitOK (receiver caller inner) = true) (id : Meta) :
    ReportHelpers.observe (metadataWorld img caller) id.body.code (localFrame (orientedOwner inner)) = some id.expected := by
  let s := localFrame (orientedOwner inner)
  let w := metadataWorld img caller
  have switchTag : w.tagNumber "Forward" = 0 := rfl
  cases id with
  | name =>
    have h := call_exact gates live .name (s.set 2 inner)
    change w.call "<dyn RelationBackend as RelationBackend>::name" [inner] (s.set 2 inner) = some (.str "in_process_automata",s.set 2 inner) at h
    change ReportHelpers.observe w nameCode s = some (.str "in_process_automata")
    have step : advance w nameCode[0] s = some (1,(s.set 2 inner).set 0 (.str "in_process_automata")) := by
      change (w.call "<dyn RelationBackend as RelationBackend>::name" [inner] (s.set 2 inner)).bind
        (fun ans => some (1,ans.2.set 0 ans.1)) = _
      rw [h]
      rfl
    unfold ReportHelpers.observe
    change (run w nameCode 2 0 s).map (· 0) = _
    rw [run_advance (code:=nameCode) (p:=0) (fuel:=1) (by rfl) (by decide) step]
    rfl
  | version =>
    have h := call_exact gates live .version (s.set 2 inner)
    change w.call "<dyn RelationBackend as RelationBackend>::version" [inner] (s.set 2 inner) = some (.str "0.1.2",s.set 2 inner) at h
    change ReportHelpers.observe w versionCode s = some (.str "0.1.2")
    have step : advance w versionCode[0] s = some (1,(s.set 2 inner).set 0 (.str "0.1.2")) := by
      change (w.call "<dyn RelationBackend as RelationBackend>::version" [inner] (s.set 2 inner)).bind
        (fun ans => some (1,ans.2.set 0 ans.1)) = _
      rw [h]
      rfl
    unfold ReportHelpers.observe
    change (run w versionCode 2 0 s).map (· 0) = _
    rw [run_advance (code:=versionCode) (p:=0) (fuel:=1) (by rfl) (by decide) step]
    rfl
  | orientation =>
    have h := call_exact gates live .orientation ((s.set 2 (.nat 0)).set 3 inner)
    change w.call "<dyn RelationBackend as RelationBackend>::orientation" [inner] ((s.set 2 (.nat 0)).set 3 inner) = some (.str "forward",(s.set 2 (.nat 0)).set 3 inner) at h
    change ReportHelpers.observe w orientationCode s = some (.str "forward")
    have a : advance w orientationCode[0] s = some (4,s.set 2 (.nat 0)) := rfl
    have b : advance w orientationCode[4] (s.set 2 (.nat 0)) = some (5,((s.set 2 (.nat 0)).set 3 inner).set 0 (.str "forward")) := by
      change (w.call "<dyn RelationBackend as RelationBackend>::orientation" [inner] ((s.set 2 (.nat 0)).set 3 inner)).bind
        (fun ans => some (5,ans.2.set 0 ans.1)) = _
      rw [h]
      rfl
    unfold ReportHelpers.observe
    change (run w orientationCode 6 0 s).map (· 0) = _
    rw [run_advance (code:=orientationCode) (p:=0) (fuel:=5) (by rfl) (by decide) a,run_advance (code:=orientationCode) (p:=4) (fuel:=4) (by rfl) (by decide) b]
    rfl
  | witnessOrder =>
    have h := call_exact gates live .witnessOrder ((s.set 2 (.nat 0)).set 10 inner)
    change w.call "<dyn RelationBackend as RelationBackend>::witness_order" [inner] ((s.set 2 (.nat 0)).set 10 inner) =
      some (.str "shortest_codepoint_length_then_lowest_scalar_value",(s.set 2 (.nat 0)).set 10 inner) at h
    change ReportHelpers.observe w witnessOrderCode s = some (.str "shortest_codepoint_length_then_lowest_scalar_value")
    have a : advance w witnessOrderCode[0] s = some (4,s.set 2 (.nat 0)) := rfl
    have b : advance w witnessOrderCode[4] (s.set 2 (.nat 0)) =
        some (10,((s.set 2 (.nat 0)).set 10 inner).set 0 (.str "shortest_codepoint_length_then_lowest_scalar_value")) := by
      change (w.call "<dyn RelationBackend as RelationBackend>::witness_order" [inner] ((s.set 2 (.nat 0)).set 10 inner)).bind
        (fun ans => some (10,ans.2.set 0 ans.1)) = _
      rw [h]
      rfl
    unfold ReportHelpers.observe
    change (run w witnessOrderCode 11 0 s).map (· 0) = _
    rw [run_advance (code:=witnessOrderCode) (p:=0) (fuel:=10) (by rfl) (by decide) a,run_advance (code:=witnessOrderCode) (p:=4) (fuel:=9) (by rfl) (by decide) b]
    rfl

theorem exact {img caller r inner tag} (gates : ReportBackendMetadata.Gates img)
    (live : traitOK (receiver caller inner) = true) (owner : receiver caller r = some (some tag,orientedOwner inner))
    (id : Meta) (gate : id.body.check img = true) :
    invoke img caller r id = some id.expected := by
  rw [invoke,owner]
  change id.body.invoke img (metadataWorld img caller) (localFrame (orientedOwner inner)) = some id.expected
  rw [ReportHelpers.CheckedBody.invoke_eq gate,run_exact gates live]

end RegexRel.OneReader.RelationCliMetadata
