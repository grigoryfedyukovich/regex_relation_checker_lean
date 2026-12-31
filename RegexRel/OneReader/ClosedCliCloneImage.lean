import RegexRel.OneReader.ClosedCliCloneRoute

/-! Clone ingress in the complete relocated pin. The ordinary-call
catalogue omits generated outer clones which are present in the image.
This check includes their incoming sites before excluding them from the
Forward call tree. -/

namespace RegexRel.OneReader.ClosedCli
open RegexRel.SourceMatch.ProcessPin.Calls (Ref)

inductive CloneRole where
  | selection | probe | owner | backendInfo | report
  deriving DecidableEq, Repr

def CloneRole.line : CloneRole → Nat
  | .selection => selectionClone
  | .probe => probeClone
  | .owner => 7219
  | .backendInfo => 68380
  | .report => 68812

def CloneRole.key (role : CloneRole) : BodyKey := (true,role.line)

def cloneSpelling : List (String × CloneRole) :=
  [("<std::option::Option<OrientationSelection> as Clone>::clone(",.selection),
   ("<RefCell<std::option::Option<OrientationSelection>> as Clone>::clone(",.selection),
   ("<OrientationSelection as Clone>::clone(",.selection),
   ("<OrientationProbeStatistics as Clone>::clone(",.probe),
   ("<std::option::Option<OrientationProbeStatistics> as Clone>::clone(",.probe),
   ("<OrientedBackend<'_> as Clone>::clone(",.owner),
   ("<BackendInfo as Clone>::clone(",.backendInfo),
   ("<Report as Clone>::clone(",.report),
   ("<report::Report as Clone>::clone(",.report),
   ("OrientedBackend::clone(",.owner),
   ("BackendInfo::clone(",.backendInfo),
   ("Report::clone(",.report),
   ("OrientationSelection::clone(",.selection),
   ("OrientationProbeStatistics::clone(",.probe),
   ("analysis::<impl at src/analysis.rs:391:10: 391:15>::clone",.owner),
   ("report::<impl at src/report.rs:106:10: 106:15>::clone",.probe),
   ("report::<impl at src/report.rs:121:10: 121:15>::clone",.selection),
   ("report::<impl at src/report.rs:132:10: 132:15>::clone",.backendInfo),
   ("report::<impl at src/report.rs:143:10: 143:15>::clone",.report)]

private def trackedCloneMention (row : String) : Bool :=
  (row.contains "clone" || row.contains "Clone") &&
    (["OrientationSelection","OrientationProbeStatistics","OrientedBackend","BackendInfo","Report"].any
      (fun name => row.contains name))

structure CloneIngress where
  source : BodyKey
  line : Nat
  callee : CloneRole
  deriving DecidableEq, Repr

/-- Record the current top-level MIR declaration and line of each tracked
call spelling. Headers themselves are excluded from the call census. -/
def scanCloneIngress (pin : Bool) (rows : Array String) : List CloneIngress := Id.run do
  let mut owner := 0
  let mut sites := []
  for idx in [:rows.size] do
    let row := rows[idx]!
    if row.startsWith "fn " then
      owner := idx + 1
    else if row.contains "clone(" then
      if let some (_,role) := cloneSpelling.find? (fun entry => row.contains entry.1) then
        sites := ⟨(pin,owner),idx+1,role⟩ :: sites
    else if row != "" && !row.startsWith " " && !row.startsWith "\t" then
      owner := 0
  return sites.reverse

def expectedPinCloneIngress : List CloneIngress :=
  [⟨(true,7219),7238,.selection⟩,
   ⟨(true,accessor),8691,.selection⟩,
   ⟨(true,selectionClone),67819,.probe⟩,
   ⟨(true,selectionClone),67824,.probe⟩,
   ⟨(true,68380),68409,.selection⟩,
   ⟨(true,68812),68840,.backendInfo⟩]

/-- A tracked type in a clone-related expression must be a classified
invocation. This also rejects unseen generic clone wrappers and reified
clone operands that would otherwise pass an exact call-spelling check. -/
def cloneMentionsClassified (rows : Array String) : Bool :=
  rows.all fun row =>
    row.startsWith "fn " || !trackedCloneMention row ||
      (row.contains " -> [return:" && cloneSpelling.any fun entry => row.contains entry.1)

def cloneIngressGate (pin cli : Array String) : Bool :=
  decide (scanCloneIngress true pin = expectedPinCloneIngress) &&
    decide (scanCloneIngress false cli = []) &&
    (cloneMentionsClassified pin && cloneMentionsClassified cli)

/-- E1/E2 and the external-call contracts identify a tracked dynamic
clone edge with a call spelling in the checked images. For Option and
RefCell cloning, this includes the external call initiating the nested
first-party clone. -/
def CloneCallSiteConformance (pin cli : Array String) (actual : Ref → Ref → Prop) : Prop :=
  ∀ {source target} (role : CloneRole), actual source target → refKey target = role.key →
    ∃ site ∈ scanCloneIngress true pin ++ scanCloneIngress false cli,
      site.source = refKey source ∧ site.callee = role

private theorem expected_source {site : CloneIngress} (seen : site ∈ expectedPinCloneIngress) :
    (site.source = (true,accessor) ∧ site.callee = .selection) ∨
      (∃ role : CloneRole, site.source = role.key) := by
  simp only [expectedPinCloneIngress,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with row|row|row|row|row|row <;> subst site
  · exact .inr ⟨.owner,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨.selection,rfl⟩
  · exact .inr ⟨.selection,rfl⟩
  · exact .inr ⟨.backendInfo,rfl⟩
  · exact .inr ⟨.report,rfl⟩

/-- From the active CLI root, neither derived orientation clone nor
any of the generated outer clones can be the first such body reached.
The live Forward receiver determines the only potentially active
Option-clone callback, whose audited request list is empty. -/
theorem current_forward_clones_unreachable {pin cli : Array String}
    {actual : Ref → Ref → Prop}
    (gate : cloneIngressGate pin cli = true)
    (accessorGate : Cell.selectionCapture.check pin = true)
    (resolved : CloneCallSiteConformance pin cli actual)
    (callbacks : ForwardOptionCloneCallbacks pin actual)
    {rootLine : Nat} {target : Ref} (reached : Reached actual (.cli rootLine) target) :
    ∀ role : CloneRole, refKey target ≠ role.key := by
  obtain ⟨rows,_⟩ := Bool.and_eq_true_iff.mp gate
  obtain ⟨pinEq,cliEq⟩ := Bool.and_eq_true_iff.mp rows
  have pinRows : scanCloneIngress true pin = expectedPinCloneIngress := of_decide_eq_true pinEq
  have cliRows : scanCloneIngress false cli = [] := of_decide_eq_true cliEq
  induction reached with
  | entry => intro role; simp [refKey,CloneRole.key]
  | @call source target _ called previous =>
    intro role selected
    obtain ⟨site,member,sourceEq,calleeEq⟩ := resolved role called selected
    rw [pinRows,cliRows,List.append_nil] at member
    rcases expected_source member with ⟨accessed,isSelection⟩|⟨parent,clone⟩
    · have sourceKey := sourceEq.symm.trans accessed
      have fromAccessor : source = .pin accessor := by
        cases source with
        | pin line => exact congrArg Ref.pin (congrArg Prod.snd sourceKey)
        | cli line => simp [refKey] at sourceKey
      have optionCall : actual (.pin accessor) target := by simpa only [fromAccessor] using called
      have selection : refKey target = (true,selectionClone) := by
        rw [← calleeEq,isSelection] at selected
        exact selected
      obtain ⟨caller,recv,result,requests,live,audit,member⟩ := callbacks optionCall selection
      rw [selection_audit_forward accessorGate live] at audit
      have empty := (Prod.mk.inj (Option.some.inj audit)).2
      rw [← empty] at member
      exact List.not_mem_nil member
    · exact previous parent (sourceEq.symm.trans clone)

end RegexRel.OneReader.ClosedCli
