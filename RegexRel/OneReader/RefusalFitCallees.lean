import RegexRel.OneReader.RefusalFitSelect
import RegexRel.OneReader.RefusalFitBuildShape
import RegexRel.OneReader.ReportAssumptionsFacts

/-! Checked report descendants in the ordinary and observed machine.
The external boundary is confined to string operations, durations,
allocation and destructors, along with the pinned discriminator words. -/
namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ClosedImage ValueMemory
open MatchRelA4BaseReport (Runtime Value)
open MatchJSON (Settings)
open BuilderErrorMessage (Kind tag message)
open ClosedCallbacks (alphabetFmtName)
open ReportAssumptionsCapture (assumptionsCode)
open private Leaves.Id.code from RegexRel.OneReader.Leaves
open private ReportHelpers.callee ReportHelpers.arg ReportHelpers.slot from RegexRel.OneReader.ReportHelpers
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

inductive ReportChild where
  | name | version | orientation | selection | order | default | refresh | semantics | assumptions | message | base
  deriving DecidableEq

def ReportChild.nameOf : ReportChild → String
  | .name => "<dyn RelationBackend as RelationBackend>::name"
  | .version => "<dyn RelationBackend as RelationBackend>::version"
  | .orientation => "<dyn RelationBackend as RelationBackend>::orientation"
  | .selection => "<dyn RelationBackend as RelationBackend>::orientation_selection"
  | .order => "<dyn RelationBackend as RelationBackend>::witness_order"
  | .default => "<Timings as Default>::default"
  | .refresh => "Timings::refresh_total"
  | .semantics => "semantics"
  | .assumptions => "assumptions"
  | .message => "NfaBuildError::message"
  | .base => "base_report"

def ReportChild.codeOf : ReportChild → List Code
  | .name => [Leaves.Id.code .backendName]
  | .version => [Leaves.Id.code .backendVersion]
  | .orientation => [Leaves.Id.code .orientation]
  | .selection => [Leaves.Id.code .selection]
  | .order => [Leaves.Id.code .witnessOrder]
  | .default => ReportHelpers.defaultBody.code
  | .refresh => Refresh.code
  | .semantics => ReportHelpers.semanticsBody.code
  | .assumptions => assumptionsCode
  | .message => BuilderErrorMessage.code
  | .base => BaseReport.body.code

def ReportChild.arity : ReportChild → Nat
  | .default => 0
  | .semantics => 2
  | .base => 12
  | _ => 1

def allReportChildren : List ReportChild :=
  [.name,.version,.orientation,.selection,.order,.default,.refresh,.semantics,.assumptions,.message,.base]

theorem ReportChild.listed (c : ReportChild) : c ∈ allReportChildren := by cases c <;> decide

def descendantsGate (pin img : Array String) : Bool :=
  allReportChildren.all fun c => bodyGate pin img c.nameOf c.codeOf c.arity

theorem descendants_ready (cfg : Setup) (ok : descendantsGate cfg.pin cfg.img = true) (c : ReportChild) :
    BodyReady cfg c.nameOf c.codeOf c.arity :=
  body_ready (List.all_eq_true.mp ok c c.listed)

theorem ReportChild.plain (c : ReportChild) :
    nested.child c.nameOf = true ∧ LiveRelationJournal.kind c.nameOf = none ∧
    ClosedCallbacks.isChildName c.nameOf = false ∧ staticOwner c.nameOf = none ∧ readsTree c.nameOf = false := by
  cases c <;> decide

theorem child_eval (cfg : Setup) (observed : Bool) (caller : String) (c : ReportChild)
    (ready : BodyReady cfg c.nameOf c.codeOf c.arity)
    (notBackend : caller ≠ SyncWorker.backendName) (notWorker : caller ≠ SyncWorker.workerName)
    (d : Nat) (args : List Val) (s : Store) (arity : args.length = c.arity) (result : Option (Val × Store))
    (runBody : ∀ width, 200 < width →
      (run (inside cfg observed d c.nameOf) c.codeOf cfg.fuel 0 (ClosedStack.enter width args s)).bind
        (ClosedStack.finish width) = result) :
    (inside cfg observed (d+1) caller).call c.nameOf args s = result := by
  obtain ⟨body,loaded,lowered,typed,arg,space⟩ := ready
  obtain ⟨direct,normal,notWrapperChild,noStatic,noTree⟩ := c.plain
  rw [inside,ordinary_child cfg observed (.direct caller) direct normal]
  rw [nestedPick_plain cfg caller c.nameOf args s notWrapperChild noStatic noTree (by cases c <;> rfl) (by cases c <;> decide) loaded lowered typed
    (args_of_length arg arity) space notBackend notWorker]
  exact runBody _ (ClosedStack.cast_private body)

inductive ConstLeaf where
  | name | version | orientation | selection | order
  deriving DecidableEq

def ConstLeaf.child : ConstLeaf → ReportChild
  | .name => .name | .version => .version | .orientation => .orientation | .selection => .selection | .order => .order

def ConstLeaf.value : ConstLeaf → Val
  | .name => .str "in_process_automata"
  | .version => .str "0.1.2"
  | .orientation => .str "forward"
  | .selection => .node "None" []
  | .order => .str "shortest_codepoint_length_then_lowest_scalar_value"

theorem const_leaf_body (l : ConstLeaf) (w : World) (s : Store) (f : Nat) :
    run w l.child.codeOf (f+1) 0 s = some (s.set 0 l.value) := by cases l <;> rfl

theorem ConstLeaf.arity (l : ConstLeaf) : l.child.arity = 1 := by cases l <;> rfl

theorem ConstLeaf.inert (l : ConstLeaf) (k : Nat) : ClosedStack.push k l.value = l.value := by cases l <;> rfl

theorem const_leaf_call (cfg : Setup) (observed : Bool) (caller : String) (l : ConstLeaf)
    (ready : BodyReady cfg l.child.nameOf l.child.codeOf l.child.arity)
    (notBackend : caller ≠ SyncWorker.backendName) (notWorker : caller ≠ SyncWorker.workerName)
    (d : Nat) (funded : 1 ≤ cfg.fuel) (backend : Val) (s : Store) :
    (inside cfg observed (d+1) caller).call l.child.nameOf [backend] s = some (l.value,s) := by
  apply child_eval cfg observed caller l.child ready notBackend notWorker d [backend] s (by simp [l.arity])
  intro k wide
  obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le funded
  rw [eq,Nat.add_comm 1,const_leaf_body]
  exact finish_plain rfl (private_set (private_refl k _) (by omega) _) (by simpa [Store.set] using pop_inert (l.inert k))

def assumptionOutsideNames : List String :=
  ["Box::<[std::string::String; 6]>::new_uninit",
   "<str as ToOwned>::to_owned",
   "core::fmt::rt::Argument::<'_>::new_display::<usize>",
   "core::fmt::rt::Argument::<'_>::new_display::<u64>",
   "core::fmt::rt::Argument::<'_>::new_display::<bool>",
   "Arguments::<'_>::new::<20, 1>","Arguments::<'_>::new::<34, 1>","Arguments::<'_>::new::<18, 1>",
   "Arguments::<'_>::new::<17, 1>","Arguments::<'_>::new::<26, 1>",
   "must_use::<std::string::String>","<std::string::String as Deref>::deref",
   "std::str::<impl str>::to_lowercase",
   "std::boxed::box_assume_init_into_vec_unsafe::<std::string::String, 6>"]

theorem assumption_names_e3 : assumptionOutsideNames.all nested.outside = true := by decide

/-- Primitive E3 laws at live value packets below the two direct reports.
First-party names use checked bodies, including the alphabet formatter
that services the assumptions formatting wrapper. -/
structure ReportE3 (cfg : Setup) (address : Nat) (journal : Bool) : Prop where
  toOwned : ∀ ctx t s, ctx = "unsupported_report" ∨ ctx = "build_refusal_report" ∨ ctx = "base_report" → (cfg.services.world (.direct ctx)).call "<str as ToOwned>::to_owned" [.str t] s = some (.str t,s)
  clone : ∀ s t, sub (s 3) [1] = some (.str t) →
    (cfg.services.world (.direct "unsupported_report")).call "<std::string::String as Clone>::clone" [.ref 3 [1]] s =
      some (.str t,s)
  millis : ∀ ctx s i n, ctx = "unsupported_report" ∨ ctx = "base_report" → s i = .nat n →
    (cfg.services.world (.direct ctx)).call "Duration::as_millis" [.ref i []] s = some (.nat n,s)
  zero : ∀ s, (cfg.services.world (.direct "<Timings as Default>::default")).call "<u128 as Default>::default" [] s =
    some (.nat 0,s)
  drop : ∀ ctx s i path v, ctx = "base_report" ∨ ctx = "build_refusal_report" → sub (s i) path = some v →
    (cfg.services.world (.direct ctx)).call "@drop" [.ref i path,v] s = some (.node "()" [],s)
  messageTag : ∀ ctx k, ctx = "NfaBuildError::message" ∨ ctx = "build_refusal_report" → cfg.services.tag (.direct ctx)
    (buildKindName k) =
      BuildRefusal.errorNumber k
  assumptionsAlign : cfg.services.constant (.direct "assumptions") (layoutName ReportAssumptions.boxType "ALIGN") =
    some (.nat 8)
  assumptionsSize : cfg.services.constant (.direct "assumptions") (layoutName ReportAssumptions.boxType "SIZE") =
    some (.nat 144)
  assumptionsOutside : ∀ n ∈ assumptionOutsideNames, ∀ args s,
    (cfg.services.world (.direct "assumptions")).call n args s =
      (ReportAssumptions.world cfg.img address).call n args s
  assumptionsDrop : ∀ c s, s 8 = .str (ReportAssumptions.alphabetText c) →
    (cfg.services.world (.direct "assumptions")).call "@drop" [.ref 8 [],.str (ReportAssumptions.alphabetText c)] s =
      some (.node "()" [], if journal then s.set 91 (.node "Drop"
        [.ref 8 [],.str (ReportAssumptions.alphabetText c)]) else s)

theorem inside_tags (cfg : Setup) (observed : Bool) (d : Nat) (n : String)
    (ordinary : LiveRelationJournal.kind n = none)
    (ascii : n ≠ scalarSymbol .ascii) (unicode : n ≠ scalarSymbol .unicode) :
    (inside cfg observed d n).tagNumber = cfg.services.tag (.direct n) := by
  have base : (machineFor cfg observed).base (.direct n) = cfg.base (.direct n) := by
    cases observed
    · rfl
    · exact LiveRelation.unobserved_direct ordinary
  have reportTag (w : World) : (SyncReport.instrumentWorld n w).tagNumber = w.tagNumber := by
    unfold SyncReport.instrumentWorld
    split <;> rfl
  cases d <;> simp [inside,ClosedRegistry.Machine.eval,base,Setup.base_direct_other _ ascii unicode,Sync.directWorld,reportTag,Services.world]

end RegexRel.OneReader.RefusalFit
