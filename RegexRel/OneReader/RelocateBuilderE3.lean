import RegexRel.OneReader.RelocateBuilderExternal
import RegexRel.OneReader.RefusalFitSelect

/-! A per-place E3 adapter for the ordinary construction operations. It is
indexed by the independently compiled owner name and the external census.
It installs no first-party response or precomputed graph. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory ClosedRegistry
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def BuilderBody.identify : String → Option BuilderBody
  | "Nfa::from_expr" => some .entry
  | "nfa::Builder::build" => some .build
  | "nfa::Builder::repeat" => some .repeat
  | "nfa::Builder::empty" => some .empty
  | "nfa::Builder::state" => some .state
  | "nfa::Builder::epsilon" => some .epsilon
  | "nfa::Builder::transition" => some .transition
  | "<State as Default>::default" => some .stateDefault
  | _ => none

@[simp] theorem BuilderBody.identify_name (id : BuilderBody) : BuilderBody.identify id.name = some id := by
  cases id <;> rfl

def BuilderBody.tags : BuilderBody → String → Nat
  | .build | .repeat => BuilderRec.tagNumber
  | _ => fun _ => 0

def BuilderBody.alignment : BuilderBody → String → Option Val
  | .build => fun key => if key = layoutName "ast::Expr" "ALIGN" then some (.nat 8) else none
  | _ => fun _ => none

def BuilderBody.lookup (id : BuilderBody) (name : String) : Option BuilderPrimitive :=
  (BuilderPrimitive.forBody id).find? fun op => op.name == name

theorem BuilderBody.lookup_at (id : BuilderBody) (op : BuilderPrimitive)
    (site : op ∈ BuilderPrimitive.forBody id) : id.lookup op.name = some op := by
  cases id <;> cases op <;> simp_all [BuilderBody.lookup,BuilderPrimitive.forBody,BuilderPrimitive.name]

def builderE3 (base : Services) : Services where
  tag ctx tag :=
    match ctx with
    | .direct owner =>
      match BuilderBody.identify owner with
      | some id => id.tags tag
      | none => base.tag ctx tag
    | _ => base.tag ctx tag
  constant ctx key :=
    match ctx with
    | .direct owner =>
      match BuilderBody.identify owner with
      | some id => (id.alignment key).orElse fun _ => base.constant ctx key
      | none => base.constant ctx key
    | _ => base.constant ctx key
  external ctx operation args s :=
    match ctx with
    | .direct owner =>
      match BuilderBody.identify owner with
      | none => base.external ctx operation args s
      | some id =>
        if nested.outside operation.val then
          (id.lookup operation.val).elim (base.external ctx operation args s)
            (fun op => op.apply args s)
        else base.external ctx operation args s
    | _ => base.external ctx operation args s

theorem builderE3_other {base : Services} {owner : String} (off : BuilderBody.identify owner = none) :
    (builderE3 base).tag (.direct owner) = base.tag (.direct owner) ∧
      (builderE3 base).constant (.direct owner) = base.constant (.direct owner) ∧
      (builderE3 base).external (.direct owner) = base.external (.direct owner) := by
  refine ⟨?_,?_,?_⟩
  · funext name; simp [builderE3,off]
  · funext key; simp [builderE3,off]
  · funext name args s; simp [builderE3,off]

theorem BuilderPrimitive.listed (op : BuilderPrimitive) : op.name ∈ externalNames :=
  (nested_external op.outside).1

structure BuilderLibraryE3 (m : Setup) : Prop where
  tag : ∀ (id : BuilderBody), m.services.tag (.direct id.name) = id.tags
  layout : m.services.constant (.direct BuilderBody.build.name) (layoutName "ast::Expr" "ALIGN") = some (.nat 8)
  external : ∀ (id : BuilderBody) (op : BuilderPrimitive), op ∈ BuilderPrimitive.forBody id → ∀ args s,
    m.services.external (.direct id.name) ⟨op.name,op.listed⟩ args s = op.apply args s

theorem builderE3_boundary (pin img : Array String) (fuel : Nat) (plan : Option OperandPlan)
    (base : Services) : BuilderLibraryE3 ⟨pin,img,fuel,builderE3 base,plan⟩ := by
  refine ⟨?_,rfl,?_⟩
  · intro id
    simp [builderE3]
  · intro id op site args s
    simp [builderE3,op.outside,id.lookup_at op site]

private theorem builder_world_quiet (id : BuilderBody) (w : World) :
    Sync.directWorld id.name w = w := by cases id <;> rfl

private theorem builder_scalar_off (id : BuilderBody) (img : Array String) :
    scalarBaseWorld img id.name = none := by cases id <;> rfl

theorem builder_eval_tag (live : Bool) {m : Setup} (lib : BuilderLibraryE3 m) (id : BuilderBody) (d : Nat) :
    ((engine live m).eval d (.direct id.name)).tagNumber = id.tags := by
  have bv := engine_direct live m id.quiet
  cases d <;> simp [Machine.eval,bv,Setup.machine,Setup.base,builder_scalar_off,builder_world_quiet,Services.world,lib.tag]

theorem builder_eval_align (live : Bool) {m : Setup} (lib : BuilderLibraryE3 m) (d : Nat) :
    ((engine live m).eval d (.direct BuilderBody.build.name)).const (layoutName "ast::Expr" "ALIGN") =
      some (.nat 8) := by
  have bv := engine_direct live m (BuilderBody.quiet .build)
  have no : staticOwner BuilderBody.build.name = none := rfl
  cases d <;> simp [Machine.eval,bv,Setup.machine,Setup.base,builder_scalar_off,builder_world_quiet,staticConstant,no,lib.layout]

theorem builder_eval_external (live : Bool) {m : Setup} (lib : BuilderLibraryE3 m) (id : BuilderBody)
    (d : Nat) (op : BuilderPrimitive) (site : op ∈ BuilderPrimitive.forBody id) (args : List Val) (s : Store) :
    ((engine live m).eval d (.direct id.name)).call op.name args s = op.apply args s := by
  have at_ := RefusalFit.ordinary_external m live id.name op.outside id.quiet d args s
  have agree : ((engine live m).eval d (.direct id.name)).call op.name args s =
      (m.base (.direct id.name)).call op.name args s := by
    cases live <;> exact at_
  rw [agree]
  simpa [Setup.base,builder_scalar_off,builder_world_quiet,Services.world,callService,op.listed] using lib.external id op site args s

theorem BuilderPrimitive.answer (live : Bool) {m : Setup} {id : BuilderBody}
    (lib : BuilderLibraryE3 m) {p : BuilderPrimitive} (site : p ∈ BuilderPrimitive.forBody id)
    (d : Nat) {ρ : Map} (fit : ρ.Fit) {r : CallRecord}
    (named : r.name = p.name) (called : p.apply r.args r.caller = some (r.result,r.returned)) :
    DormantAnswers ρ 0 ((engine live m).eval d (.direct id.name)) r := by
  constructor
  · intro args S moved rel
    obtain ⟨v,T,done,result,agree,kept⟩ := p.moves fit rel moved called
    exact ⟨v,T,by rw [named,builder_eval_external live lib id d p site,done],result,agree,kept⟩
  · intro args S moved rel
    obtain ⟨v,T,done,result,agree,kept⟩ := p.moves (without_fit fit) rel moved called
    exact ⟨v,T,by rw [named,builder_eval_external live lib id d p site,done],result,agree,kept⟩

end RegexRel.OneReader.Relocate
