module

public import RegexRel.RustPublicRoutes
public import RegexRel.RustPublicInput
public import RegexRel.RegexScalarCodec
public import RegexRel.RustNfaBackend

@[expose] public section

namespace RegexRel.RustPublicAdmission

open RustPublicRoutes
open RustPublicInput (PublicNfa Coherent)
open RustNfaArena (Resources interpret)
open RustAstAdapter (Expr)
open RustSearchMachine (ProductQuery)
open RustParserAnchors (checkedWhole)
open RustOrientation (Direction)
open RegexScalarCodec (Input Operand QueryInput decodeInput)

def queryOfProduct : ProductQuery → Query
  | .inclusion => .includes
  | .equivalence => .equivalent
  | .overlap => .overlap

def packetQuery : QueryInput → Query
  | .single _ => .empty
  | .paired kind _ _ => queryOfProduct kind

def packetRequest : QueryInput → RustOrientation.Request
  | .single operand => .empty operand.ast.denote
  | .paired kind left right =>
    .binary (RustNfaBackend.relationLanguage kind left.ast.denote right.ast.denote)

def routeCertificate (bytes : List UInt8) (backend : Backend) (orientation : RustOrientation.Orientation) :
    Option (Input × Invocation) :=
  (decodeInput bytes).map fun packet =>
    (packet,⟨.certificate,.certifiedSerialized,packetQuery packet.query,backend,orientation⟩)

theorem decoded_packet_routes_exactly (bytes : List UInt8) (backend : Backend)
    (orientation : RustOrientation.Orientation) (packet : Input) (invocation : Invocation)
    (route : routeCertificate bytes backend orientation = some (packet,invocation)) :
    RegexScalarCodec.encodeInput packet = bytes ∧ invocation.query = packetQuery packet.query ∧
    (∀ direction, chooseCall direction invocation = .certificateReplay) ∧
    (∀ text ast, Operand.source text ast ∈ packet.query.operands →
      ∃ parsed, checkedWhole packet.policy text = .ok parsed ∧ parsed.expr = ast) := by
  unfold routeCertificate at route
  cases decoded : decodeInput bytes with
  | none => simp [decoded] at route
  | some actual =>
    simp only [decoded,Option.map,Option.some.injEq,Prod.mk.injEq] at route
    obtain ⟨rfl,rfl⟩ := route
    obtain ⟨bound,parsed⟩ := (RegexScalarCodec.decode_encode_and_input_binding bytes actual).2 decoded
    refine ⟨bound,rfl,?_,parsed⟩
    intro direction
    cases query : actual.query with
    | single operand => simp [packetQuery,chooseCall,Entry.accepts,Query.path]
    | paired kind left right => cases kind <;> simp [packetQuery,queryOfProduct,chooseCall,Entry.accepts,Query.path]

def graphLanguage {resources : Resources} (checked : PublicNfa resources) : Language Scalar :=
  {word | (interpret checked.graph checked.wellFormed).Accepts word}

theorem coherent_ast_receives_exact_graph_language {resources : Resources} (source : Expr)
    (checked : PublicNfa resources) (same : Coherent source checked) :
    graphLanguage checked = source.denote := by
  ext word
  exact same word

theorem admitted_ast_supplies_exact_nfa (resources : Resources) (source : Expr)
    (admitted : RustPublicInput.checkDirectAst resources source = true)
    (fits : RustNfaCompile.BuildEnvelope resources [] source) :
    ∃ graph : PublicNfa resources,
      RustNfaCompile.fromExpr resources source = some graph.graph ∧
      RustPublicInput.admitNfa resources graph.graph = some graph ∧
      graphLanguage graph = source.denote := by
  obtain ⟨graph,ran,exactGraph,coherence⟩ :=
    RustPublicInput.direct_input_and_coherence_contract resources source admitted fits
  exact ⟨graph,ran,exactGraph,coherent_ast_receives_exact_graph_language source graph coherence⟩

def InvocationBudget := RustOrientation.Budget

def exactBudget (config : RegexConfig.Config) : InvocationBudget :=
  ⟨config.maxProductStates,config.timeoutMs⟩

theorem validated_cli_supplies_positive_exact_budget (wordMax : Nat)
    (file : Except RegexConfig.Error (List (String × RegexConfig.Value)))
    (cli : RegexConfig.Overrides) (selection : RegexConfig.Selection) (effective : RegexConfig.Invocation)
    (validated : RegexConfig.invocation wordMax file cli selection = .ok effective) :
    RegexConfig.ValidConfig effective.config ∧ effective.selection = selection ∧
      0 < (exactBudget effective.config).states ∧ 0 < (exactBudget effective.config).ms := by
  obtain ⟨valid,chosen,_,states,time,_⟩ := RegexConfig.effective_contract wordMax file cli selection effective validated
  exact ⟨valid,chosen,states,time⟩

theorem programmatic_budget_uses_explicit_valid_config (config : RegexConfig.Config)
    (valid : RegexConfig.ValidConfig config) :
    0 < (exactBudget config).states ∧ 0 < (exactBudget config).ms :=
  ⟨valid.2.1,valid.2.2.2⟩

end RegexRel.RustPublicAdmission
