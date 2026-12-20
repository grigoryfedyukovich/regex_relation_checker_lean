module

public import RegexRel.SourceMatch.OrientMetadata
public import RegexRel.SourceMatch.BuiltinPin

/-!
# Dynamic method leaves in the pinned MIR

The body index is checked against the catalog in Lean. The equalities on
blocks include operand order and the normal return path. As with the rest
of the translation, selection of a vtable entry assumes the Rust frontend
resolves each typed implementation to its corresponding MIR definition.
-/

@[expose] public section

namespace RegexRel.SourceMatch.Orient.Pin

open RustPublicRoutes (Backend)
open RustPublicMembership (Implementation)
open PublicPin (Block Body Bound)
open MatchRelG3Dispatch (capturedMethods capturedFactory)
open MatchOrient (select worker)
open RegexConfig (Selection)
open MatchCLI (Request)

structure Addr where
  extra : Bool
  index : Nat
  body : Body
  found : (if extra then BuiltinPin.pinBodies else PublicPin.pinBodies)[index]? = some body

theorem Addr.mem (a : Addr) : a.body ∈ BuiltinPin.allPin := by
  have ok := List.mem_of_getElem? a.found
  apply List.mem_append.mpr
  split at ok
  · exact .inr ok
  · exact .inl ok

def nameBody : Backend → Addr
  | .native .automata => ⟨false,12,PublicPin.pin7015,rfl⟩
  | .native .reversal => ⟨true,7,BuiltinPin.pin7145,rfl⟩
  | .native .minimized => ⟨true,61,BuiltinPin.pin50501,rfl⟩
  | .native .derivative => ⟨true,51,BuiltinPin.pin38633,rfl⟩
  | .native .antimirov => ⟨true,35,BuiltinPin.pin26962,rfl⟩
  | .native .antichain => ⟨true,13,BuiltinPin.pin23204,rfl⟩
  | .native .hkc => ⟨true,58,BuiltinPin.pin46685,rfl⟩
  | .native .portfolio => ⟨true,67,BuiltinPin.pin58602,rfl⟩
  | .abstraction _ => ⟨true,3,BuiltinPin.pin5218,rfl⟩

def versionBody : Backend → Addr
  | .native .automata => ⟨false,13,PublicPin.pin7030,rfl⟩
  | .native .reversal => ⟨true,8,BuiltinPin.pin7159,rfl⟩
  | .native .minimized => ⟨true,62,BuiltinPin.pin50515,rfl⟩
  | .native .derivative => ⟨true,52,BuiltinPin.pin38648,rfl⟩
  | .native .antimirov => ⟨true,36,BuiltinPin.pin26976,rfl⟩
  | .native .antichain => ⟨true,14,BuiltinPin.pin23218,rfl⟩
  | .native .hkc => ⟨true,59,BuiltinPin.pin46699,rfl⟩
  | .native .portfolio => ⟨true,68,BuiltinPin.pin58616,rfl⟩
  | .abstraction _ => ⟨true,4,BuiltinPin.pin5232,rfl⟩

def orientationBody : Backend → Addr
  | .native .reversal => ⟨true,9,BuiltinPin.pin7173,rfl⟩
  | _ => ⟨false,6,PublicPin.pin6485,rfl⟩

def orderBody : Addr := ⟨false,8,PublicPin.pin6509,rfl⟩

def reversedBody : Backend → Addr
  | .native .automata => ⟨false,14,PublicPin.pin7080,rfl⟩
  | _ => ⟨false,9,PublicPin.pin6526,rfl⟩

def methodBody : Backend → Addr
  | .native .derivative => ⟨true,53,BuiltinPin.pin38750,rfl⟩
  | .native .antimirov => ⟨true,37,BuiltinPin.pin27078,rfl⟩
  | _ => ⟨false,10,PublicPin.pin6592,rfl⟩

def literal (s : String) : List Block :=
  [⟨["_0 = const \"" ++ s ++ "\";"], "return;"⟩]

def forwardCall (s : String) : List Block :=
  [⟨[], "_0 = " ++ s ++ " -> [return: bb1, unwind unreachable];"⟩, ⟨[], "return;"⟩]

def arguments : Implementation → String
  | .nfa => "nfa_match_input(copy _3, copy _4, copy _5)"
  | .derivative => "match_brzozowski(copy _2, copy _4, copy _5)"
  | .antimirov => "match_antimirov(copy _2, copy _4, copy _5)"

structure Decoded (b : Backend) (q : Request) : Prop where
  backendName : (nameBody b).body.blocks = literal (innerRuntime b q).name
  backendVersion : (versionBody b).body.blocks = literal (innerRuntime b q).version
  orientation : (orientationBody b).body.blocks = literal (innerRuntime b q).orientation
  witness : orderBody.body.blocks = literal (innerRuntime b q).witnessOrder
  backwards : (reversedBody b).body.blocks =
    (match b with
     | .native .automata => forwardCall "<AutomataBackend as RelationBackend>::witness_order(copy _1)"
     | _ => literal (reversedOrder b q))
  method : (methodBody b).body.blocks =
    forwardCall (arguments (capturedMethods.select b).implementation)

theorem decoded (b : Backend) (q : Request) : Decoded b q := by
  cases b with
  | native e => cases e <;> constructor <;> rfl
  | abstraction _ => constructor <;> rfl

def leaves (b : Backend) : List Addr :=
  [nameBody b, versionBody b, orientationBody b, orderBody, reversedBody b, methodBody b]

/-- Constructor, clear, five wrapper getters, Match, promoted Auto,
reverse-string, result mapping, expression and arena transposes. -/
def wrapper : List Addr :=
  [⟨false,15,PublicPin.pin7247,rfl⟩, ⟨false,18,PublicPin.pin7285,rfl⟩,
   ⟨false,19,PublicPin.pin8599,rfl⟩, ⟨false,20,PublicPin.pin8614,rfl⟩,
   ⟨false,21,PublicPin.pin8629,rfl⟩, ⟨false,22,PublicPin.pin8672,rfl⟩,
   ⟨false,23,PublicPin.pin8703,rfl⟩, ⟨false,24,PublicPin.pin9032,rfl⟩,
   ⟨false,25,PublicPin.pin9137,rfl⟩, ⟨true,10,BuiltinPin.pin7452,rfl⟩,
   ⟨true,11,BuiltinPin.pin7475,rfl⟩, ⟨true,42,BuiltinPin.pin28116,rfl⟩,
   ⟨true,65,BuiltinPin.pin51289,rfl⟩]

theorem selected {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : BuiltinPin.load files = some p) (sel : Selection) (q : Request) :
    let b := select sel.backend sel.inner
    ∃ text : String, files.publicFiles.nfa.mir = text.toUTF8 ∧
      (∀ a ∈ wrapper ++ leaves b, Bound a.body (Artifact.rows text)) ∧
      capturedFactory.backend sel.backend sel.inner = some b ∧
      Decoded b q ∧ (methodBody b).body.blocks = forwardCall (arguments (worker sel.backend)) ∧
      (nameBody b).body.blocks = literal (runtime sel q).name ∧
      (versionBody b).body.blocks = literal (runtime sel q).version := by
  obtain ⟨text,eq,read⟩ := BuiltinPin.library_bound pin
  let b := select sel.backend sel.inner
  have d := decoded b q
  refine ⟨text,eq,fun a _ => read _ a.mem,MatchRelG3Dispatch.captured_backend ..,d,?_,
    d.backendName,d.backendVersion⟩
  rw [d.method, MatchRelG3Dispatch.method_implementation, MatchOrient.selection]

end RegexRel.SourceMatch.Orient.Pin
