module

public import RegexRel.SourceMatch.ProcessPin
public import RegexRel.SourceMatch.JsonOut

/-!
The eight derived Serialize implementations reached by fresh Match reports.
Each site records the callback block, local numbering, continuation,
borrowed type and callback type. The schema's source index and field key
are re-encoded into the selected operands. Optional fields also reconstruct
the is_none branch and skip_field callback. FrontendError.hint is an Option
but its callback always occurs. Its presence is distinct from omission.
-/
@[expose] public section
namespace RegexRel.SourceMatch.JsonOut.SchemaPin
open MatchRelA4CliJson
open PublicPin (Body Block Bound)
open ProcessPin

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Guard where
  block : Nat
  inner : String

structure Site where
  bb : Nat
  ret : Nat
  dest : Nat
  refTy : String
  argTy : String
  guard : Option Guard

def term (b : Body) (i : Nat) : Option String := b.blocks[i]?.map Block.terminator

def borrow (b : Body) (i : Nat) : Option String :=
  b.blocks[i]?.bind fun op => op.statements.getLast?

def Site.read (b : Body) (s : Site) : List (Option String) :=
  [borrow b s.bb,term b s.bb] ++ match s.guard with
    | none => []
    | some g => [borrow b g.block,term b g.block,term b (s.bb - 2),term b (s.bb - 1)]

def receiver := "<<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::"

def digit : Nat → String
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4"
  | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | 9 => "9" | _ => "?"

def index (n : Nat) : String :=
  if n < 10 then digit n else digit (n / 10) ++ digit (n % 10)

def target (next : Nat) := ") -> [return: bb" ++ index next ++ ", unwind unreachable];"

def localId (n : Nat) := "_" ++ index n

def refArg (var idx : Nat) (ty : String) :=
  localId var ++ " = &((*_1)." ++ index idx ++ ": " ++ ty ++ ");"

def Site.encode (s : Site) (f : Field) : List (Option String) :=
  let loc := s.ret
  let name := ", const \"" ++ f.key ++ "\""
  [some (refArg (loc + 2) f.source s.refTy),
   some (localId loc ++ " = " ++ receiver ++ "serialize_field::<" ++ s.argTy ++ ">(copy " ++
     localId (loc + 1) ++ name ++ ", copy " ++ localId (loc + 2) ++ target s.dest)] ++
    match f.optional,s.guard with
    | false,none => []
    | true,some g =>
      [some (refArg (loc - 2) f.source s.refTy),
       some (localId (loc - 3) ++ " = std::option::Option::<" ++ g.inner ++
         ">::is_none(copy " ++ localId (loc - 2) ++ target (s.bb - 2)),
       some ("switchInt(move " ++ localId (loc - 3) ++ ") -> [0: bb" ++ index s.bb ++
         ", otherwise: bb" ++ index (s.bb - 1) ++ "];"),
       some (localId (loc + 6) ++ " = " ++ receiver ++ "skip_field(copy " ++
         localId (loc + 7) ++ name ++ target (s.bb + 4))]
    | _,_ => [none]

def Valid (body : Body) (schema : Schema) (entry : Nat) (sites : List Site) : Prop :=
  term body entry = some ("_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const \"" ++
      schema.typeName ++ "\", move _6" ++ target (entry + 1)) ∧
    sites.length = schema.fields.length ∧
    sites.map (Site.read body) = List.zipWith Site.encode sites schema.fields

def frontendSites : List Site := [
  ⟨9,21,11,"parser::FrontendErrorKind","FrontendErrorKind",none⟩,
  ⟨13,27,15,"std::string::String","std::string::String",none⟩,
  ⟨17,33,19,"usize","usize",none⟩,
  ⟨21,39,23,"usize","usize",none⟩,
  ⟨25,45,27,"std::option::Option<std::string::String>","std::option::Option<std::string::String>",none⟩]

theorem frontend_operands : Valid pin53264 frontendFields 5 frontendSites := ⟨rfl,rfl,rfl⟩

def witnessSites : List Site := [
  ⟨7,17,9,"std::string::String","std::string::String",none⟩,
  ⟨11,23,13,"std::string::String","std::string::String",none⟩,
  ⟨15,29,17,"usize","usize",none⟩]

theorem witness_operands : Valid pin64308 witnessFields 3 witnessSites := ⟨rfl,rfl,rfl⟩

def diagnosticSites : List Site := [
  ⟨17,27,19,"std::string::String","std::string::String",none⟩,
  ⟨21,33,23,"std::string::String","std::string::String",none⟩,
  ⟨29,41,30,"std::option::Option<std::string::String>","std::option::Option<std::string::String>",some ⟨25,"std::string::String"⟩⟩,
  ⟨39,54,40,"std::option::Option<parser::FrontendError>","std::option::Option<FrontendError>",some ⟨36,"FrontendError"⟩⟩,
  ⟨46,65,47,"std::vec::Vec<std::string::String>","Vec<std::string::String>",none⟩]

theorem diagnostic_operands : Valid pin64676 diagnosticFields 13 diagnosticSites := ⟨rfl,rfl,rfl⟩

def timingSites : List Site := [
  ⟨11,25,13,"u128","u128",none⟩,
  ⟨15,31,17,"u128","u128",none⟩,
  ⟨19,37,21,"u128","u128",none⟩,
  ⟨23,43,25,"u128","u128",none⟩,
  ⟨27,49,29,"u128","u128",none⟩,
  ⟨31,55,33,"u128","u128",none⟩,
  ⟨35,61,37,"u128","u128",none⟩]

theorem timing_operands : Valid pin65335 timingFields 7 timingSites := ⟨rfl,rfl,rfl⟩

def statisticsSites : List Site := [
  ⟨16,30,18,"usize","usize",none⟩,
  ⟨24,38,25,"std::option::Option<usize>","std::option::Option<usize>",some ⟨20,"usize"⟩⟩,
  ⟨31,49,32,"usize","usize",none⟩,
  ⟨34,55,36,"usize","usize",none⟩,
  ⟨38,61,40,"usize","usize",none⟩,
  ⟨42,67,44,"u64","u64",none⟩,
  ⟨46,73,48,"config::Alphabet","Alphabet",none⟩,
  ⟨50,79,52,"report::Timings","Timings",none⟩]

theorem statistics_operands : Valid pin66000 statisticsFields 12 statisticsSites := ⟨rfl,rfl,rfl⟩

def semanticsSites : List Site := [
  ⟨9,21,11,"&str","&str",none⟩,
  ⟨13,27,15,"&str","&str",none⟩,
  ⟨17,33,19,"&str","&str",none⟩,
  ⟨21,39,23,"bool","bool",none⟩,
  ⟨25,45,27,"bool","bool",none⟩]

theorem semantics_operands : Valid pin66629 semanticsFields 5 semanticsSites := ⟨rfl,rfl,rfl⟩

def backendSites : List Site := [
  ⟨12,22,14,"std::string::String","std::string::String",none⟩,
  ⟨16,28,18,"std::string::String","std::string::String",none⟩,
  ⟨20,34,22,"std::string::String","std::string::String",none⟩,
  ⟨28,42,29,"std::option::Option<report::OrientationSelection>","std::option::Option<OrientationSelection>",some ⟨24,"OrientationSelection"⟩⟩]

theorem backend_operands : Valid pin68483 backendFields 8 backendSites := ⟨rfl,rfl,rfl⟩

def reportSites : List Site := [
  ⟨17,32,19,"&str","&str",none⟩,
  ⟨21,38,23,"&str","&str",none⟩,
  ⟨25,44,27,"report::BackendInfo","BackendInfo",none⟩,
  ⟨29,50,31,"analysis::Query","Query",none⟩,
  ⟨33,56,35,"report::Verdict","Verdict",none⟩,
  ⟨41,64,42,"std::option::Option<report::Witness>","std::option::Option<Witness>",some ⟨37,"Witness"⟩⟩,
  ⟨48,75,49,"report::Diagnostic","Diagnostic",none⟩,
  ⟨51,81,53,"report::Statistics","Statistics",none⟩,
  ⟨55,87,57,"report::Semantics","Semantics",none⟩]

theorem report_operands : Valid pin69034 reportFields 13 reportSites := ⟨rfl,rfl,rfl⟩

def Inventory (lines : List String) : Prop :=
  (Bound pin53264 lines ∧ Valid pin53264 frontendFields 5 frontendSites) ∧
  (Bound pin64308 lines ∧ Valid pin64308 witnessFields 3 witnessSites) ∧
  (Bound pin64676 lines ∧ Valid pin64676 diagnosticFields 13 diagnosticSites) ∧
  (Bound pin65335 lines ∧ Valid pin65335 timingFields 7 timingSites) ∧
  (Bound pin66000 lines ∧ Valid pin66000 statisticsFields 12 statisticsSites) ∧
  (Bound pin66629 lines ∧ Valid pin66629 semanticsFields 5 semanticsSites) ∧
  (Bound pin68483 lines ∧ Valid pin68483 backendFields 8 backendSites) ∧
  (Bound pin69034 lines ∧ Valid pin69034 reportFields 13 reportSites)

theorem inventory {f : Files} {p} (ok : load f = some p) :
    ∃ text : String, f.builtin.publicFiles.nfa.mir = text.toUTF8 ∧ Inventory (Artifact.rows text) := by
  obtain ⟨text,eq,bodies⟩ := (load_iff.mp ok).1
  refine ⟨text,eq,?_⟩
  exact ⟨⟨bodies _ (List.mem_of_getElem? (show pinBodies[2]? = some pin53264 from rfl)),
      frontend_operands⟩,
    ⟨bodies _ (List.mem_of_getElem? (show pinBodies[5]? = some pin64308 from rfl)),
      witness_operands⟩,
    ⟨bodies _ (List.mem_of_getElem? (show pinBodies[6]? = some pin64676 from rfl)),
      diagnostic_operands⟩,
    ⟨bodies _ (List.mem_of_getElem? (show pinBodies[7]? = some pin65335 from rfl)),
      timing_operands⟩,
    ⟨bodies _ (List.mem_of_getElem? (show pinBodies[8]? = some pin66000 from rfl)),
      statistics_operands⟩,
    ⟨bodies _ (List.mem_of_getElem? (show pinBodies[9]? = some pin66629 from rfl)),
      semantics_operands⟩,
    ⟨bodies _ (List.mem_of_getElem? (show pinBodies[12]? = some pin68483 from rfl)),
      backend_operands⟩,
    ⟨bodies _ (List.mem_of_getElem? (show pinBodies[13]? = some pin69034 from rfl)),
      report_operands⟩⟩

end RegexRel.SourceMatch.JsonOut.SchemaPin

