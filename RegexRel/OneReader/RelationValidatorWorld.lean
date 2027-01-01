import RegexRel.OneReader.RelationValidatorCode
import RegexRel.OneReader.MatchValidatorPathBase

/-! The relation validators read the actual witness string from the caller
report, replay the actual passed graph packets, and make only E3 calls
and the checked classifier/refresh calls. Drops retire the old relation
string in the same journal used by the Match witness validator. -/
namespace RegexRel.OneReader.RelationValidator
open RustSearchMachine (ProductQuery)
open Validate (Report report witness times)
open MatchValidatorService (replay refreshInput setSame setOther)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def queryModel : Val → Option ProductQuery
  | .node "Overlap" [] => some .overlap
  | .node "Includes" [] => some .inclusion
  | .node "Equivalent" [] => some .equivalence
  | _ => none

def queryValue (q : ProductQuery) : Val := .node (RelationClassifier.queryTag q) []

theorem queryModel_exact (q : ProductQuery) : queryModel (queryValue q) = some q := by
  cases q <;> rfl

def world (image : Array String) (elapsed : Nat) : World :=
  let base := MatchValidatorService.world image elapsed
  {base with call := fun name args s =>
    match name,args with
    | "analysis::classify_relation", [raw,.bool a,.bool b] => do
      let q ← queryModel raw
      let result ← RelationClassifier.invoke image q a b
      return (result,s)
    | "<std::string::String as Deref>::deref", [.ref root path] => do
      let .str text ← sub (s root) path | none
      return (.str text,s)
    | "core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>", [.ref root path] =>
      (sub (s root) path).map (fun x => (.node "debug" [x],s))
    | "Arguments::<'_>::new::<41, 3>", [t,.ref root path] =>
      (sub (s root) path).map (fun v => (.node "arguments" [t,v],s))
    | "Arguments::<'_>::new::<43, 1>", [t,.ref root path] =>
      (sub (s root) path).map (fun v => (.node "arguments" [t,v],s))
    | _,_ => base.call name args s }

def binaryStart (report rawLeft rawRight : Val) (q : ProductQuery) : Store
  | 1 => .ref 800 []
  | 2 => queryValue q
  | 3 => rawLeft
  | 4 => rawRight
  | 800 => report
  | _ => .released

def emptyStart (report raw : Val) : Store
  | 1 => .ref 800 []
  | 2 => raw
  | 800 => report
  | _ => .released

def okValue : Val := .node "Ok" [.node "()" []]

def binaryError (text : String) (left right : Bool) : Val :=
  .node "Err" [.node "Internal" [.node "String" [.node "arguments" [
    .str "b\"\\x08witness \\xc0\\x12 replayed as left=\\xc0\\x08, right=\\xc0\\x00",
    .node "[]" [.node "debug" [.str text],.node "display" [.bool left],.node "display" [.bool right]]]]]]

def emptyError (text : String) : Val :=
  .node "Err" [.node "Internal" [.node "String" [.node "arguments" [
    .str "b\"\\x08witness \\xc0\\x1f did not replay in the language\\x00",
    .node "[]" [.node "debug" [.str text]]]]]]

def relabel (r : Report) (tag : String) : Report :=
  {r with witness := r.witness.map (fun (a,_,c) => (a,.str tag,c))}

def returnTriple (s : Store) : Val × Val × Val := (s 0,s 800,s 901)

def invokeBinary (image : Array String) (elapsed : Nat) (report rawLeft rawRight : Val)
    (q : ProductQuery) (fuel : Nat) : Option (Val × Val × Val) := do
  guard (binaryCheck image)
  let code ← compile binaryCapture.text
  let final ← run (world image elapsed) code fuel 0 (binaryStart report rawLeft rawRight q)
  return returnTriple final

def invokeEmpty (image : Array String) (elapsed : Nat) (report raw : Val)
    (fuel : Nat) : Option (Val × Val × Val) := do
  guard (emptyCheck image)
  let code ← compile emptyCapture.text
  let final ← run (world image elapsed) code fuel 0 (emptyStart report raw)
  return returnTriple final

theorem binaryInvoke_of_returns {image elapsed r rawLeft rawRight q v}
    (gate : binaryCheck image = true)
    (ran : Returns (world image elapsed) binaryCode 0 (binaryStart r rawLeft rawRight q)
      (fun s => returnTriple s = v)) :
    ∃ fuel, ∀ k, invokeBinary image elapsed r rawLeft rawRight q (fuel+k) = some v := by
  obtain ⟨fuel,t,post,runs⟩ := ran
  have compiled : compile binaryCapture.text = some binaryCode := ReportHelpers.CheckedBody.compiled (binaryCheck_parts gate).1
  refine ⟨fuel,fun k => ?_⟩
  simp [invokeBinary,guard,gate,compiled,runs k,post]

theorem emptyInvoke_of_returns {image elapsed r raw v}
    (gate : emptyCheck image = true)
    (ran : Returns (world image elapsed) emptyCode 0 (emptyStart r raw)
      (fun s => returnTriple s = v)) :
    ∃ fuel, ∀ k, invokeEmpty image elapsed r raw (fuel+k) = some v := by
  obtain ⟨fuel,t,post,runs⟩ := ran
  have compiled : compile emptyCapture.text = some emptyCode := ReportHelpers.CheckedBody.compiled (emptyCheck_parts gate).1
  refine ⟨fuel,fun k => ?_⟩
  simp [invokeEmpty,guard,gate,compiled,runs k,post]

section Projections
variable (image : Array String) (elapsed : Nat) (s : Store)

@[local simp] theorem relTag (tag : String) :
    (world image elapsed).tagNumber tag =
      (if tag = "Yes" then 0 else if tag = "No" then 1 else if tag = "Unknown" then 2
        else if tag = "Unsupported" then 3 else if tag = "Some" then 1 else 0) := rfl

@[local simp] theorem relConst (name : String) :
    (world image elapsed).const name =
      (if name = "analysis::validate_match_witness::promoted[0]" then some (.ref 900 []) else
        if name = "report::relation::IN_LANGUAGE" then some (.str "in_language") else none) := rfl

@[local simp] theorem relReplay (raw : Val) (subject : String) :
    (world image elapsed).call "Nfa::matches" [raw,.str subject] s =
      (do let .bool actual ← replay image raw subject | none
          return (.bool actual,s)) := rfl

@[local simp] theorem relRefresh (owner : Nat) (path : List Nat) :
    (world image elapsed).call "Timings::refresh_total" [.ref owner path] s = (do
      let old ← sub (s owner) path
      let next ← BaseReport.refreshValue image old
      let replaced ← put next (s owner) path
      return (.node "()" [],s.set owner replaced)) := rfl

@[local simp] theorem relDrop (old : Val) :
    (world image elapsed).call "@drop" [.ref 800 [5,0,1],old] s =
      some (.node "()" [],s.set 901 (.node "retired" [old])) := rfl

@[local simp] theorem relNow :
    (world image elapsed).call "Instant::now" [] s = some (.nat 0,s) := rfl

@[local simp] theorem relClassify (q : ProductQuery) (a b : Bool) :
    (world image elapsed).call "analysis::classify_relation" [queryValue q,.bool a,.bool b] s =
      (RelationClassifier.invoke image q a b).map (·,s) := by
  simp [world,queryModel_exact]
  cases RelationClassifier.invoke image q a b <;> rfl

@[local simp] theorem relDeref (owner : Nat) (path : List Nat) :
    (world image elapsed).call "<std::string::String as Deref>::deref" [.ref owner path] s =
      (do let .str text ← sub (s owner) path | none
          return (.str text,s)) := rfl

@[local simp] theorem relDebug (owner : Nat) (path : List Nat) :
    (world image elapsed).call "core::fmt::rt::Argument::<'_>::new_debug::<std::string::String>" [.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "debug" [v],s)) := rfl

@[local simp] theorem relDisplay (owner : Nat) (path : List Nat) :
    (world image elapsed).call "core::fmt::rt::Argument::<'_>::new_display::<bool>" [.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "display" [v],s)) := rfl

@[local simp] theorem relArgumentsBinary (t : Val) (owner : Nat) (path : List Nat) :
    (world image elapsed).call "Arguments::<'_>::new::<41, 3>" [t,.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "arguments" [t,v],s)) := rfl

@[local simp] theorem relArgumentsEmpty (t : Val) (owner : Nat) (path : List Nat) :
    (world image elapsed).call "Arguments::<'_>::new::<43, 1>" [t,.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "arguments" [t,v],s)) := rfl

@[local simp] theorem relFormat (a : Val) :
    (world image elapsed).call "format" [a] s = some (.node "String" [a],s) := rfl

@[local simp] theorem relMustUse (a : Val) :
    (world image elapsed).call "must_use::<std::string::String>" [a] s = some (a,s) := rfl

@[local simp] theorem relAsMut (r : Nat) (q : List Nat) :
    (world image elapsed).call "std::option::Option::<Witness>::as_mut" [.ref r q] s =
      (match sub (s r) q with
      | some (.node "Some" _) => some (.node "Some" [.ref r (q ++ [0])],s)
      | some (.node "None" _) => some (.node "None" [],s)
      | _ => none) := rfl

@[local simp] theorem relOwned (a : Val) :
    (world image elapsed).call "<str as ToOwned>::to_owned" [a] s = some (a,s) := rfl

@[local simp] theorem relElapsed (owner : Nat) (path : List Nat) :
    (world image elapsed).call "Instant::elapsed" [.ref owner path] s =
      (sub (s owner) path).map (fun v => (.node "elapsed" [v],s)) := rfl

@[local simp] theorem relMillis (owner : Nat) (path : List Nat) :
    (world image elapsed).call "Duration::as_millis" [.ref owner path] s =
      (sub (s owner) path).map (fun _ => (.nat elapsed,s)) := rfl

end Projections

macro "relBlock" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      dropArgs,finishDrop,truth,binaryValue,compareUnsigned,binary,binaryStart,emptyStart,
      relTag,relConst,relReplay,relRefresh,relDrop,relNow,relClassify,relDeref,relDebug,relDisplay,relArgumentsBinary,relArgumentsEmpty,relFormat,relMustUse,relAsMut,relOwned,relElapsed,relMillis,setSame,setOther,$h,*]
    <;> first | exact ⟨rfl,rfl⟩ | with_reducible rfl) ?_))

end RegexRel.OneReader.RelationValidator
